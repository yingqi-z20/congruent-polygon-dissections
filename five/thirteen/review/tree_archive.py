"""Pack or replay the exact tree streams listed in the archived SHA-256 tables.

An export is accepted only if its contents match the separately checked streams.
Use trees.py to recheck new searches whose certificates differ in any respect.
"""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor, as_completed
from hashlib import sha256
from pathlib import Path
from shutil import copyfileobj
import subprocess as sp
import sys
from tempfile import TemporaryDirectory
from time import monotonic
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import trees

BOOK=HERE.parents[2]/'复核记录'/'十三边形'/'trees'
ARCHIVE=HERE.parents[2]/'output'/'正十三边形五等分-分割树.zip'


def require(ok,*details):
    if not ok:
        raise ValueError(*details)


def digest(f):
    h=sha256()
    for chunk in iter(lambda:f.read(1<<20),b''):
        h.update(chunk)
    return h.hexdigest()


def inventory(archive):
    hashes={}
    jobs=[]
    for part in trees.PARTS:
        path=archive/part
        tests=trees.CASES[part]
        stored=(path/'trees.sha256').read_text().splitlines()
        sizes=[2252087]
        if part!='h3':
            head,*rows=(path/'bands.tsv').read_text().splitlines()
            col=head.split().index('leaves')
            sizes=[int(row.split()[col]) for row in rows]
        require(len(sizes)==len(stored)==len(tests),part)
        for key,line,size in zip(tests,stored,sizes):
            s,name=line.split()
            expect='-'.join(map(str,(part,*key)))+'.txt'
            require(name==expect and name not in hashes and len(s)==64,name)
            hashes[name]=s
            jobs.append((size,part,key,name))
    require(len(hashes)==1249,'file count')
    return hashes,sorted(jobs,reverse=True)


def generate(args,work,orig,hashes,jobs):
    import export
    t=monotonic()
    flags=[args.cxx,'-O3','-ffp-contract=off','-std=c++17','-D_GLIBCXX_ASSERTIONS']
    for part in trees.PARTS:
        root=work/part
        root.mkdir()
        export.build(part,root,flags)
    def one(job):
        size,part,key,name=job
        writer=work/part/(part+'_write')
        with TemporaryDirectory(dir=work) as cwd:
            r=sp.run([writer,*map(str,trees.search_args(part,key))],cwd=cwd,
                     text=True,capture_output=True)
            require(r.returncode==0,name,r.stderr[-1000:])
            f=Path(cwd)/'tree.txt'
            with f.open('rb') as inp:
                require(digest(inp)==hashes[name],name,'different proposals, run trees.py to check')
            f.replace(orig/name)
    with ThreadPoolExecutor(args.jobs) as pool:
        tasks=[pool.submit(one,j) for j in jobs]
        for i,task in enumerate(as_completed(tasks),1):
            task.result()
            if i%100==0 or i==len(tasks):
                print('matched',i,'/',len(tasks),round(monotonic()-t,2),'s',flush=True)


def pack(target,src,hashes):
    print('uncompressed',sum((src/name).stat().st_size for name in hashes),'bytes',flush=True)
    with ZipFile(target,'x',compression=ZIP_DEFLATED,compresslevel=6) as z:
        for name in sorted(hashes):
            info=ZipInfo('trees/'+name,(2026,12,29,0,0,0))
            info.create_system=3
            info.external_attr=0o100644<<16
            info.compress_type=ZIP_DEFLATED
            with (src/name).open('rb') as inp,z.open(info,'w') as out:
                copyfileobj(inp,out,1<<20)


def verify(target,hashes,src=None):
    # Only extract names built from the fixed case list.
    with ZipFile(target) as z:
        require(z.namelist()==['trees/'+name for name in sorted(hashes)],'filenames')
        for name,s in hashes.items():
            with z.open('trees/'+name) as inp:
                if src is None:
                    test=digest(inp)
                else:
                    with (src/name).open('xb') as out:
                        copyfileobj(inp,out,1<<20)
                    with (src/name).open('rb') as f:
                        test=digest(f)
                require(test==s,'hash mismatch',name)
    with target.open('rb') as f:
        h=digest(f)
    print('verified streams',len(hashes),'bands 1264 bytes',target.stat().st_size,h,flush=True)
    return h


def main():
    p=ArgumentParser(description=__doc__)
    g=p.add_mutually_exclusive_group(required=True)
    g.add_argument('--generate',action='store_true',help='regenerate byte-identical streams, then pack')
    g.add_argument('--pack',type=Path,help='pack a trees directory from trees.py --keep')
    g.add_argument('--verify',action='store_true',help='check archive contents and SHA-256 only')
    g.add_argument('--check',type=Path,metavar='OUT',help='replay all verifiers, save results in a new OUT')
    p.add_argument('--archive',type=Path,default=ARCHIVE)
    p.add_argument('--manifest',type=Path,default=BOOK)
    p.add_argument('--jobs',type=int,default=1)
    p.add_argument('--cxx',default='c++')
    a=p.parse_args()
    require(a.jobs>0,'jobs')
    hashes,jobs=inventory(a.manifest)
    path=a.archive.resolve()
    with TemporaryDirectory(prefix='thirteentrees-') as folder:
        work=Path(folder)
        original=work/'trees'
        original.mkdir()
        if a.generate or a.pack:
            path.parent.mkdir(parents=True,exist_ok=True)
            checkfile=path.with_suffix('.zip.sha256')
            require(not path.exists() and not checkfile.exists(),'choose a new destination')
            if a.generate:
                generate(a,work,original,hashes,jobs)
            with TemporaryDirectory(dir=path.parent) as temp:
                dest=Path(temp)/path.name
                pack(dest,a.pack or original,hashes)
                h=verify(dest,hashes)
                dest.replace(path)
                checkfile.write_text(h+'  '+path.name+'\n')
        elif a.check:
            verify(path,hashes,original)
            sp.run([sys.executable,'-I','-S','-B',HERE/'trees.py','--read-dir',original,
                    '--jobs',str(a.jobs),'--cxx',a.cxx,'--out',a.check],check=True)
            for part in trees.PARTS:
                for f in (a.manifest/part).iterdir():
                    if f.name in ('summary.txt','bands.tsv','trees.sha256'):
                        require(f.read_bytes()==(a.check/part/f.name).read_bytes(),part,f.name)
            print('tree verifier reports match the reference tables')
        else:
            verify(path,hashes)


if __name__=='__main__':
    main()

