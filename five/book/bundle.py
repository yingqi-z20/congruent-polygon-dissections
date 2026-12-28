"""Package the undecagon manuscript, source dependencies and evidence."""
import argparse
from hashlib import sha256
from pathlib import Path, PurePosixPath
import posixpath
import re
from tempfile import TemporaryDirectory
from unicodedata import normalize
from urllib.parse import unquote
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT=Path(__file__).resolve().parents[2]
PREFIX='undecagon-five/'
BOOK='output/pdf/正十一边形的全等五分.pdf'
ZIP=ROOT/'output'/'正十一边形五等分-证明与复算.zip'
SUM='SHA256SUMS.txt'
FOLDERS=('five','oddsmall','seven','复核记录/十一边形')
# five/ is shared with other ongoing investigations. Only descend into
# subdirectories used by the undecagon proof or its checks.
FIVE_DIRS={'book','h3','mixed','offset','positive','review'}
EXTRA=(BOOK,'复核记录/五等分.log','heptagon5/manuscript/height.md',
       'octagon/flow/朝向核.md','pent6/平移类下界.md')
SUFFIX={'.cpp','.h','.hpp','.py','.lean','.tex','.md','.csv','.tsv','.jsonl','.txt','.log','.proof'}
START="""# 正十一边形五等分研究稿

**结论与范围。** 计算机辅助证明稿排除将正十一边形分成五份全等的有限多边形并。每份允许不连通、有孔洞、经反射放置，每一份整体使用一个等距变换。未作整条形式化证明或外部同行审定。

1. 先读[合编本](output/pdf/正十一边形的全等五分.pdf)第 1 章，或从[定理 40](five/十一边形.md)按链接阅读原稿。
2. 查看[逐项复核和校订](five/review/严谨复核.md)、[代数复核](five/review/代数复核.md)、[计算复核](five/review/计算复核.md)。
3. 按[复算记录](复核记录/十一边形/README.md)检查证书、运行完整的有限检验。初筛中保留的 1,548 条记录均有[逐行结果](five/positive/logs/trace.tsv)。
4. [排版和打包说明](five/book/README.md)给出编制方法。附带的其他边数材料供查共同引理，十一边形不以七边形的结论为前提。

另附的 <code>正十一边形五等分-分割树.zip</code> 保存等差角和六阶两支的全部原始分割树，供跳过浮点试探时使用。三阶树已在本包中。请按[说明](five/book/README.md)选择从头计算或直接检查证书。

在此目录运行下列三条命令只需要 Python 3.10 或更新版本的标准库。第一条检查文件摘要，第二条快速核对三份逐面证书、区间和误差界，第三条还重算角度与秩表。完整的几何重放和数学归约仍须另行核对。

~~~sh
python3 -I -S -B five/book/bundle.py --tree
python3 -I -S -B five/review/replay.py --quick
python3 -I -S -B five/review/replay.py
~~~

要从一个实际例子读起，可查看[选行记录](复核记录/十一边形/选行复算.txt)，或用下列命令读出四顶点组第 13 行在两轮之间的变化。加 <code>--replay</code> 则编译并重算这一行。

~~~sh
python3 -I -S -B five/review/transfer.py --row 13 13
~~~
"""


def check(ok,reason):
    if not ok:
        raise RuntimeError(reason)


def add(result,p):
    name=normalize('NFC',p.relative_to(ROOT).as_posix())
    check(p.is_file() and not p.is_symlink() and name not in result,name)
    data=p.read_bytes()
    if name.endswith(".md"):
        # Project-level navigation is not part of the standalone volume.
        text=re.sub(r'(?m)^> (?:研究稿，未经同行评审|本页保留早期归约).*\n','',data.decode('utf-8'))
        text=text.replace('](../CONJECTURE.md)','](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/five-2026-12-29/CONJECTURE.md)')
        data=text.encode('utf-8')
    if name in {'five/README.md','five/offset/证明.md','oddsmall/交接.md','oddsmall/README.md'}:
        # The shared indices now also link to the separate 13-gon volume.
        # Keep the references in prose without copying that volume into this one.
        def other(m):
            caption,link=m.groups()
            if '十三边形' in link or 'thirteen/' in link or 'replay13.py' in link:
                return caption+'（十三边形卷）' if caption=='定理 41' else caption
            if link=='../复核记录/README.md#正七边形五等分':
                return caption
            return m.group()
        data=re.sub(r'\[([^\]\n]+)\]\(([^() \n]+)\)',other,data.decode('utf-8')).encode('utf-8')
    if name!=BOOK:
        check(b'\0' not in data,name)
        data.decode('utf-8')
    result[name]=data


def source():
    data={'README.md':START.encode('utf-8')}
    for name in EXTRA:
        add(data,ROOT/name)
    for folder in FOLDERS:
        for p in (ROOT/folder).rglob('*'):
            local=p.relative_to(ROOT).parts
            if local in {('five','十三边形.md'),('five','replay13.py')}:
                continue
            if local[0]=='five' and len(local)>2 and local[1] not in FIVE_DIRS:
                continue
            if any(s.startswith('.') or s in ('discovery','__pycache__') or
                   s.endswith('.dSYM') for s in p.relative_to(ROOT).parts):
                continue
            if p.is_dir() or p.relative_to(ROOT).as_posix()=='seven/审阅.md':
                continue
            if p.suffix in SUFFIX or p.name=='lean-toolchain':
                add(data,p)
    return data


def links(data):
    directories={str(p) for name in data for p in PurePosixPath(name).parents}
    count=0
    for name,raw in data.items():
        if not name.endswith('.md'):
            continue
        for link in re.findall(r'\[[^\]\n]*\]\(([^() \n]+)\)',raw.decode('utf-8')):
            target=unquote(re.split('[?#]',link)[0])
            if not target or re.match('^[a-zA-Z]+:',target):
                continue
            dest=normalize('NFC',posixpath.normpath(posixpath.join(posixpath.dirname(name),target)))
            check(dest in data or dest in directories,(name,link,dest))
            count+=1
    check(len([s for s in data if s.endswith('.proof')])==3,'certificate files')
    check(not any(s.startswith(('five/thirteen/','five/discovery/')) for s in data),'scope')
    print('relative links',count)


def line(name,data):
    return (sha256(data).hexdigest()+'  '+name+'\n').encode('utf-8')


def manifest(data):
    return b''.join(line(name,data[name]) for name in sorted(data))


def verify_tree():
    data=source()
    data['README.md']=(ROOT/'README.md').read_bytes()
    check((ROOT/SUM).read_bytes()==manifest(data),'different or missing files')
    links(data)
    print('verified files',len(data))


def verify(archive,checksum,data):
    raw=archive.read_bytes()
    check(checksum.read_bytes()==line(ZIP.name,raw),'archive checksum')
    with ZipFile(archive) as z:
        check(z.testzip() is None,'CRC')
        check(z.namelist()==[PREFIX+n for n in sorted(data)]+[PREFIX+SUM],'file list')
        for name,payload in data.items():
            check(z.read(PREFIX+name)==payload,name)
        check(z.read(PREFIX+SUM)==manifest(data),'manifest')
    print('verified archive',len(data),'files plus manifest',len(raw),'bytes',sha256(raw).hexdigest())


def main():
    p=argparse.ArgumentParser(description=__doc__)
    g=p.add_mutually_exclusive_group()
    g.add_argument('--tree',action='store_true',help='verify a fresh extraction')
    g.add_argument('--verify',action='store_true',help='compare the archive against this working tree')
    args=p.parse_args()
    if args.tree:
        verify_tree()
        return
    data=source()
    links(data)
    checksum=ZIP.with_suffix('.zip.sha256')
    if args.verify:
        verify(ZIP,checksum,data)
        return
    with TemporaryDirectory(dir=ZIP.parent) as temp:
        target=Path(temp)/ZIP.name
        digest=Path(temp)/checksum.name
        with ZipFile(target,'x',compression=ZIP_DEFLATED,compresslevel=9) as z:
            for name in [*sorted(data),SUM]:
                info=ZipInfo(PREFIX+name,(2026,12,28,0,0,0))
                info.create_system=3
                info.external_attr=0o100644<<16
                z.writestr(info,manifest(data) if name==SUM else data[name],
                           compress_type=ZIP_DEFLATED,compresslevel=9)
        digest.write_bytes(line(ZIP.name,target.read_bytes()))
        verify(target,digest,data)
        target.replace(ZIP)
        digest.replace(checksum)
    print(ZIP)


if __name__=='__main__':
    main()

