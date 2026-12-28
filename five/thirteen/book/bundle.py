"""Build a self-contained, versioned research snapshot for Theorem 41."""
import argparse
from hashlib import sha256
from pathlib import Path, PurePosixPath
import posixpath
import re
from tempfile import TemporaryDirectory
from unicodedata import normalize
from urllib.parse import unquote
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT=Path(__file__).resolve().parents[3]
PREFIX='tridecagon-five/'
ZIP=ROOT/'output'/'正十三边形五等分-证明与复算.zip'
SUM='SHA256SUMS.txt'
START="""# 正十三边形不能分成五份全等的有限多边形并

这是定理 41 的计算机辅助证明稿和复算材料。每一份可以有孔洞和多个连通分支，允许整体反射。各分支必须随同一份一起运动。证明没有对角度群阶或原型的边数预设上限。全稿仍需独立审阅，尚无完整形式化验证。

## 阅读顺序

1. 从[合编本](output/pdf/正十三边形的全等五分.pdf)第 1 章或[定理 41](five/十三边形.md)入手。合编本第 2 至 11 章和附录收录用到的共同归约与既有分支。
2. 查看第 12 章的[等差角](five/thirteen/等差角.md)，特别是两条角带使用的有方向顶点接触判据。第 13 至 15 章为[混合型几何](five/thirteen/混合型.md)、[整数步引理](five/thirteen/整数步.md)和[连续参数检验](five/thirteen/计算说明.md)。
3. 按[复核说明](five/thirteen/复核说明.md)区分几何前提和机器检验。第 17 章及[复算记录](复核记录/十三边形/README.md)列出从头重放、重算分割树与混合型核对的命令。

## 快速校验

解压后进入含本文件的目录。以下两行仅依赖 Python 3.12 标准库。第一行验证解压文件清单及 SHA-256，第二行核对已存记录的覆盖与衔接。重算证明须另按复算记录执行。

~~~sh
python3 -I -S -B five/thirteen/book/bundle.py --tree
python3 -I -S -B five/thirteen/audit.py
~~~

可选文件 `正十三边形五等分-分割树.zip` 含 1,249 份原始整数记录，覆盖 1,264 个初始角带。可用[树包工具](five/thirteen/review/tree_archive.py)核验，见[排版和打包说明](five/thirteen/book/README.md)。主包本身已含重新生成这些证据所需的源码，阅读和从头复算不依赖可选包。

共同材料中保留其他边数的原记号和相关例子。仅供其他专题阅读的六个链接在本包中改用文字说明。共同材料中的其他专题全量命令仅作背景，本题应以 [replay13.py](five/replay13.py) 和第 17 章为准。
"""
BOOK='output/pdf/正十三边形的全等五分.pdf'
FILES = [BOOK,'heptagon5/manuscript/height.md','seven/证明.md','seven/characters.py']
FILES.extend('five/'+f for f in '''十三边形.md 旋转伙伴.md replay13.py certificate.py blocks.py characters.py cover.tsv
orbits.cpp book/build.py book/figures.py book/layout.tex book/中心换元.md mixed/logic.hpp mixed/local.hpp
review/trig.hpp review/ap_trace.py review/h3_trace.py review/offset_trace.py
review/paired.hpp review/local_graph.hpp review/farkas.hpp review/angles_audit.hpp'''.split())
FILES.extend('oddsmall/'+f+'.zh.md' for f in (
    'orientation prime reflection direct11 direct13 prime_ap span corners gap shortarc chord smallmix ap offset large more m42 center'.split()))
FILES.extend('oddsmall/'+f for f in (
    'check_identities.py reflection_certificate.py reflection_blocks.py reflection_small.py verify_constants.py '
    'verify_span.py verify_gap.py verify_direct11.py verify_direct13.py prime_ap_log.py verify_prime_ap.cpp verify_ap.cpp').split())
FILES.extend(['octagon/flow/朝向核.md','pent6/平移类下界.md','oddsmall/cluster.zh.md'])
FILES.extend('oddsmall/certificates/'+n+'.log' for n in (
    'direct11 direct13 reflection reflection_small prime_ap11 offset'.split()))
FILES.extend('oddsmall/'+n for n in (
    'requirements.txt verify_angles.cpp verify_chord.cpp verify_lines.cpp verify_m28.py verify_m42.py '
    'verify_more.py verify_offset.cpp verify_smallmix.py verify_cluster.cpp verify_nine.cpp verify_orbit.cpp verify_six.cpp').split())
FILES.extend('seven/'+n for n in 'angles42.py directions.jsonl listangles.py macaulay.py pure.py scale.cpp verify.py'.split())
FOLDERS=('five/thirteen','复核记录/十三边形','five/h3','five/offset')
def paths():
    out=set(FILES)
    for folder in FOLDERS:
        for p in (ROOT/folder).rglob('*'):
            if any(s.startswith('.') or s=='__pycache__' or s.endswith('.dSYM') for s in p.relative_to(ROOT).parts):
                continue
            if p.is_file() and p.suffix in ('.cpp','.hpp','.py','.md','.tsv','.txt','.log','.sha256','.err'):
                out.add(normalize('NFC',p.relative_to(ROOT).as_posix()))
    return sorted(out)


# Original article text is retained. Six links to other volumes have no
# local targets in this package. Name those targets in prose instead.
OTHER={
    'five/h3/证明.md':{'../review/h3tree.txt','../review/h3.cpp','../review/计算复核.md'},
    'five/offset/证明.md':{'../十一边形.md','../audit.py'},
    'seven/证明.md':{'../oddsmall/分支总表.md'},
}


def check(test,detail):
    if not test:
        raise RuntimeError(detail)


def source(unpacked=False):
    data={'README.md':(ROOT/'README.md').read_bytes() if unpacked else START.encode('utf-8')}
    for name in paths():
        p=ROOT/name
        check(p.is_file() and not p.is_symlink() and name not in data,name)
        raw=p.read_bytes()
        if name.endswith(".md") and not unpacked:
            # Project-level navigation is not part of the standalone volume.
            text=re.sub(r'(?m)^> (?:研究稿，未经同行评审|本页保留早期归约).*\n','',raw.decode('utf-8'))
            raw=text.encode('utf-8')
        if name!=BOOK:
            check(b'\0' not in raw,name)
            raw.decode('utf-8')
        if name in OTHER and not unpacked:
            def plain(m):
                text,link=m.groups()
                if link not in OTHER[name]:
                    return m.group()
                if name=='five/offset/证明.md':
                    return '`'+text+'`' if link=='../audit.py' else text
                return text+'（另卷）'
            raw=re.sub(r'\[([^\]\n]+)\]\(([^() \n]+)\)',plain,raw.decode('utf-8')).encode('utf-8')
        data[name]=raw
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
    print('relative links',count)


def line(name,data):
    return (sha256(data).hexdigest()+'  '+name+'\n').encode('utf-8')


def manifest(data):
    return b''.join(line(name,data[name]) for name in sorted(data))


def verify_tree():
    data=source(unpacked=True)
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
                info=ZipInfo(PREFIX+name,(2026,12,29,0,0,0))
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

