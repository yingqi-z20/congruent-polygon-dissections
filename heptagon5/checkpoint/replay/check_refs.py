"""Check the book's declaration index using the local sources and saved Paths report.

Run without arguments to compare all rows. With --names it only extracts the
public names from the index, for input to Paths.lean. The surrounding Markdown
and private theorem are not part of the formal proof.
"""
from pathlib import Path
from functools import lru_cache
import argparse
import re

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
DESK=ROOT/"manuscript/details"
INDEX=DESK/"声明索引.md"
REPORT=HERE/"reader-paths.log"
PDF="正七边形全等五分的证明详解.pdf"
PRIVATE="Hepta.Offset.Dual.S6.goal0049x12"
OTHER={"Hepta.RotBound.checked","Hepta.Jet.leading","Hepta.Diagram.quadratic_budget"}
ROW=re.compile(r"\|`(Hepta\.[\w.]+)`\|\[(\w+) · (\d+)\]\(\.\./\.\./formal/Hepta/\2\.lean#L\3\)"
               r"\|(正文|章末)\|(私有|\[(引用|旁证)\]\(\.\./\.\./checkpoint/replay/reader-paths\.log#L(\d+)\))\|")


def require(test,label):
    if not test:
        raise ValueError(label)


@lru_cache(None)
def source(module):
    return (ROOT/f"formal/Hepta/{module}.lean").read_text(encoding="utf-8").splitlines()


def names(index):
    lines=[s for s in index.splitlines() if s.startswith("|`")]
    rows=[ROW.fullmatch(s) for s in lines]
    require(len(rows)==306 and all(rows),"index syntax")
    public=sorted(set(m[1] for m in rows if m[1]!=PRIVATE))
    require(len(public)==284,"public names")
    return public


def paths(report):
    lines=report.splitlines()
    require(len(lines)==286 and lines[0]=="Root Hepta.not_five project declarations 386363"
            and lines[-1]=="Inspected 284, reached 281, outside 3","reader trace totals")
    out={}
    for i,line in enumerate(lines[1:-1],2):
        status,module,key,*args=line.split()
        require(key not in out and module.startswith("Hepta."),key)
        if key in OTHER:
            require(status=="Off" and not args,line)
        else:
            size,*route=args
            require(status=="On" and int(size)+1==len(route)==len(set(route)) and
                    route[0]=="Hepta.not_five" and route[-1]==key,line)
        out[key]=(module[6:],i,"引用" if status=="On" else "旁证")
    require(OTHER<=out.keys(),"missing contrast examples")
    return out


def check(index=None,report=None):
    if index is None:index=INDEX.read_text(encoding="utf-8")
    if report is None:report=REPORT.read_text(encoding="utf-8")
    public=names(index)
    used=paths(report)
    require(list(used)==public,"name order")
    book=(ROOT/"证明详解.md").read_text(encoding="utf-8")
    chapters=re.split(r"(?m)^## (\d\d)　([^\n]+)$",book)
    entries=index.split('<a id="ref')
    require(len(entries)==37 and len(chapters)==109,"chapter count")
    require(re.findall(r"\]\(#ref(\d\d)\)",entries[0])==[f"{i:02}"for i in range(1,37)],"jump list")
    modules=set()
    spans={}
    first=4
    nrefs=0
    count=0
    for i,entry in enumerate(entries[1:],1):
        number,title,body=chapters[3*i-2:3*i+1]
        require(number==f"{i:02}" and entry.startswith(f'{number}"></a>\n\n## {number}　{title}\n'),number)
        body,tail=body.split("**源码对读**　",1)
        aliases={x.split()[0] for x in re.findall(r"`([^`\n]+)`",body) if x.split()}
        expected=re.findall(r"\[`(Hepta\.[\w.]+)`\]\(formal/Hepta/(\w+)\.lean\)",tail)
        seen=set()
        found=set()
        span=re.search(r"\[第 (\d+) 至 (\d+) 页\]\(([^)]+)\) · \[正文\]\(([^)]+)\)",entry)
        require(span and int(span[1])==first<=int(span[2]) and span[3]==f"{PDF}#page={first}" and
                span[4]==f"../../证明详解.md#s{number}",("pages",number))
        spans[number]=(first,int(span[2]))
        first=int(span[2])+1
        for line in entry.splitlines():
            if not line.startswith("|`"):continue
            name,mod,numberline,where,link,label,linenumber=ROW.fullmatch(line).groups()
            require(name not in seen and 1<=int(numberline)<=len(source(mod)),line)
            seen.add(name)
            modules.add(mod)
            count+=1
            decl=source(mod)[int(numberline)-1]
            require(re.search(r"(?<![\w'])"+re.escape(name.split(".")[-1])+r"(?![\w'])",decl),
                    ("definition location",name))
            if name==PRIVATE:
                require(number=="34" and mod=="Dual06Part0018" and link=="私有",name)
            else:
                require(link!="私有" and used[name]==(mod,int(linenumber),label),("trace",name))
            if where=="章末":found.add((name,mod))
            else:require(any(name==a or name.endswith("."+a) for a in aliases),("in text",name))
        require(found==set(expected) and len(found)==len(expected),("end references",number))
        nrefs+=len(found)
    require(first==85 and nrefs==174 and count==306 and len(modules)==214,"index counts")
    return spans


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--names",action="store_true",help="print the sorted public names for Paths.lean")
    if p.parse_args().names:
        print(*names(INDEX.read_text(encoding="utf-8")),sep="\n")
    else:
        check()
        print("36 chapters, 306 entries in 214 modules, 174 end references")
        print("284 public names: 281 reachable, 3 outside. One private example checked by source location.")


if __name__=="__main__":
    main()
