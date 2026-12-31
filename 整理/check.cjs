// 用最小 DOM 替身测试项目内题表的选题和数据逻辑。不联网，不访问浏览器，不测试排版。
const path=require("node:path"), fs=require("node:fs"), vm=require("node:vm"), assert=require("node:assert/strict");
const root=path.resolve(__dirname,"..");
const raw=fs.readFileSync(path.join(root,"题表.html"),"utf8");
const [source]=[raw.match(/<script>([\s\S]+)<\/script>/)[1]];
const allElements=[], index=new Map(), events={};
const location={fragment:"",get hash(){return this.fragment},set hash(v){this.fragment="#"+v.replace(/^#/,"")}};
class Element {
  constructor(tag){
    this.tag=tag;this.children=[];this.className="";this.attrs={};this.events={};
    this.classList={add:v=>{this.className=v},remove:v=>{if(this.className===v)this.className=""}};
    allElements.push(this);
  }
  set id(value){assert(!index.has(value));index.set(value,this)}
  setAttribute(k,v){this.attrs[k]=v}
  addEventListener(k,f){this.events[k]=f}
  append(x){this.children.push(x)}
  replaceChildren(){this.children=[]}
  focus(){this.focused=true}
}
for(const m of raw.slice(0,raw.indexOf("<script>")).matchAll(/<(\w+)\b[^>]*\sid="([^"]+)"/g))new Element(m[1]).id=m[2];
const doc={
  createElement:tag=>new Element(tag),
  getElementById:id=>{assert(index.has(id),id);return index.get(id)},
  querySelector(s){assert.equal(s,".wrap");return {scrollWidth:0,clientWidth:0}},
  querySelectorAll(s){
    if(s==="[aria-pressed=true]")return allElements.filter(e=>e.attrs["aria-pressed"]==="true");
    if(s==="th.mark")return allElements.filter(e=>e.tag==="th"&&e.className==="mark");
    assert.fail(s);
  }
};
const data=JSON.parse(source.match(/const rows = (.*);/)[1]);
vm.runInNewContext(source,{document:doc,location,window:{addEventListener:(k,f)=>events[k]=f}},{timeout:5000});
const buttons=allElements.filter(x=>Object.hasOwn(x.attrs,"aria-pressed"));
assert.equal(buttons.length,843);
const byName=new Map(buttons.map(b=>[b.attrs["aria-label"].split("，")[0],b]));
assert.equal(byName.size,843);
const read=k=>index.get(k).textContent;
assert.equal(read("title"),"正 7 边形 · 5 等分");
for(const row of data){
  const [n,k,old,kind,pub,note,gap,first,others,cmd]=row;
  const title="正 "+n+" 边形 · "+k+" 等分";
  const button=byName.get(title);
  button.onclick();events.hashchange();
  assert.equal(location.hash,"#"+n+"-"+k);assert.equal(read("title"),title);
  assert.equal(read("state"),kind==="沿用起始表"?old:kind);
  assert.equal(read("gap"),gap);assert.equal(read("cmd"),cmd);
  assert.equal(doc.querySelectorAll("[aria-pressed=true]").length,1);
  assert.equal(button.attrs["aria-pressed"],"true");
  assert.equal(doc.querySelectorAll("th.mark").length,old==="表外"?0:2);
  const links=index.get("files").children.map(x=>x.href);
  assert.deepEqual(links,[first,...others.split(" | ")].filter(Boolean));
  for(const link of links)assert(fs.existsSync(path.join(root,link)),link);
  if(n===10&&k===14){button.events.keydown({key:"ArrowDown",preventDefault(){}});events.hashchange();assert.equal(read("title"),"正 11 边形 · 14 等分")}
}
const stop=data.filter(x=>x[2]==="未定"&&x[3]==="未解有记录").map(x=>x[0]+"-"+x[1]);
assert.equal(stop.length,27);
assert.deepEqual(data.filter(r=>r[3]==="不可能性证明稿").map(r=>r.slice(0,2)),[[11,5],[13,5],[17,5]]);
assert.deepEqual(data.filter(r=>r[3]==="Lean 已证明不可分").map(r=>r.slice(0,2)),[[7,5]]);
assert.deepEqual(data.filter(r=>r[3]==="Lean 已证明可分").map(r=>r.slice(0,2)),[[9,24]]);
location.hash=stop[0];events.hashchange();
for(const field of ["next","prev"]){
  for(let i=0;i<stop.length;i++){
    assert.equal(location.hash,"#"+stop[(field==="next"?i:stop.length-i)%stop.length]);
    index.get(field).onclick();events.hashchange();
  }
  assert.equal(location.hash,"#"+stop[0]);
}
console.log("逐题索引逻辑通过 843 题，27 个表内专项断点可双向遍历。");

