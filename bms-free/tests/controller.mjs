// Run the page controller separately from the worker, with a small DOM double.
// Exercise stale results and cancellation without relying on a browser or timers.
import {strict as assert} from "node:assert";
import vm from "node:vm";
import {resolveObjectURL} from "node:buffer";

class Element {
  children = [];
  classList = {add(){},remove(){}};
  dataset = {};
  textContent = "";
  value = "";
  append(n) { this.children.push(n); return n }
  replaceChildren() { this.children = [] }
  get cells() { return this.children }
  get firstChild() { return this.children[0] }
  createTHead() { return this.append(new Element()) }
  createTBody() { return this.append(new Element()) }
  insertRow() { return this.append(new Element()) }
  insertCell() { return this.append(new Element()) }
  querySelector() { return this.children[0] }
  querySelectorAll() { return this.children }
  closest() { return this }
  setAttribute(name, value) { this[name] = String(value) }
  focus() {}
}

export async function testController(page, workerTest) {
  const ids = new Map();
  for (const [_, id] of page.matchAll(/\bid="(\w+)"/g)) ids.set(id, new Element());
  const get = id => {assert(ids.has(id), id); return ids.get(id)};
  get("source").value = page.match(/<textarea id="source"[^>]*>([^<]*)</)[1];
  get("assets").textContent = page.match(/id="assets">([^<]+)</)[1];
  get("copyAnswer").append(new Element());
  for (const [id,key,values] of [
    ["modes","mode",["levels","parents","free"]],
    ["format","value",["parents","levels"]],
    ["layout","value",["columns","rows"]],
  ]) {
    for (const value of values) {
      assert(page.includes('data-'+key+'="'+value+'"'));
      get(id).append(new Element()).dataset[key]=value;
    }
  }
  const document = {getElementById:get,createElement:()=>new Element(),querySelectorAll:()=>[]};
  let client, pause = false, slow;
  let done = Promise.withResolvers();
  class Worker {
    constructor(url) {assert(resolveObjectURL(url).size > 1000); client=this}
    terminate() {this.stopped = true}
    async postMessage(data) {
      if (data.assets) {this.onmessage({data:{kind:"ready"}});return}
      const reply = {data:await workerTest(data)};
      const send=()=>this.onmessage(reply);
      if (pause) slow=send;
      else send();
      done.resolve();
    }
  }
  const sandbox={document, Worker, Blob, Response, URL, atob, performance, DecompressionStream, console};
  sandbox.window=sandbox;
  sandbox.WebAssembly=WebAssembly;
  vm.runInNewContext(page.match(/<script>([\s\S]*?)<\/script>/)[1], sandbox, {filename:"app.js"});
  const wait=async()=>{
    await done.promise;
    done=Promise.withResolvers();
  };
  const choose=(id,i)=>get(id).onclick({target:get(id).children[i]});
  const edit=s=>{get("source").value=s;get("source").oninput()};
  const state=(kind,text="")=>{
    assert.equal(get("answerBox").dataset.state,kind);
    assert.equal(get("answer").value,text);
    assert.equal(get("comparison").hidden,kind!=="ok");
    assert.equal(get("copyAnswer").disabled,kind!=="ok");
    assert.equal(get("reuse").disabled,kind!=="ok");
  };
  await wait();
  state("ok","(0,0,0)(1,1,1)(1,1,0)(3,3,3)(3,0,0)(3,0,0)");
  get("original").firstChild.children[1].children[1].cells[2].firstChild.onclick();
  assert(get("selection").textContent.includes("2 → 1"));
  choose("format",1);
  assert.equal(get("answer").value,"(0,0,0)(1,1,1)(1,1,0)(2,2,1)(2,0,0)(2,0,0)");
  choose("layout",1);
  assert.equal(get("source").value,"0 1 0\n0 1 2\n0 1 1");
  choose("layout",0);
  get("examples").children[2].onclick();
  await wait();
  state("unknown");
  assert.equal(get("headline").textContent,"尚未解决");
  choose("modes",0);await wait();state("ok","(0,0,0)(1,1,1)");
  choose("modes",1);await wait();state("ok","(0,0)(1,1)");
  edit("00 01 21");
  state("idle");
  get("run").onclick();await wait();state("invalid");
  assert.match(get("explain").textContent,/第 2 列第 2 行/);
  choose("modes",2);
  assert.equal(get("source").value,"00 01 21");
  await get("run").onclick();await wait();state("ok","(0,0)(1,0)(2,0)(1,0)");
  get("reuse").onclick();state("idle");
  assert.equal(get("source").value,"(0,0)(1,0)(2,0)(1,0)");
  pause=true;
  get("run").onclick();await wait();state("busy");
  get("run").onclick();state("idle");
  assert(client.stopped);
  pause=false;
  edit("000 011 222");
  get("run").onclick();await wait();state("unknown");
  slow();state("unknown");
  get("clear").onclick();state("idle");
  assert.equal(get("source").value,"");
  console.log("OK page controller, three modes, formats, parent chain, cancellation and late reply");
}
