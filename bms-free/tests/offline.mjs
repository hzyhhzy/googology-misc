// Exercise the exact WebAssembly runtime and Python bundle embedded in index.html.
// Only Node built-ins. No server, network, installed Pyodide or headless browser.
import {readFileSync} from "node:fs";
import {gunzipSync} from "node:zlib";
import {spawnSync} from "node:child_process";
import vm from "node:vm";
import assert from "node:assert/strict";
import {testController} from "./controller.mjs";

const page = readFileSync(new URL("../index.html", import.meta.url),"utf8");
const {worker, ...assets} = JSON.parse(page.match(/<script type="application\/json" id="assets">([^<]+)</)[1]);
const code = gunzipSync(Buffer.from(worker,"base64")).toString("utf8");
const answers = [];
const ctx = vm.createContext({
  console, setTimeout, clearTimeout, setInterval, clearInterval, structuredClone, queueMicrotask,
  TextDecoder, TextEncoder, URL, Blob, Response, Request, Headers, AbortSignal, AbortController, URLSearchParams,
  Uint8Array, ArrayBuffer, DataView, TypeError, Error, WebAssembly, atob, btoa, DecompressionStream,
  performance, crypto:globalThis.crypto, navigator:{userAgent:"Worker"},
  location: new URL("blob:null/a"),
  postMessage: data => answers.push(JSON.parse(JSON.stringify(data))),
  importScripts: () => {throw Error("unexpected runtime dependency")},
  fetch: () => {throw Error("unexpected network request")},
});
ctx.self=ctx;
vm.runInContext(code,ctx,{filename:"converter-worker.js"});
await ctx.onmessage({data:{assets}});
assert.equal(answers[0]?.kind,"ready",answers[0]?.message);
const processResult=spawnSync(process.env.PYTHON || "python",["-B","tests/converter_test.py","--fixtures"],{
  cwd:new URL("../",import.meta.url),encoding:"utf8", maxBuffer:16*1024*1024
});
assert.equal(processResult.status,0,processResult.stderr);
const cases=JSON.parse(processResult.stdout);
let id=0;
for (const [request,expected] of cases) {
  await ctx.onmessage({data:{id:++id,request}});
  const reply=answers.at(-1);
  assert.equal(reply.kind,"answer",JSON.stringify([request,reply.message]));
  assert.equal(reply.id,id);
  assert.deepEqual(reply.result,expected);
}
console.log("OK",id,"offline worker requests match native Python");
await testController(page, async data => {
  await ctx.onmessage({data});
  return answers.at(-1);
});
