// All runtime assets come from the page. No HTTP or file access is needed.
"use strict";
const base = "https://bms.invalid/";
let engine;
let jsAPI;

async function inflate(raw) {
  const bytes = Uint8Array.from(atob(raw), c => c.charCodeAt(0));
  const stream = new Blob([bytes]).stream().pipeThrough(new DecompressionStream("gzip"));
  return new Uint8Array(await new Response(stream).arrayBuffer());
}

async function initialize(assets) {
  const files = new Map([
    [base + "pyodide.asm.wasm", ["wasm", "application/wasm"]],
    [base + "pyodide-lock.json", ["lock", "application/json"]],
    [base + "python_stdlib.zip", ["stdlib", "application/zip"]],
  ]);
  self.fetch = async url => {
    const entry = files.get(String(url));
    if (!entry) throw new Error("离线换算器拒绝外部请求");
    const [key, type] = entry;
    return new Response(await inflate(assets[key]), {headers: {"Content-Type": type}});
  };
  engine = await loadPyodide({indexURL: base, stdin: () => undefined});
  files.clear();
  self.fetch = () => Promise.reject(new Error("离线运行"));
  const sources = JSON.parse(new TextDecoder().decode(await inflate(assets.sources)));
  for (const [path, text] of Object.entries(sources)) {
    const target = "/bms/" + path;
    engine.FS.mkdirTree(target.slice(0, target.lastIndexOf("/")));
    engine.FS.writeFile(target, text);
  }
  engine.runPython([
    "import sys",
    "sys.dont_write_bytecode = True",
    "sys.path[:0] = ['/bms/engine', '/bms']",
    "import converter",
    "import free_solver, free_chain, ordinary_total, marked_fast",
  ].join("\n"));
  jsAPI = engine.globals.get("converter").run_json;
}

self.onmessage = async ({data}) => {
  const {id, assets, request} = data;
  try {
    if (assets) {
      await initialize(assets);
      self.postMessage({kind: "ready"});
      return;
    }
    const result = JSON.parse(jsAPI(JSON.stringify(request)));
    self.postMessage({id, kind: "answer", result});
  } catch (e) {
    self.postMessage({id, kind: "error", message: String(e)});
  }
};
