"use strict";
const $ = id => document.getElementById(id);
const source = $("source"), output = $("answer");
const examples = {
  levels: [
    ["原版三列", "(0,0,0)(1,1,0)(2,2,1)"],
    ["两行四列", "(0,0)(1,0)(2,0)(3,1)"],
    ["多根", "(0,0)(0,0)(1,1)(2,0)"],
  ],
  parents: [
    ["跳过近父", "(0,0)(1,0)(2,0)(3,1)"],
    ["多根", "(0,0)(0,0)(1,1)(2,0)"],
    ["两行五列", "(0,0)(0,0)(1,1)(2,2)(3,3)"],
  ],
  free: [
    ["三行三列", "(0,0,0)(1,1,1)(0,2,1)"],
    ["两行六列", "(0,0)(1,1)(2,1)(0,2)(3,3)(0,5)"],
    ["未解例", "(0,0,0)(1,1,1)(0,2,2)"],
  ],
};
const labels = {parents:"父地址", levels:"层级"};
let mode = "free", layout = "columns", format = "parents";
let worker, loading, busy = false, serial = 0, epoch = 0, result, started = 0;
let preset = true;
const asColumns = row => row.map(c => "(" + c.join(",") + ")").join("");
const asRows = row => row[0].map((_,r) => row.map(c => c[r]).join(" ")).join("\n");
const serialize = row => layout === "columns" ? asColumns(row) : asRows(row);
const shape = row => row[0].length + " 行 × " + row.length + " 列";
const currentInput = () => mode === "levels" ? result.inputLevels : result.input;

function select(id, value, key = "value") {
  for (const b of $(id).querySelectorAll("button")) b.setAttribute("aria-pressed", b.dataset[key] === value);
}
function hint() {
  const convention = mode === "levels" ? "填原版层级。" : "填绝对列号，0 表示无父。";
  $("tip").textContent = convention + (layout === "columns" ?
    "每对括号是一列，列内从第 1 行写起。" : "每行一行数，格间用空格分开。");
  source.placeholder = layout === "columns" ? "例如 (0,0)(1,0)(2,1)" : "0 1 2\n0 0 1";
}
function renderExamples() {
  $("examples").replaceChildren();
  for (const [name, text] of examples[mode]) {
    const b = document.createElement("button");
    b.textContent = name;
    b.title = text;
    b.onclick = () => chooseExample(text);
    $("examples").append(b);
  }
}
function chooseExample(text) {
  if (busy) resetWorker();
  preset = true;
  source.value = serialize([...text.matchAll(/\(([^)]+)\)/g)].map(m => m[1].split(",").map(Number)));
  run();
}

function status(kind, title, note = "") {
  result = undefined;
  $("answerBox").dataset.state = kind;
  output.value = "";
  output.hidden = true;
  $("message").hidden = false;
  $("headline").textContent = title;
  $("explain").textContent = note;
  $("state").textContent = $("size").textContent = $("elapsed").textContent = "";
  $("outputTip").textContent = "";
  $("trace").textContent = "";
  $("original").replaceChildren();
  $("normalized").replaceChildren();
  $("comparison").hidden = true;
  $("copyAnswer").disabled = $("reuse").disabled = true;
  $("copyAnswer").querySelector("span").textContent = "复制结果";
  busy = kind === "busy";
  $("run").innerHTML = busy ? "停止计算" : '标准化 <svg><use href="#arrow"/></svg>';
  if (kind === "unknown") $("outputTip").textContent = "可继续修改输入或切换示例。";
}
function resetWorker() {
  epoch++;
  serial++;
  worker?.terminate();
  worker = loading = undefined;
  busy = false;
}
function invalidate() {
  if (busy) resetWorker();
  serial++;
  status("idle","等待标准化","输入矩阵后，点击“标准化”或按 Ctrl + Enter。");
}
function fail(message) {
  console.error(message);
  resetWorker();
  status("error", "计算未完成", "请重试，或使用仓库内的 Python 版本。没有生成标准式。");
}
function initialize() {
  if (loading) return loading;
  const incarnation = ++epoch;
  loading = (async () => {
    const {worker: src, ...assets} = JSON.parse($("assets").textContent);
    const raw = Uint8Array.from(atob(src), c => c.charCodeAt(0));
    const script = new Blob([raw]).stream().pipeThrough(new DecompressionStream("gzip"));
    const bytes = await new Response(script).arrayBuffer();
    if (incarnation !== epoch) return;
    const url = URL.createObjectURL(new Blob([bytes], {type:"text/javascript"}));
    try { worker = new Worker(url); } finally { URL.revokeObjectURL(url); }
    const runtime = worker;
    return new Promise(resolve => {
      runtime.onerror = e => {if (incarnation === epoch) fail(e.message)};
      runtime.onmessageerror = () => {if (incarnation === epoch) fail("无法读取工作线程的消息")};
      runtime.onmessage = ({data}) => {
        if (incarnation !== epoch) return;
        if (data.kind === "ready") {resolve(runtime); return}
        if (data.kind === "error") {fail(data.message); return}
        if (data.id !== serial || !busy) return;
        try { show(data.result); } catch (err) {fail(err)}
      };
      runtime.postMessage({assets});
    });
  })();
  return loading;
}
async function run() {
  if (busy) {
    resetWorker();
    status("idle","已停止","本次计算没有生成标准式。");
    return;
  }
  const request = {mode, layout, text: source.value};
  if (!request.text.trim()) {status("invalid","请输入矩阵","请至少输入一列。"); return}
  if (!window.Worker || !window.WebAssembly || !window.DecompressionStream) {
    status("error","浏览器不支持离线计算","需要支持 Web Worker、WebAssembly 和 DecompressionStream 的浏览器。");
    return;
  }
  const id = ++serial;
  status("busy", worker ? "正在标准化" : "正在准备离线换算器", worker ? "" : "首次加载可能需要几秒钟。");
  try {
    const runtime = await initialize();
    if (id !== serial || !runtime) return;
    $("headline").textContent = "正在标准化";
    $("explain").textContent = "较大的矩阵可能需要更长时间。";
    started = performance.now();
    runtime.postMessage({id, request});
  } catch (e) {if (id === serial) fail(e)}
}
function show(v) {
  if (v.status === "invalid") {status("invalid","输入有误",v.message); return}
  if (v.status === "unknown") {
    status("unknown","尚未解决","现有规则未能给出完整推导，暂不输出标准式。");
    $("size").textContent = "输入 " + shape(v.input);
    return;
  }
  if (v.status !== "ok" || !v.parents?.length || !v.rules?.length || v.mode !== mode) {
    throw new Error("结果不完整");
  }
  status("ok","");
  result = v;
  output.hidden = false;
  $("message").hidden = true;
  $("state").textContent = "✓ 已标准化";
  $("size").textContent = shape(v.parents);
  $("elapsed").textContent = Math.ceil(performance.now()-started) + " ms";
  $("copyAnswer").disabled = $("reuse").disabled = false;
  const paper = v.rules[0] !== "ordinary" && v.rules[0] !== "marked";
  $("ruleKind").textContent = paper ? "任意父项 · 纸面证明" :
    v.rules[0] === "ordinary" ? "原版 BM4 算法" : "满足祖先条件的标记父项算法";
  $("basis").textContent = paper ?
    "下面列出求解器使用的规则。结果已通过标准性和层级回读检查。网页没有运行 Lean，部分规则只有纸面证明。" :
    "该算法已有 Lean 形式化证明。网页执行独立的程序实现，并检查输出的标准性与层级回读。";
  $("trace").textContent = v.rules.join(" → ");
  $("comparison").hidden = false;
  display();
}

function display() {
  select("format",format);
  if (!result) return;
  const row = result[format];
  output.value = asColumns(row);
  $("copyAnswer").querySelector("span").textContent = "复制结果";
  $("outputTip").textContent = format === "levels" ?
    "层级是沿本行父链走到无父列的步数。" : "父地址从第 1 列开始编号，0 表示无父。";
  $("inputTitle").textContent = mode === "levels" ? "输入 · 层级" : "输入 · 父地址";
  $("outputTitle").textContent = "标准式 · " + labels[format];
  $("caption").textContent = "第 1 行在上方，列号从 1 开始";
  $("inShape").textContent = shape(currentInput());
  $("outShape").textContent = shape(row);
  $("selection").textContent = "点选任一格，查看该格的父地址和本行祖先链。";
  draw("original", currentInput(), result.input);
  draw("normalized", row, result.parents);
}
function draw(id, values, pointers) {
  const target = $(id);
  target.replaceChildren();
  // Windowing keeps very wide answers available for copying without building a huge DOM.
  const width = Math.min(values.length, 128);
  const height = Math.min(48, values[0].length);
  const table = document.createElement("table");
  const tr = table.createTHead().insertRow();
  for (let i=0; i<width; i++) {
    const th = document.createElement("th"); th.scope="col"; th.textContent=i+1; tr.append(th);
  }
  const body = table.createTBody();
  for (let r=0; r<height; r++) {
    const row = body.insertRow();
    for (let j=0; j<width; j++) {
      const v = values[j][r], b = document.createElement("button");
      b.textContent = v;
      if (!v) b.classList.add("zero");
      b.title = "第 " + (j+1) + " 列，第 " + (r+1) + " 行";
      b.setAttribute("aria-label",b.title+"，值 "+v);
      b.onclick = () => {
        document.querySelectorAll(".selected,.ancestor").forEach(n=>n.classList.remove("selected","ancestor"));
        b.classList.add("selected");
        const path = [];
        for (let pos=pointers[j][r]; pos; pos=pointers[pos-1][r]) {
          path.push(pos);
          row.cells[pos-1].firstChild.classList.add("ancestor");
        }
        const head = id === "original" ? "输入" : "标准式";
        $("selection").textContent = head+" · "+b.title+"　父地址 "+(path[0]||0)+
          "　层级 "+path.length+"　"+(path.length ? "祖先链 "+path.join(" → ") : "无父项");
      };
      row.insertCell().append(b);
    }
  }
  target.append(table);
  if (values.length>width || values[0].length>height) {
    const notice = document.createElement("p");
    notice.className="sub";
    notice.textContent="仅预览左上 "+height+" 行 × "+width+" 列。上方文本为完整矩阵。";
    target.append(notice);
  }
}
$("modes").onclick = e=>{
  const next=e.target.closest("button")?.dataset.mode;
  if (!next || mode === next) return;
  invalidate();
  mode=next;
  select("modes",mode,"mode");
  format = mode==="levels" ? "levels" : "parents";
  display(); hint(); renderExamples();
  if (preset) chooseExample(examples[mode][0][1]);
};
$("layout").onclick = e=>{
  const value=e.target.closest("button")?.dataset.value;
  if (!value || value===layout) return;
  layout=value;
  select("layout",layout); hint();
  if (result) source.value=serialize(currentInput());
  else {preset=false;invalidate()}
};
$("format").onclick = e=>{
  const value=e.target.closest("button")?.dataset.value;
  if (value) {format=value;display()}
};
source.oninput=()=>{preset=false;invalidate()};
source.onkeydown=e=>{
  if ((e.ctrlKey||e.metaKey)&&e.key==="Enter") {e.preventDefault();if (!busy) run()}
};
$("run").onclick=run;
$("clear").onclick=()=>{preset=false;source.value="";invalidate();source.focus()};
$("reuse").onclick=()=>{
  source.value=serialize(mode==="levels" ? result.levels : result.parents);
  preset=false;invalidate();source.focus();
};
$("copyAnswer").onclick=async()=>{
  const id=serial, val=output.value;
  let ok=false;
  try { await navigator.clipboard.writeText(val);ok=true } catch {
    if (id!==serial || output.value!==val) return;
    output.focus();output.select();
    try {ok=document.execCommand("copy")} catch {}
  }
  if (id!==serial || output.value!==val) return;
  const b=$("copyAnswer").querySelector("span");
  b.textContent=ok ? "已复制" : "请按 Ctrl + C";
  setTimeout(()=>{if (id===serial) b.textContent="复制结果"},1800);
};
$("help").onclick=()=>$("guide").showModal();
$("about").onclick=()=>{
  $("licenseText").textContent=JSON.parse($("notices").textContent);
  $("licenses").showModal();
};
for (const b of document.querySelectorAll(".close")) b.onclick=()=>b.closest("dialog").close();
hint();renderExamples();run();
