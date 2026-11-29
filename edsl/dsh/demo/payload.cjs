"use strict";
// 演示插件的载荷: 只拿到参数, 拿不到 ctx (docs/EDSL.md 5.1). I.lazy(p, [kind, ...args]) 第一次调用时构造.
const factories = {
  // 路由处理器: 回一行文本
  route: (label) => (req, res) => { res.statusCode = 200; res.setHeader("content-type", "text/plain"); res.end(`edsl-demo ${label}`); },
  // 工具的 execute 与 render
  execute: (label) => async () => `edsl-demo ${label}`,
  render: () => (args, value) => [{ type: "text", text: String(value) }],
};
module.exports = (kind, ...args) => factories[kind](...args);
