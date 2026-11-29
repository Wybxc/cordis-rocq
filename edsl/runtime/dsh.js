"use strict";
// dsh.js — dsh 宿主服务的端口(见 cordis.js 的 definePort)。require 一次即声明。
//
// 每个端口说明 EDSL 的 put 落到哪个登记 API,以及宿主的登记是 owned 还是 bare
// (checker/lib/host.mjs 文件头;出处是 deepseek-harness 源码):
//
//   tools      put({ name, description, parameters, output, execute, when? })
//                → tools.register(def, { when }),owned(经调用者的 ctx.effect),同层重名抛错
//   webServer  put({ kind?, path, handler })  → webServer.register(route),kind 默认 exact;bare;重名抛错
//              put({ upgrade: path, handler }) → webServer.registerUpgrade(route);bare;重名抛错
//              put({ tapIndex: transform })    → webServer.tapIndex(transform);bare
//
// tools.restrict 只能在 agent 的作用域里用(要 agent.ctx),属于交集生命期(EXTENSIONS.md 第 3 节),
// 还没有端口。

const { definePort } = require("./cordis.js");

definePort("tools", {
  service: "tools",
  put(tools, value) {
    const { when, ...def } = value;
    return tools.register(def, when === undefined ? {} : { when });
  },
});

definePort("webServer", {
  service: "webServer",
  put(ws, value) {
    if (value.upgrade !== undefined) return ws.registerUpgrade({ path: value.upgrade, handler: value.handler });
    if (value.tapIndex !== undefined) return ws.tapIndex(value.tapIndex);
    return ws.register({ kind: value.kind ?? "exact", path: value.path, handler: value.handler });
  },
});

module.exports = {};
