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
//   events     环境端口(不是服务,总在场)。put({ event, handler }) → ctx.on(event, handler),owned。
//              监听器是对事件总线的贡献(OPLIB 第 5 节):随卸载撤销,卸载后宿主缓存的 handler 调用即抛错。
//              与 I.on 不同:I.on 的反应是子 fiber,效应入栈;这里的 handler 是载荷,只在调用期运行。
//   credentials / connection / deepseekAccount / sessionTitle
//              只读端口:read 得到宿主服务本身,作为能力交给载荷(载荷在调用期用它)。服务换了实例,
//              Cordis 按 inject 重载依赖者,与读一个 EDSL 提供者的 F 相同;可选的(deepseekAccount、
//              sessionTitle 在老宿主上没有)写进 optional,出现或消失时重载。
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

definePort("events", {
  service: null,
  put(_, value, ctx) {
    return ctx.on(value.event, value.handler);
  },
});

for (const s of ["credentials", "connection", "deepseekAccount", "sessionTitle"])
  definePort(s, { service: s, read: (service) => service });

module.exports = {};
