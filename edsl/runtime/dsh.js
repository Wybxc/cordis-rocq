"use strict";
// dsh.js — dsh 宿主服务的端口(见 cordis.js 的 definePort)。require 一次即声明。
//
// 端口的元数据(服务名、能否 read、put 值的形状)在 ../hosts/dsh.json,前端(Racket、OCaml)按同一张表在
// 展开期/类型上检查;这里只给出每个端口的 put 落到哪个登记 API,并核对两边列出的端口相同。
// 插件声明 host: "dsh" 时,这些键才是端口;没有声明 host 的插件,同名的键仍是普通的 EDSL 键。
//
// 宿主的登记是 owned 还是 bare(checker/lib/host.mjs 文件头;出处是 deepseek-harness 源码):
//
//   tools      put({ name, description, parameters, output, execute, when? })
//                → tools.register(def, { when }),owned(经调用者的 ctx.effect),同层重名抛错
//              put({ guard })                  → tools.guard(guard):调度时的同步否决,owned
//              read 得到 tools 服务本身(载荷查询工具表用;登记一律经 put)
//   webServer  put({ kind?, path, handler })  → webServer.register(route),kind 默认 exact;bare;重名抛错
//              put({ upgrade, handler })       → webServer.registerUpgrade({ path: upgrade, handler });bare;重名抛错
//              put({ tapIndex })               → webServer.tapIndex(tapIndex);bare
//              read 得到 webServer 服务本身(载荷查询用,如 protocol)
//   events     环境端口(不是服务,总在场)。put({ event, handler }) → ctx.on(event, handler),owned。
//              监听器是对事件总线的贡献(OPLIB 第 5 节):随卸载撤销,卸载后宿主缓存的 handler 调用即抛错。
//              与 I.on 不同:I.on 的反应是子 fiber,效应入栈;这里的 handler 是载荷,只在调用期运行。
//   credentials / connection / deepseekAccount / sessionTitle / sessions / agents
//              只读端口:read 得到宿主服务本身,作为能力交给载荷(载荷在调用期用它)。服务换了实例,
//              Cordis 按 inject 重载依赖者,与读一个 EDSL 提供者的 F 相同;可选的(deepseekAccount、
//              sessionTitle 在老宿主上没有)写进 optional,出现或消失时重载。
//
// 作用域 agent(交集生命期,EXTENSIONS.md 第 3 节;docs/EDSL.md 10.9):
//   作用域实例是 agent/created 载荷里的 agent 对象,它的上下文是 agent.ctx。agent/disposed(载荷的 agent
//   是同一个对象)即结束。
//   restrict   put({ deny, allow? } 或 { allow }) → agent.ctx 上的 tools.restrict(filter),限制 agent 能看到的
//              全局工具;返回的 disposer 收进反应子 fiber 的撤销栈。空的过滤器、未登记的工具名都会抛错。

const { definePort, defineScope } = require("./cordis.js");
const table = require("../hosts/dsh.json");

const puts = {
  tools(tools, value) {
    if (value.guard !== undefined) return tools.guard(value.guard);
    const { when, ...def } = value;
    return tools.register(def, when === undefined ? {} : { when });
  },
  webServer(ws, value) {
    if (value.upgrade !== undefined) return ws.registerUpgrade({ path: value.upgrade, handler: value.handler });
    if (value.tapIndex !== undefined) return ws.tapIndex(value.tapIndex);
    return ws.register({ kind: value.kind ?? "exact", path: value.path, handler: value.handler });
  },
  events(_, value, ctx) {
    return ctx.on(value.event, value.handler);
  },
};

for (const [key, meta] of Object.entries(table.ports)) {
  if (meta.put && !puts[key]) throw new Error(`dsh.js: port ${key} has put shapes but no register API`);
  definePort("dsh", key, {
    service: meta.service,
    shapes: meta.put ?? null,
    put: meta.put ? puts[key] : undefined,
    read: meta.read ? (service) => service : undefined,
  });
}
for (const key of Object.keys(puts))
  if (!table.ports[key]?.put) throw new Error(`dsh.js: ${key} is not a put port in hosts/dsh.json`);

const scopedTools = (agentCtx) => agentCtx?.get?.("tools") ?? agentCtx?.tools;
const scopePuts = {
  agent: {
    restrict(agentCtx, value) { return scopedTools(agentCtx).restrict(value); },
  },
};
const scopeLife = {
  agent: {
    ctxOf: (agent) => agent?.ctx,
    alive: (agent) => agent?.ctx !== undefined && agent.ctx.fiber?.uid !== null,
    watch: (ctx, agent, end) => ctx.on("agent/disposed", (p) => { if (p?.agent === agent) end(); }),
  },
};
for (const [name, meta] of Object.entries(table.scopes)) {
  const ports = {};
  for (const [key, pm] of Object.entries(meta.ports)) {
    if (!scopePuts[name]?.[key]) throw new Error(`dsh.js: scope port ${name}.${key} has no register API`);
    ports[key] = { service: null, shapes: pm.put, put: scopePuts[name][key] };
  }
  defineScope("dsh", name, { ...scopeLife[name], ports });
}

module.exports = {};
