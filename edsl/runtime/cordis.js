"use strict";
// cordis.js — 把 EDSL 生成的插件放到真实的 Cordis 上运行(适配层)。
//
// 生成的插件与 rt.js 用同一种形状:{ name, inject, optional, provide, body },body 是交出指令 I.* 的生成器。
// toCordis(plugin) 把它变成 Cordis 插件 { name, inject, apply },不引用 Cordis 本身,只用 apply 收到的 ctx。
//
// Cordis 与演算的差别(docs/EDSL.md 第 2 节)在这里这样处理:
//
//   - 撤销按 LIFO 串行。Cordis 卸载 fiber 时用 Promise.all 并发执行 fiber 上登记的 disposer(差异 e)。
//     所以 apply 交出的第一项是唯一的 fiber 级 disposer,它按逆序逐项 await 适配层自己维护的撤销栈 acc。
//     ctx.provide、ctx.plugin、ctx.on 会把自己的 disposer 登记到 fiber 上,适配层立即把它摘下(detach),
//     改放进 acc。这是适配层唯一碰 Cordis 内部(fiber._disposables)的地方。
//   - 每个操作是一个原子步。apply 返回 async 生成器,每执行一条指令就交出一次;Cordis 在两次迭代之间
//     检查 epoch,target 变了就停下(放弃加载),已登记的撤销照常执行。
//   - 守卫。Cordis 卸载提供者之前先等全部依赖者卸载(fiber.ts 的 _unload),与演算的 held 相同。
//   - 失败按视图记录(errors/ViewFail.v)。Cordis 里失败的 fiber 只能经 update() 恢复,依赖换了实例也不重跑
//     (Fiber._setEpoch 见 _error 即返回)。演算的 VClear 是:失败只对它所在的视图有效,target 不再是失败时的
//     视图(某个依赖换了提供者、消失)就清除失败,之后照常加载。Cordis 的 epoch(修订号 + 每个依赖实例的 uid)
//     正是视图,所以适配层接住每个 fiber 的 _setEpoch:记下失败那次加载的 epoch,新 epoch 与它不同就清除
//     _error,再交给原来的 _setEpoch(新 epoch 非空即重新加载;为空则停在 PENDING,补发一次状态事件)。
//     这是适配层碰 Cordis 内部的第二处(_setEpoch、_error、_runner、_updateState)。
//   - 只能访问声明过的键。读写都按插件声明的 inject/optional/provide 解析,未声明即失败。
//   - 可选依赖。Cordis 没有可选依赖。有可选依赖的插件变成一个外壳 fiber:它只 inject 必需依赖,
//     监视可选依赖的提供者是否 Active,按在场集 S spawn 内层 fiber(inject 必需依赖 ∪ S);S 变了就
//     dispose 内层,按新的 S 重新 spawn。这就是 Ext/Optional.v 的"在场集变化时一律重载",只是重载的
//     是内层 fiber,外壳本身一直 Active。
//
// 服务有两种:
//   - EDSL 自己的服务只有贡献模型一种形状(docs/OPLIB.md):键 k 的服务值是 Binding,冻结部分 F 加贡献
//     多重集 C,在 Cordis 中的服务名是 svc(k)。
//   - 宿主端口:键 k 对应宿主已有的服务(如 dsh 的 tools、webServer),由 definePort(host, k, port) 声明,
//     只对声明了 host 的插件生效(插件对象的 host 字段;没有 host 的插件,同名键仍是 EDSL 键)。put 落到宿主的
//     登记 API 上,登记返回的 disposer 收进撤销栈:宿主经调用者的 ctx.effect 登记的(owned)从 fiber 上
//     摘下,只返回裸 disposer 的(bare,如 webServer.register)本来就不归任何 fiber,收进来之后同样随
//     卸载、中途失败与放弃加载撤销。宿主拒绝登记(如重名)时抛错,即演算中被拒的操作,加载失败。
//     端口默认没有冻结部分,不能 read;声明了 read 的端口(宿主服务本身作为能力交给载荷,如 dsh 的
//     credentials)read 得到 read(service)。EDSL 插件不能 provide 端口键。
//     service 为 null 的端口是环境端口(如事件总线):不对应宿主服务,不进 Cordis 的 inject,总在场。
//   - 作用域(交集生命期,EXTENSIONS.md 第 3 节):宿主的作用域(如 dsh 的 agent)由 defineScope 声明。
//     带作用域的反应 I.on(ev, h, { name, of, ports }) 的子 fiber 是本 fiber 的子 fiber(本 fiber 卸载时随之
//     撤销),同时监视作用域实例(of(载荷))的结束,结束即 dispose 子 fiber。子 fiber 里 put 到作用域端口的,
//     落到作用域实例自己的上下文上(如 agent.ctx 的 tools.restrict)。演算还保证作用域实例在效应撤销之前
//     一项也不撤销(held);作用域实例不是 EDSL 的 fiber,Cordis 上做不到这一点,见 docs/EDSL.md 10.9。
// 贡献与提供的值经 rt.js 的 seal 包装,撤销时作废(宿主缓存的闭包随之失效)。

const { I, payload, freeze, seal, handle, release, unwrap } = require("./rt.js");

const svc = (k) => "edsl_" + String(k).replace(/[^A-Za-z0-9_]/g, "_");

class Binding {
  constructor(F) { this.F = F; this.C = []; }
}

// 宿主端口:host -> key -> { service: 宿主的服务名或 null(环境端口), shapes: put 值的形状或 null,
//                             put?(service, value, ctx) -> disposer, read?(service) -> value }
const hosts = new Map();
function definePort(host, key, port) {
  if (!hosts.has(host)) hosts.set(host, new Map());
  hosts.get(host).set(key, port);
}
// 宿主的作用域:host -> name -> { ctxOf(v), alive(v), watch(ctx, v, end) -> off, ports: { name: port } }
const scopes = new Map();
function defineScope(host, name, scope) {
  if (!scopes.has(host)) scopes.set(host, new Map());
  scopes.get(host).set(name, scope);
}
const scopeOf = (plugin, name) => (plugin.host ? scopes.get(plugin.host)?.get(name) : undefined);
const once = (f) => { let done = false; return () => { if (done) return; done = true; return f(); }; };

// 插件 plugin 的键 k 是不是端口
const portOf = (plugin, k) => (plugin.host ? hosts.get(plugin.host)?.get(k) : undefined);
const ambient = (plugin, k) => portOf(plugin, k)?.service === null;
// 键在 Cordis 中的服务名
const cname = (plugin, k) => { const p = portOf(plugin, k); return p ? p.service : svc(k); };
// 交给 Cordis 的 inject:环境端口不是服务,不进 inject
const cinject = (plugin, keys) => keys.filter((k) => !ambient(plugin, k)).map((k) => cname(plugin, k));
// put 值的形状(hosts/<host>.json):某一种形状的必需字段都在,且没有多余的字段。前端在展开期/类型上
// 检查同一件事;这里再查一次,手写的程序对象也逃不过。
function checkShape(key, shapes, value) {
  if (!shapes) return;
  const fields = value && typeof value === "object" ? Object.keys(value) : [];
  const ok = shapes.some((sh) => sh.required.every((f) => fields.includes(f))
    && fields.every((f) => sh.required.includes(f) || sh.optional.includes(f)));
  if (!ok) throw new Error(`put ${key}: fields ${fields.join(",")} fit no shape of the port`);
}

// 观察钩子:只供测试(difftest 的 edsl 写法)记录事件,默认什么也不做。
// observe(event, ctx, key, value):event 为 put / unput(贡献生效 / 撤回之后)、provide(提供之后)。
const hooks = { observe: () => {} };

// 外部资源的去向,与 rt.js 的 Manager.resources() 相同(errors/Resource.v)
const resources = { next: 0, held: new Set(), released: [], leaked: [] };

// ctx.provide/ctx.plugin/ctx.on 返回的 disposer 已登记在 fiber 上;摘下来,由 acc 负责
function detach(ctx, dispose) {
  ctx.fiber._disposables.delete(dispose);
  return dispose;
}

// ViewFail:见文件头。每个 fiber 只装一次;fview 是最近一次加载开始时的 epoch,失败时它就是失败的视图
// (Cordis 只在 epoch 未变时把加载记为失败)。
// 视图只看依赖实例的 uid,不看修订号:restart() 只加修订号,而演算的 ORestart 对失败的 fiber 不起作用。
// VClear 只作用于 Inactive 的失败 fiber(演算在 L-Unloaded 时才记下 fview)。失败的加载还在卸载时
// (inertia 在途)视图变了,就等卸载完,再用 _refresh() 按当前的提供者重算一次视图,交回这里判断。
const FVIEW = Symbol("edsl.fview");
const RECHECK = Symbol("edsl.recheck");
const viewOf = (epoch) => (epoch === "__INACTIVE__" ? null : epoch.slice(epoch.indexOf(":") + 1 || epoch.length));
function recheckLater(fiber) {
  if (fiber[RECHECK]) return;
  fiber[RECHECK] = true;
  const wait = () => fiber.inertia.then(() => {
    if (fiber.uid === null) { fiber[RECHECK] = false; return; }
    if (fiber.inertia) return wait();
    fiber[RECHECK] = false;
    fiber._refresh();
  }, () => { fiber[RECHECK] = false; });
  wait();
}
function viewFail(fiber) {
  const installed = fiber[FVIEW] !== undefined;
  fiber[FVIEW] = viewOf(fiber._runner.epoch);
  if (installed) return;
  const setEpoch = fiber._setEpoch;
  fiber._setEpoch = function (epoch) {
    // 已 dispose 的(uid 为 null)走 Cordis 自己的卸载路径,演算里由 LRemove 移除,不必先清除
    if (this._error && this.uid !== null && viewOf(epoch) !== this[FVIEW]) {
      if (this.inertia) { recheckLater(this); return; }
      this._error = undefined;
      if (epoch === this._runner.epoch) this._updateState(() => {}); // FAILED -> PENDING
    }
    return setEpoch.call(this, epoch);
  };
}

// 一次加载:按顺序执行指令,撤销项压入 acc(表头是最近的一项)
function makeApply(plugin, present) {
  const inject = [...plugin.inject, ...present];
  // 箭头函数:普通 function 会被 Cordis 当成类(isConstructor),用 new 调用
  return (ctx) => {
    viewFail(ctx.fiber);
    return (async function* () {
      const acc = [];
      let dead = false;
      yield async () => {
        dead = true;
        while (acc.length) {
          const undo = acc.shift();
          try { await undo(); } catch (e) { ctx.logger.error(e); }
        }
      };

      const binding = (key, own) => {
        // 带作用域的反应里的作用域端口:落到作用域实例的上下文上
        const sc = plugin.scope;
        if (sc && sc.ports.includes(key)) return { port: sc.def.ports[key], service: sc.def.ctxOf(sc.value) };
        if (inject.includes(key)) {
          const port = portOf(plugin, key);
          if (!port) return ctx[svc(key)];
          return { port, service: port.service === null ? null : ctx[port.service] };
        }
        if (plugin.optional.includes(key)) return undefined; // 不在场的可选依赖
        if (plugin.provide.includes(key)) return own;
        throw new Error(`undeclared key ${key}`);
      };
      const owned = new Map(); // 本 fiber 提供的键 -> Binding

      const exec = (ins) => {
        switch (ins.op) {
          case "read": case "readOpt": {
            const b = binding(ins.key, owned.get(ins.key));
            if (!b) {
              if (ins.op === "readOpt") return null;
              throw new Error(`cannot resolve ${ins.key}`);
            }
            if (b.port) {
              if (!b.port.read) throw new Error(`host port ${ins.key} cannot be read`);
              return b.port.read(b.service);
            }
            return b.F;
          }
          case "put": {
            const b = binding(ins.key, owned.get(ins.key));
            if (!b) throw new Error(`cannot resolve ${ins.key}`);
            const cell = { revoked: false, who: `${plugin.name} put ${ins.key}` };
            if (b.port) {
              if (!b.port.put) throw new Error(`host port ${ins.key} takes no put`);
              checkShape(ins.key, b.port.shapes, ins.value);
              const undo = b.port.put(b.service, seal(ins.value, cell), ctx);
              detach(ctx, undo); // owned 的从 fiber 上摘下;bare 的本来就不在 fiber 上
              hooks.observe("put", ctx, ins.key, ins.value);
              acc.unshift(async () => {
                await undo();
                cell.revoked = true;
                hooks.observe("unput", ctx, ins.key, ins.value);
              });
              return undefined;
            }
            const entry = { value: seal(ins.value, cell) };
            b.C.push(entry);
            hooks.observe("put", ctx, ins.key, ins.value);
            acc.unshift(() => {
              b.C = b.C.filter((e) => e !== entry);
              cell.revoked = true;
              hooks.observe("unput", ctx, ins.key, ins.value);
            });
            return undefined;
          }
          case "provide": {
            if (!plugin.provide.includes(ins.key) || portOf(plugin, ins.key)) throw new Error(`EConflict ${ins.key}`);
            const cell = { revoked: false, who: `${plugin.name} provide ${ins.key}` };
            const b = new Binding(seal(ins.value, cell));
            const withdraw = detach(ctx, ctx.provide(svc(ins.key), b)); // 键已被占用时抛错,即 EConflict
            owned.set(ins.key, b);
            hooks.observe("provide", ctx, ins.key, b);
            acc.unshift(async () => { await withdraw(); cell.revoked = true; owned.delete(ins.key); });
            return undefined;
          }
          case "spawn": {
            const child = ctx.plugin(toCordis(ins.plugin));
            const dispose = detach(ctx, child.dispose);
            acc.unshift(() => dispose());
            return undefined;
          }
          case "on": {
            const react = {
              name: `${plugin.name}/on:${String(ins.event)}`, host: plugin.host, inject, optional: [], provide: [],
              body: null,
            };
            const sc = ins.scope ? scopeOf(plugin, ins.scope.name) : null;
            if (ins.scope && !sc) throw new Error(`unknown scope ${ins.scope.name}`);
            const off = detach(ctx, ctx.on(ins.event, (arg) => {
              if (dead) return;
              // 宿主插件的事件载荷是宿主的对象(如 agent),不冻结
              const a = plugin.host ? arg : freeze(arg);
              let child = { ...react, body: () => ins.handler(a) };
              let v;
              if (sc) {
                v = ins.scope.of(a);
                if (!sc.alive(v)) return; // 作用域实例已经不在:目标为 ⊥,不加载
                child = { ...child, scope: { def: sc, value: v, ports: ins.scope.ports } };
              }
              const fib = ctx.plugin(toCordis(child));
              const dispose = once(detach(ctx, fib.dispose));
              acc.unshift(() => dispose());
              if (sc) {
                const end = detach(ctx, sc.watch(ctx, v, () => dispose()));
                acc.unshift(() => end());
              }
            }));
            acc.unshift(() => off());
            return undefined;
          }
          case "resource": {
            const h = ins.mod.acquire(...ins.args.map(unwrap));
            const token = resources.next++;
            const hd = handle(h); // 交回程序的是不透明句柄(rt.js 的 handle)
            resources.held.add(token);
            acc.unshift(() => {
              release(hd);
              resources.held.delete(token);
              try {
                ins.mod.release(h);
                resources.released.push(token);
              } catch (e) {
                resources.leaked.push({ token, who: plugin.name, why: String(e?.message ?? e) });
              }
            });
            return hd;
          }
          case "fail":
            throw new Error(ins.why);
          default:
            throw new Error(`bad instruction ${ins.op}`);
        }
      };

      const gen = plugin.body();
      let last;
      while (true) {
        const r = gen.next(last);
        if (r.done) return;
        last = exec(r.value);
        yield; // 一条指令一次迭代,Cordis 在下一次 next 之前检查 epoch
      }
    })();
  };
}

// 有可选依赖的插件:外壳按在场集 spawn 内层
function makeShell(plugin) {
  return (ctx) => {
    let cur = null, curSet = null, queue = Promise.resolve(), dead = false;
    const presentSet = () => plugin.optional.filter((k) => ambient(plugin, k) || ctx.get(cname(plugin, k)) !== undefined);
    const same = (a, b) => a.length === b.length && a.every((k, i) => k === b[i]);
    // 换内层是一串异步动作,排成队列;外壳卸载时先停队列,再卸载当前的内层。
    // 内层的 disposer 从外壳 fiber 上摘下,只由这里负责,否则外壳卸载后排队的任务还可能再 spawn 一个。
    const sync = () => {
      queue = queue.then(async () => {
        if (dead) return;
        const s = presentSet();
        if (curSet && same(s, curSet)) return;
        if (cur) { const c = cur; cur = null; await c(); }
        if (dead) return;
        curSet = s;
        const inner = ctx.plugin({ name: plugin.name, inject: cinject(plugin, [...plugin.inject, ...s]), apply: makeApply(plugin, s) });
        cur = detach(ctx, inner.dispose);
      }).catch((e) => ctx.logger.error(e));
    };
    ctx.on("internal/service", sync);
    ctx.on("internal/status", sync);
    sync();
    return async () => {
      dead = true;
      await queue;
      if (cur) { const c = cur; cur = null; await c(); }
    };
  };
}

const cache = new WeakMap();
function toCordis(plugin) {
  let p = cache.get(plugin);
  if (!p) {
    p = plugin.optional.length
      ? { name: plugin.name, inject: cinject(plugin, plugin.inject), apply: makeShell(plugin) }
      : { name: plugin.name, inject: cinject(plugin, plugin.inject), apply: makeApply(plugin, []) };
    cache.set(plugin, p);
  }
  return p;
}

// 观察:键 k 当前的贡献(提供者 Active 时),与 rt.js 的 Manager.contributions 相同
function contributions(ctx, key) {
  const b = ctx.get(svc(key));
  return b ? b.C.map((e) => e.value) : null;
}

module.exports = { I, payload, toCordis, contributions, resources, svc, hooks, Binding, definePort, defineScope };
