"use strict";
// 用法: node test/scope.js
// 带作用域的反应 (交集生命期, docs/EXTENSIONS.md 第 3 节) 在 runtime/rt.js 上:
// 插件 gate 对 agent/created 反应, 子 fiber 依赖该 agent 的条目键 agent#<id>, 在它上面登记一条限制.
// 检查两个方向的撤销, 以及守卫: agent 卸载时, 在限制撤销之前它一项也不撤销.

const assert = require("assert");
const { I, Manager } = require("../runtime/rt.js");

// agent: 提供条目键, 之后再获取一个资源. 资源比 provide 晚入栈, 卸载时先撤; 释放时记下限制还在不在.
function agent(id, seen) {
  const key = `agent#${id}`;
  return {
    name: `agent-${id}`, inject: [], optional: [], provide: [key],
    *body() {
      yield I.provide(key, { id });
      yield I.resource({ acquire: () => null, release: () => seen.push(this.m.contributions(key).length) }, []);
    },
  };
}

const gate = {
  name: "gate", inject: [], optional: [], provide: [],
  *body() {
    yield I.on("agent/created", function* (ev) {
      yield I.put("restrict", { deny: ["rm"] });
    }, { name: "agent", of: (ev) => ev.agent, ports: ["restrict"] });
  },
};

let checks = 0;
function check(name, f) { f(); checks++; console.log(`ok - ${name}`); }

function setup(seed) {
  const m = new Manager();
  const seen = [];
  const a = agent("a1", seen);
  a.m = m;
  const ia = m.install(a);
  const ig = m.install(gate);
  m.settle({ seed });
  m.emit("agent/created", { agent: "a1" });
  m.settle({ seed });
  return { m, ia, ig, seen };
}

check("反应按载荷实例化: 限制登记在 agent#a1 上", () => {
  const { m } = setup(null);
  assert.deepStrictEqual(m.contributions("agent#a1"), [{ port: "restrict", value: { deny: ["rm"] } }]);
});

check("agent 先结束: 限制撤销, 且撤销之前 agent 一项也没撤 (50 个随机调度)", () => {
  for (let seed = 1; seed <= 50; seed++) {
    const { m, ia, seen } = setup(seed);
    m.dispose(ia);
    m.settle({ seed });
    assert.deepStrictEqual(seen, [0], `seed ${seed}`); // 释放 agent 的资源时, 限制已经不在了
    assert.strictEqual(m.contributions("agent#a1"), null);
    // 子 fiber 停在 Inactive (依赖消失), 仍是 gate 的子 fiber, 随 gate 卸载才移除 (Intersect.v 的"撤销后不复活")
    const kids = [...m.fibers.values()].filter((f) => f.parent !== null);
    assert.strictEqual(kids.length, 1);
    assert.strictEqual(kids[0].phase, "inactive");
  }
});

check("插件先结束: 限制撤销, agent 照常", () => {
  for (let seed = 1; seed <= 50; seed++) {
    const { m, ig } = setup(seed);
    m.dispose(ig);
    m.settle({ seed });
    assert.deepStrictEqual(m.contributions("agent#a1"), [], `seed ${seed}`);
    assert.strictEqual([...m.fibers.values()].length, 1);
  }
});

check("agent 不在时反应: 子 fiber 停在 Inactive, 不登记; agent 出现后加载", () => {
  const m = new Manager();
  const seen = [];
  const ig = m.install(gate);
  m.settle();
  m.emit("agent/created", { agent: "a2" });
  m.settle();
  assert.strictEqual(m.bindings.has("agent#a2"), false);
  const a = agent("a2", seen);
  a.m = m;
  m.install(a);
  m.settle();
  assert.deepStrictEqual(m.contributions("agent#a2"), [{ port: "restrict", value: { deny: ["rm"] } }]);
  m.dispose(ig);
  m.settle();
  assert.deepStrictEqual(m.contributions("agent#a2"), []);
});

check("两个 agent 各自一份, 互不影响", () => {
  const m = new Manager();
  const seen = [];
  const a1 = agent("a1", seen); a1.m = m;
  const a2 = agent("a2", seen); a2.m = m;
  const i1 = m.install(a1);
  m.install(a2);
  m.install(gate);
  m.settle();
  m.emit("agent/created", { agent: "a1" });
  m.emit("agent/created", { agent: "a2" });
  m.settle();
  m.dispose(i1);
  m.settle();
  assert.strictEqual(m.contributions("agent#a1"), null);
  assert.deepStrictEqual(m.contributions("agent#a2"), [{ port: "restrict", value: { deny: ["rm"] } }]);
});

console.log(`${checks} checks passed`);
