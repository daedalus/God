# Gödel's ontological argument in TLA+

A finite-model encoding of Gödel's ontological argument (Scott's variant, with
`φ(x)` in Df.2), model-checked with TLC (tla2tools v1.8.0).

## Files

The Lean proof of the same argument is in [`../lean/Godel.lean`](../lean/Godel.lean).


| File | Purpose |
|---|---|
| `Ontological.tla` | The spec: axioms, definitions, theorems, invariants |
| `models/th_d2w2.cfg` | Th.1–Th.4, modal collapse, uniqueness — 2 individuals, 2 worlds |
| `models/th_d3w1.cfg` | Th.1–Th.4 — 3 individuals, 1 world |
| `models/sat_d2w1.cfg` | Consistency of Scott's axioms — 2 individuals, 1 world |
| `models/sat_d2w2.cfg` | Consistency of Scott's axioms — 2 individuals, 2 worlds |
| `models/orig_d3w1.cfg` | Consistency of Gödel's original Df.2 — 3 individuals, 1 world |
| `check.py` | Independent brute-force cross-check of the same semantics in Python |

## Encoding

- **Worlds and □:** a finite set `W`; accessibility is universal (S5), so □ = "in every world". Constant domain `D`.
- **Properties:** intensional, `phi \in [W -> SUBSET D]`. `\A phi \in Props` ranges over *all* such functions (full second-order semantics on a finite domain).
- **P (positiveness):** the only variable, rigid across worlds — under S5, Ax.2 + Ax.4 force rigidity, so nothing is lost; Ax.4 becomes `TRUE`.
- **Models as states:** `Init == P \in SUBSET Props`, `Next == UNCHANGED P`. Each initial state is one candidate model; invariants have the form `Axioms => claim`.
- **Consistency checks:** invariant `NoModel == ~Axioms`. A violation means a model exists; "no error" means no model exists at that size.
- **Gödel's original:** `EssGoedel` drops the `φ(x)` conjunct of Df.2; `NoModelOrig` checks its consistency.

## Running

```
java -cp tla2tools.jar tlc2.TLC -config models/sat_d2w1.cfg Ontological.tla
python3 check.py
```

## TLC results

| Config | Model | TLC result | Meaning |
|---|---|---|---|
| `sat_d2w1` | \|D\|=2, \|W\|=1 | `NoModel` violated | Scott's axioms are satisfiable |
| `sat_d2w2` | \|D\|=2, \|W\|=2 | no error (65,536 states) | no model with two worlds — modal collapse |
| `orig_d3w1` | \|D\|=3, \|W\|=1 | no error (256 states) | Gödel's original Df.2 has no model |
| `th_d3w1` | \|D\|=3, \|W\|=1 | no error (256 states) | Th.1–Th.4 hold in every model |
| `th_d2w2` | \|D\|=2, \|W\|=2 | no error (65,536 states) | vacuous: there are no models at this size |

Model found by TLC (`sat_d2w1`):

```
P = { {d1}, {d1, d2} }      i.e. P(φ) ⇔ φ(d1)
G = {d1}
```

P is the principal ultrafilter at d1: the positive properties are exactly the
properties of the one God-individual. This is the shape of every model.

## Python cross-check (`check.py`)

| \|D\| | \|W\| | Scott: models | Theorems hold | Unique God | Gödel original: models |
|---|---|---|---|---|---|
| 1 | 1 | 1 | 1 | 1 | 0 |
| 2 | 1 | 2 | 2 | 2 | 0 |
| 3 | 1 | 3 | 3 | 3 | 0 |
| 1 | 2 | 0 | – | – | 0 |
| 2 | 2 | 0 | – | – | 0 |
| 1 | 3 | 0 | – | – | 0 |

With one world there is exactly one model per choice of God (|D| models).

## Interpretation

- **Gödel's original is inconsistent.** Without `φ(x)` in Df.2 the empty
  property is an essence of every individual, so E(x) would require the empty
  property to be necessarily instantiated. E is therefore empty, Ax.5 makes an
  empty property positive, contradicting Th.1.
- **Scott's version is consistent but forces modal collapse** (Sobel):
  every true proposition is necessary. With full semantics `λx.Q` is a
  property; God's essence entails all of God's properties, so any true Q is
  necessary. Hence no model can contain two distinguishable worlds.
- Both agree with Benzmüller & Woltzenlogel Paleo's automated analyses.

## Limits

- TLC checks finite instances only. That establishes consistency and finds
  counterexamples, but is not a general proof of Th.4; that would need TLAPS.
- The state space is 2^(2^(|D|·|W|)): beyond about 2×2 TLC is impractical.
