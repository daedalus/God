# God

Formal models of two philosophical arguments about God, each written in
Lean 4 (proofs) and TLA+ (specifications and model checking).

```
God/
├── godel/                     Gödel's ontological argument (Scott's variant)
│   ├── lean/
│   │   └── Godel.lean         Shallow modal embedding; proves Th.1–Th.4, modal collapse, consistency
│   └── tla/
│       ├── README.md          Encoding, TLC results, interpretation
│       ├── Ontological.tla    Finite Kripke-model spec
│       ├── check.py           Brute-force Python cross-check
│       └── models/            TLC configs (*.cfg)
└── spinoza/                   Spinoza, Ethics Part I: Deus sive Natura
    ├── lean/
    │   └── Spinoza.lean       Proves P14, P15, P18 and monism from the axioms, plus a model
    └── tla/
        ├── Deus.tla           One substance, deterministic Next, parallel attributes (IIP7)
        └── Hombre.tla         Felt freedom as hidden state (IIP35); INSTANCEs Deus
```

## Checking

Lean (core only, no Mathlib):

```
lean godel/lean/Godel.lean
lean spinoza/lean/Spinoza.lean
```

TLA+, Gödel (run from `godel/tla/`):

```
java -cp tla2tools.jar tlc2.TLC -config models/sat_d2w1.cfg Ontological.tla
python3 check.py
```

TLA+, Spinoza: `Deus.tla` and `Hombre.tla` state their results as `THEOREM`s.
They are meant for TLAPS, not TLC, because their constants (`State`, `F`, …)
are uninterpreted. `Hombre.tla` must stay in the same folder as `Deus.tla`.
