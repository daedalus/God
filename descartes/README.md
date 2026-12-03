# Descartes' God, formalized

| File | What it covers |
|---|---|
| `lean/Descartes.lean` | Proofs of the **ontological argument** (Med. V), uniqueness, and the **trademark argument** (Med. III). Each comes with a consistency model and countermodels for the objections of Leibniz, Kant, Gaunilo/Caterus and Gassendi/Hobbes. Core Lean 4 only. |
| `tla/Ontological.tla` | Med. V, model-checked over **every** interpretation of existence and the perfections on a finite domain |
| `tla/Trademark.tla` | Med. III, model-checked over every assignment of degrees of reality and every possible cause |
| `tla/Meditations.tla` | The order of reasons as a state machine: cogito → idea of God → causal principle → God → non-deceiver → clear & distinct rule → external world. It reproduces the **Cartesian Circle**. |

## Running

```sh
lean lean/Descartes.lean                          # no output = everything checks

cd tla
java -cp tla2tools.jar tlc2.TLC -config <cfg> <Spec>.tla
```

| Config | Expected TLC result |
|---|---|
| `Ontological.cfg` | no error: argument valid; God unique whenever the perfections separate beings (`Separating`) |
| `Ontological_Leibniz.cfg` | **invariant violated**: drop "God is possible" and it fails |
| `Ontological_Kant.cfg` | **invariant violated**: drop "existence is a perfection" and it fails |
| `Trademark.cfg` | no error |
| `Trademark_NoAdequacy.cfg` | **invariant violated**: without causal adequacy, I can author the idea |
| `Meditations_FourthReplies.cfg` | no error: the meditator reaches the external world |
| `Meditations_Arnauld.cfg` | `CircleWitness` holds (God is never proven) and **`Completes` is violated**: the Circle |
