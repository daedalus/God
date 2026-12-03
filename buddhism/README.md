# Buddhism: no creator, and dependent origination

| File | What it covers |
|---|---|
| `lean/NoCreator.lean` | A Buddhist ontology as a structure `BuddhistOntology`: everything except nirvana is conditioned, nirvana is the unique unconditioned element, and nirvana conditions nothing. Theorem `no_creator`: if anything other than nirvana exists, nothing is a creator (an unconditioned element that conditions everything else). Core Lean 4 only. |
| `tla/Paticcasamuppada.tla` | Dependent origination as a 12-link cycle with no god variable. `Samsara` may cycle forever; `Liberation` adds weak fairness on the cessation of ignorance, and `THEOREM Liberation => Nibbana`. |
| `tla/Liberation.cfg`, `tla/Samsara.cfg` | TLC configs checking `Nibbana` (ignorance eventually ceases) under each spec. |

## Running

```sh
lean lean/NoCreator.lean                  # no output = everything checks

cd tla
java -cp tla2tools.jar tlc2.TLC -config Liberation.cfg Paticcasamuppada.tla
java -cp tla2tools.jar tlc2.TLC -config Samsara.cfg Paticcasamuppada.tla
```

| Config | Expected TLC result |
|---|---|
| `Liberation.cfg` | no error: ignorance eventually ceases |
| `Samsara.cfg` | **temporal property violated**: the counterexample cycles through the 12 links forever |

Both configs set `CHECK_DEADLOCK FALSE`, because once ignorance ceases no
action is enabled; that halt is the intended end state.
