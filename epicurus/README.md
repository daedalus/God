# Epicurus' gods, formalized

Epicurus defines a god by two primitive attributes, **immortal** and **blessed**.
From Principal Doctrine I and two auxiliary principles, the rest follows: a god is
tranquil, troubles no one, does not govern the world, and is not to be feared (the
first remedy of the *tetrapharmakos*). The existence of gods is a hypothesis here,
not a conclusion.

| File | What it covers |
|---|---|
| `lean/Epicurus.lean` | The principles as fields of a structure `EpicureanWorld` (no global axioms). Derives tranquillity, non-disturbance, non-providence and "not to be feared". Two models (`trivialWorld`, `twoBeingWorld`) show the principles are consistent and do not force `Intervenes`, `Disturbed`, etc. to be empty. Core Lean 4 only. |
| `tla/Epicurus.tla` | The same theory as a constant module; `Axioms => Conclusions` stated as a TLAPS `THEOREM`. |
| `tla/MC.tla`, `tla/MC.cfg` | TLC harness: `Init` enumerates every interpretation of the six relations over 2 beings and 1 instant (65,536 states). |

## Running

```sh
lean lean/Epicurus.lean                   # no output = everything checks

cd tla
java -cp tla2tools.jar tlc2.TLC -config MC.cfg MC.tla
```

| Invariant in `MC.cfg` | Expected TLC result |
|---|---|
| `Sound` (default) | no error: the conclusions hold in every model of the axioms |
| `AxiomsInconsistent` | **violated**: the printed state is a model of the axioms |
| `NoGodInAnyModel` | **violated**: a model with a god exists |
| `NobodyIntervenes` | **violated**: mortals may meddle |

Enable the sanity checks one at a time by editing `MC.cfg`.
