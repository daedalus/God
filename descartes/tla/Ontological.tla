----------------------------- MODULE Ontological -----------------------------
(***************************************************************************)
(* Descartes, Meditation V: the ontological argument.                      *)
(*                                                                         *)
(* A "property" is its extension over a finite domain of objects of        *)
(* thought (possibilia).  Init enumerates EVERY assignment of              *)
(*   Actual -- which objects actually exist, and                           *)
(*   Perf   -- which properties count as perfections,                      *)
(* so a passing invariant checks the argument's form over the whole        *)
(* (finite) space of interpretations.                                      *)
(***************************************************************************)
CONSTANT Beings
VARIABLES Actual, Perf
vars == <<Actual, Perf>>

Props      == SUBSET Beings
Godlike(x) == \A phi \in Perf : x \in phi          \* "has every perfection"

\* --- Descartes' premises -------------------------------------------------
ExistenceIsPerfection == Actual \in Perf            \* existence is a perfection
GodIsPossible         == \E x \in Beings : Godlike(x)
                         \* the clear & distinct idea of God has an object
                         \* (Leibniz: Descartes owes us this premise)
Separating == \A x, y \in Beings :
                 x # y => \E phi \in Perf : (x \in phi) # (y \in phi)

Init == /\ Actual \in SUBSET Beings
        /\ Perf   \in SUBSET Props
Next == UNCHANGED vars
Spec == Init /\ [][Next]_vars

\* --- The argument (valid) -----------------------------------------------
Ontological == (ExistenceIsPerfection /\ GodIsPossible)
                 => \E g \in Beings : Godlike(g) /\ g \in Actual
Unique == Separating =>
            \A x, y \in Beings : (Godlike(x) /\ Godlike(y)) => x = y

\* --- Each premise is load-bearing: TLC should find counterexamples -------
WithoutPossibility   == ExistenceIsPerfection        \* Leibniz's gap
                          => \E g \in Beings : Godlike(g) /\ g \in Actual
WithoutExistencePred == GodIsPossible                \* Kant: existence is
                          => \E g \in Beings : Godlike(g) /\ g \in Actual
                                                     \* not a real predicate

THEOREM Spec => []Ontological
=============================================================================
