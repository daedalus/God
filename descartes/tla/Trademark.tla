------------------------------ MODULE Trademark ------------------------------
(***************************************************************************)
(* Descartes, Meditation III: the causal ("trademark") argument.           *)
(*                                                                         *)
(* Degrees of reality are 0..Inf; Inf stands for infinite reality.         *)
(*   formal[t] : formal (actual) reality of thing t                        *)
(*   objective : objective (representational) reality of my idea of God   *)
(*   cause     : whatever thing caused that idea in me                     *)
(* Init enumerates all interpretations.                                    *)
(***************************************************************************)
EXTENDS Naturals
CONSTANTS Things, Me, Inf
ASSUME Me \in Things /\ Inf \in Nat \ {0}

Levels == 0..Inf
VARIABLES formal, objective, cause
vars == <<formal, objective, cause>>

Init == /\ formal    \in [Things -> Levels]
        /\ objective \in Levels
        /\ cause     \in Things
Next == UNCHANGED vars
Spec == Init /\ [][Next]_vars

IsGod(t) == formal[t] = Inf

IAmFinite        == formal[Me] < Inf               \* I doubt, so I am imperfect
IdeaIsOfInfinite == objective = Inf                \* the idea of God
CausalAdequacy   == objective <= formal[cause]     \* at least as much reality in
                                                   \* the cause as in the effect
Conclusion == IsGod(cause) /\ cause # Me

Trademark  == (IAmFinite /\ IdeaIsOfInfinite /\ CausalAdequacy) => Conclusion
\* Gassendi / Hobbes: without the causal principle I could have made the idea myself.
NoAdequacy == (IAmFinite /\ IdeaIsOfInfinite) => Conclusion

THEOREM Spec => []Trademark
=============================================================================
