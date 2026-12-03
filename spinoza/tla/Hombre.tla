------------------------------ MODULE Hombre ------------------------------
(***************************************************************************)
(* A finite mode (a person) sees only Part(natura). Hiding the rest with   *)
(* \EE makes the visible part look nondeterministic: "men think themselves *)
(* free because they are conscious of their actions and ignorant of the    *)
(* causes by which they are determined" (IIP35, paraphrased).              *)
(***************************************************************************)

CONSTANTS State, F(_), Extension(_), Thought(_), Origin,
          Part(_)         \* what a finite mode can perceive of the whole

VARIABLE me

Inner(n) == INSTANCE Deus WITH natura <- n

\* The person's behaviour: determined, but by causes it cannot see.
Human == \EE n : Inner(n)!Spec /\ [](me = Part(n))

\* What the person's own experience licenses: some successor among the
\* possible ones. This looks like choice; Human refines it.
Possible(p) == {Part(F(s)) : s \in {t \in State : Part(t) = p}}

FeltFreedom == /\ me = Part(Origin)
               /\ [][me' \in Possible(me)]_me

THEOREM Human => FeltFreedom
===========================================================================
