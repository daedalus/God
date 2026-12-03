------------------------------- MODULE Deus -------------------------------
(***************************************************************************)
(* Spinoza's God (Deus sive Natura) as a TLA+ specification.              *)
(*                                                                         *)
(*   One substance        -> one state variable, one behaviour             *)
(*   Nothing contingent   -> Next is a function: natura' = F(natura)       *)
(*   Attributes           -> projections of the same state, not variables  *)
(*   Parallelism (IIP7)   -> a theorem, not a mechanism                    *)
(*                                                                         *)
(* See Hombre.tla for free will as hidden state (IIP35).                   *)
(***************************************************************************)

CONSTANTS State,          \* the modes of the one substance
          F(_),           \* the necessity of the divine nature (IP16)
          Extension(_),   \* a state expressed as body
          Thought(_),     \* the same state expressed as idea
          Origin          \* where *we* start watching: duration, not eternity
                          \* (IP28 wants no first finite cause; TLA+
                          \*  behaviours have one, so this is an artefact)

ASSUME Closed == \A s \in State : F(s) \in State
ASSUME OriginOK == Origin \in State

\* Each attribute expresses the whole essence (ID6): no information is lost.
ASSUME Faithful ==
  \A s, t \in State :
     /\ (Extension(s) = Extension(t)) => s = t
     /\ (Thought(s)   = Thought(t))   => s = t

VARIABLE natura

TypeOK == natura \in State

Init == natura = Origin
Next == natura' = F(natura)          \* IP29: no disjunction, no contingency
Spec == Init /\ [][Next]_natura

---------------------------------------------------------------------------
(* IIIP2: neither attribute acts on the other; each is causally closed.  *)
(* IIP7:  the order of ideas is the order of things, because both are    *)
(*        views of one state. Needs only Faithful and F being a function. *)

ExtLaw == [e \in {Extension(s) : s \in State} |->
             Extension(F(CHOOSE s \in State : Extension(s) = e))]

ThoLaw == [i \in {Thought(s) : s \in State} |->
             Thought(F(CHOOSE s \in State : Thought(s) = i))]

Parallelism ==
  [][ /\ Extension(natura') = ExtLaw[Extension(natura)]
      /\ Thought(natura')   = ThoLaw[Thought(natura)] ]_natura

THEOREM Spec => []TypeOK
THEOREM Spec => Parallelism
===========================================================================
