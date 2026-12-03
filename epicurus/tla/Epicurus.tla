------------------------------ MODULE Epicurus ------------------------------
(***************************************************************************)
(* Epicurean theology as a constant module.  The principles are packaged  *)
(* as the operator Axioms (not ASSUMEd), so MC.tla can instantiate the    *)
(* relations with variables and let TLC range over every interpretation.  *)
(***************************************************************************)

CONSTANTS
    Beings,
    Times,
    ExistsAt,           \* subset of Beings \X Times
    Blessed,            \* subset of Beings
    Disturbed,          \* subset of Beings \X Times
    CausesDisturbance,  \* subset of Beings \X Beings \X Times  (triples <<g, o, t>>)
    Intervenes,         \* subset of Beings
    RationalToFear      \* subset of Beings \X Beings: <<x, g>> = x has reason to fear g

TypeOK ==
    /\ ExistsAt          \subseteq Beings \X Times
    /\ Blessed           \subseteq Beings
    /\ Disturbed         \subseteq Beings \X Times
    /\ CausesDisturbance \subseteq Beings \X Beings \X Times
    /\ Intervenes        \subseteq Beings
    /\ RationalToFear    \subseteq Beings \X Beings

\* ---- Attributes ---------------------------------------------------------

Immortal(g)        == \A t \in Times : <<g, t>> \in ExistsAt
Tranquil(g)        == \A t \in Times : <<g, t>> \notin Disturbed
NonDisturbing(g)   == \A o \in Beings, t \in Times :
                          <<g, o, t>> \notin CausesDisturbance
NonProvidential(g) == g \notin Intervenes
NotFeared(g)       == \A x \in Beings : <<x, g>> \notin RationalToFear

\* A god is defined only by the primitive attributes.
God(g) == Immortal(g) /\ g \in Blessed
Gods   == {g \in Beings : God(g)}

\* ---- Epicurean principles -----------------------------------------------

\* Principal Doctrine I: the blessed and imperishable has no trouble ...
PD1Self   == \A g \in Beings : God(g) => Tranquil(g)
\* ... and causes none to another.
PD1Others == \A g \in Beings : God(g) => NonDisturbing(g)
\* Governing the world is laborious.
InterventionTroubles ==
    \A g \in Intervenes : \E t \in Times : <<g, t>> \in Disturbed
\* Fear is only rational towards what can trouble you.
FearNeedsHarm ==
    \A x, g \in Beings :
        <<x, g>> \in RationalToFear =>
            \E t \in Times : <<g, x, t>> \in CausesDisturbance

Axioms ==
    /\ TypeOK
    /\ PD1Self
    /\ PD1Others
    /\ InterventionTroubles
    /\ FearNeedsHarm

\* ---- Consequences -------------------------------------------------------

Conclusions ==
    \A g \in Gods :
        /\ Tranquil(g)
        /\ NonDisturbing(g)
        /\ NonProvidential(g)   \* derived, not part of the definition
        /\ NotFeared(g)         \* derived, not part of the definition

THEOREM Soundness == Axioms => Conclusions
  BY DEF Axioms, Conclusions, Gods, God, Immortal, TypeOK,
         PD1Self, PD1Others, InterventionTroubles, FearNeedsHarm,
         Tranquil, NonDisturbing, NonProvidential, NotFeared

=============================================================================
