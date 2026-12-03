-------------------------------- MODULE MC ---------------------------------
(***************************************************************************)
(* Exhaustive check: Init picks EVERY interpretation of the six relations *)
(* over a small universe; the invariants are then evaluated on each one.  *)
(* There are no real transitions; the variables only enumerate models.    *)
(***************************************************************************)

CONSTANTS b1, b2, t1          \* model values, see MC.cfg

MCBeings == {b1, b2}
MCTimes  == {t1}

VARIABLES existsAt, blessed, disturbed, causes, intervenes, fears
vars == <<existsAt, blessed, disturbed, causes, intervenes, fears>>

E == INSTANCE Epicurus WITH
        Beings            <- MCBeings,
        Times             <- MCTimes,
        ExistsAt          <- existsAt,
        Blessed           <- blessed,
        Disturbed         <- disturbed,
        CausesDisturbance <- causes,
        Intervenes        <- intervenes,
        RationalToFear    <- fears

Init ==
    /\ existsAt   \in SUBSET (MCBeings \X MCTimes)
    /\ blessed    \in SUBSET MCBeings
    /\ disturbed  \in SUBSET (MCBeings \X MCTimes)
    /\ causes     \in SUBSET (MCBeings \X MCBeings \X MCTimes)
    /\ intervenes \in SUBSET MCBeings
    /\ fears      \in SUBSET (MCBeings \X MCBeings)

Next == UNCHANGED vars
Spec == Init /\ [][Next]_vars

\* Must HOLD: the Epicurean conclusions follow in every model of the axioms.
Sound == E!Axioms => E!Conclusions

\* Must FAIL (sanity checks): the counterexample TLC prints is a witness.
AxiomsInconsistent == ~E!Axioms                                  \* a model exists
NoGodInAnyModel    == E!Axioms => E!Gods = {}                    \* a god can exist
NobodyIntervenes   == E!Axioms => intervenes = {}                \* mortals may meddle

=============================================================================
