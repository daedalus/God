---------------------------- MODULE Ontological ----------------------------
(***************************************************************************)
(* Goedel's ontological argument (Scott's variant) as a                    *)
(* finite Kripke model in TLA+.                                            *)
(*                                                                         *)
(*  - W : possible worlds, accessibility universal (S5), constant domain D *)
(*  - A property is intensional: a function world -> extension.            *)
(*    Props is ALL of them, so "forall phi" has full second-order range.   *)
(*  - P (positiveness) is the only variable.  It is taken rigid (same in   *)
(*    every world): under S5, Ax.2 + Ax.4 force that, so no loss.          *)
(*  - TLC enumerates every candidate P as an initial state; each initial   *)
(*    state is one model.  Invariants are "Axioms => claim".               *)
(***************************************************************************)
EXTENDS FiniteSets

CONSTANTS D, W

VARIABLE P

Props == [W -> SUBSET D]

Neg(phi)        == [w \in W |-> D \ phi[w]]
\* Box forall x (phi(x) -> psi(x))   (S5: Box = all worlds)
NecImplies(phi, psi) == \A v \in W : phi[v] \subseteq psi[v]
\* Diamond / Box exists x phi(x)
PossEx(phi) == \E v \in W : phi[v] # {}
NecEx(phi)  == \A v \in W : phi[v] # {}

\* Df.1  G(x) <=> forall phi [P(phi) -> phi(x)]
G == [w \in W |-> {x \in D : \A phi \in P : x \in phi[w]}]

\* Df.2  phi ess x  (Scott: includes phi(x))
Ess(phi, x, w) ==
    /\ x \in phi[w]
    /\ \A psi \in Props : x \in psi[w] => NecImplies(phi, psi)

\* Goedel's original Df.2 (no phi(x) conjunct)
EssGoedel(phi, x, w) ==
    \A psi \in Props : x \in psi[w] => NecImplies(phi, psi)

\* Df.3  E(x) <=> forall phi [phi ess x -> Box exists x phi(x)]
E     == [w \in W |-> {x \in D : \A phi \in Props : Ess(phi, x, w) => NecEx(phi)}]
EOrig == [w \in W |-> {x \in D : \A phi \in Props : EssGoedel(phi, x, w) => NecEx(phi)}]

Ax1 == \A phi, psi \in Props : (phi \in P /\ NecImplies(phi, psi)) => psi \in P
Ax2 == \A phi \in Props : (Neg(phi) \in P) <=> (phi \notin P)
Ax3 == G \in P
Ax4 == TRUE                     \* P rigid => P(phi) -> Box P(phi) trivially
Ax5 == E \in P
Ax5Orig == EOrig \in P

Axioms     == Ax1 /\ Ax2 /\ Ax3 /\ Ax4 /\ Ax5
AxiomsOrig == Ax1 /\ Ax2 /\ Ax3 /\ Ax4 /\ Ax5Orig

\* Theorems
Th1 == \A phi \in P : PossEx(phi)
Th2 == PossEx(G)
Th3 == \A w \in W : \A x \in G[w] : Ess(G, x, w)
Th4 == NecEx(G)

\* Modal collapse (Sobel): every true proposition is necessary
Collapse == \A p \in SUBSET W : \A w \in W : w \in p => p = W

\* Monotheism: in every world exactly one God
Unique == \A w \in W : Cardinality(G[w]) = 1

Init == P \in SUBSET Props
Next == UNCHANGED P

\* ---- invariants checked by TLC ----
InvTheorems == Axioms => (Th1 /\ Th2 /\ Th3 /\ Th4)
InvCollapse == Axioms => Collapse
InvUnique   == Axioms => Unique
NoModel     == ~Axioms          \* a violation = a model exists (consistency)
NoModelOrig == ~AxiomsOrig      \* a violation = Goedel's original is satisfiable
=============================================================================
