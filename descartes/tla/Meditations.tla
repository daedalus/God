------------------------------ MODULE Meditations ------------------------------
(***************************************************************************)
(* The order of reasons as a process, and the Cartesian Circle.            *)
(*                                                                         *)
(* The meditator starts in total doubt under the evil demon and acquires   *)
(* knowledge one item at a time.  Mode selects how "natural light" truths  *)
(* (the causal principle, the steps of the proof) are justified:           *)
(*                                                                         *)
(*  "Arnauld"       every clear & distinct perception needs the general    *)
(*                  rule CDRule ("whatever I perceive clearly and          *)
(*                  distinctly is true"), but CDRule is validated only by  *)
(*                  a non-deceiving God.  That is the Circle.              *)
(*  "FourthReplies" Descartes' answer: what I attend to *right now* needs  *)
(*                  no guarantee; God is needed only to trust remembered   *)
(*                  conclusions and the external world.                    *)
(***************************************************************************)
CONSTANT Mode
ASSUME Mode \in {"Arnauld", "FourthReplies"}

VARIABLES known, demon
vars == <<known, demon>>

Facts == {"Cogito", "IdeaOfGod", "CausalPrinciple", "GodExists",
          "NotDeceiver", "CDRule", "ExternalWorld"}

NaturalLight == IF Mode = "Arnauld" THEN "CDRule" \in known ELSE TRUE

Learn(f) == /\ f \notin known
            /\ known' = known \cup {f}

Cogito   == Learn("Cogito") /\ UNCHANGED demon        \* even the demon can't touch it
Reflect  == "Cogito" \in known /\ Learn("IdeaOfGod") /\ UNCHANGED demon
Axiom    == /\ "Cogito" \in known /\ NaturalLight
            /\ Learn("CausalPrinciple") /\ UNCHANGED demon
ProveGod == /\ {"Cogito", "IdeaOfGod", "CausalPrinciple"} \subseteq known
            /\ NaturalLight
            /\ Learn("GodExists") /\ UNCHANGED demon     \* Med. III
Veracity == /\ "GodExists" \in known                    \* a perfect being does not deceive
            /\ Learn("NotDeceiver")
            /\ demon' = FALSE                           \* the demon hypothesis falls
Validate == "NotDeceiver" \in known /\ Learn("CDRule") /\ UNCHANGED demon  \* Med. IV
World    == /\ "CDRule" \in known /\ ~demon
            /\ Learn("ExternalWorld") /\ UNCHANGED demon \* Med. VI

Init == known = {} /\ demon = TRUE
Next == Cogito \/ Reflect \/ Axiom \/ ProveGod \/ Veracity \/ Validate \/ World
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)

TypeOK         == known \subseteq Facts /\ demon \in BOOLEAN
GodGroundsRule == "CDRule" \in known => "GodExists" \in known
WorldNeedsGod  == "ExternalWorld" \in known => (~demon /\ "GodExists" \in known)
CogitoFirst    == known # {} => "Cogito" \in known
CircleWitness  == "GodExists" \notin known     \* holds as an invariant only under Arnauld

Completes == <>("ExternalWorld" \in known)
=============================================================================
