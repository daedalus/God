---------------------------- MODULE Paticcasamuppada ----------------------------
(***************************************************************************)
(* Dependent origination (paticcasamuppada) as a 12-link cycle.            *)
(* There is no god variable: the cycle runs with no outside agent.         *)
(*                                                                         *)
(*  1 avijja      2 sankhara   3 vinnana    4 namarupa                     *)
(*  5 salayatana  6 phassa     7 vedana     8 tanha                        *)
(*  9 upadana    10 bhava     11 jati      12 jaramarana                   *)
(*                                                                         *)
(* Under Samsara alone, behaviours may cycle forever.                      *)
(* Under Liberation, ignorance (avijja) eventually ceases.                 *)
(***************************************************************************)
EXTENDS Naturals

VARIABLES link, avijja            \* link \in 1..12, avijja = ignorance present

vars == <<link, avijja>>

TypeOK == link \in 1..12 /\ avijja \in BOOLEAN

Init  == link = 1 /\ avijja = TRUE
Arise == avijja /\ link' = (link % 12) + 1 /\ UNCHANGED avijja
Cease == avijja /\ avijja' = FALSE /\ UNCHANGED link     \* insight cuts the root
Next  == Arise \/ Cease

Samsara    == Init /\ [][Next]_vars /\ WF_vars(Arise)
Liberation == Samsara /\ WF_vars(Cease)

Nibbana == <>(~avijja)

THEOREM Liberation => Nibbana
=============================================================================
