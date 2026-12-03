/-
  NoCreator.lean
  A Buddhist ontology in which no creator god can exist.

  Axioms:
  * Everything except nirvana is conditioned (dependent origination).
  * Nirvana (asaṅkhata) is the unique unconditioned element.
  * Nirvana conditions nothing.

  Theorem: if anything other than nirvana exists, there is no creator,
  i.e. no unconditioned element that conditions everything else.
-/

structure BuddhistOntology (D : Type) where
  cond : D → D → Prop                 -- cond a b : a is a condition for b
  nirvana : D
  unconditioned_iff : ∀ x, (¬ ∃ y, cond y x) ↔ x = nirvana   -- asaṅkhata is unique
  nirvana_inert : ∀ x, ¬ cond nirvana x                       -- it conditions nothing

def IsCreator {D : Type} (O : BuddhistOntology D) (g : D) : Prop :=
  (¬ ∃ y, O.cond y g) ∧ ∀ x, x ≠ g → O.cond g x

theorem no_creator {D : Type} (O : BuddhistOntology D) (h : ∃ x, x ≠ O.nirvana) :
    ∀ g, ¬ IsCreator O g := by
  intro g hc
  have ⟨hu, hall⟩ := hc
  have hg : g = O.nirvana := (O.unconditioned_iff g).mp hu
  have ⟨x, hx⟩ := h
  subst hg
  exact O.nirvana_inert x (hall x hx)
