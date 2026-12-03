/-
  Gödel's ontological argument (Scott's variant: Df. 2 has the φ(x) conjunct)
  formalized in Lean 4 core (no Mathlib).

  Method: shallow embedding of higher-order modal logic as Kripke semantics
  (Benzmüller & Woltzenlogel Paleo). A proposition is a set of worlds
  `W → Prop`; a property is `e → W → Prop`; individuals live in a constant
  domain `e`. The accessibility relation `R` is left abstract: we add frame
  conditions only where a proof needs them.

  Check with:  lean Godel.lean
-/
namespace Godel

section Defs
variable {W e : Type} (R : W → W → Prop)

/-- □p -/
abbrev box (p : W → Prop) : W → Prop := fun w => ∀ v, R w v → p v
/-- ◇p -/
abbrev dia (p : W → Prop) : W → Prop := fun w => ∃ v, R w v ∧ p v

/-- Df. 1: G(x) ⟺ ∀φ [P(φ) → φ(x)] -/
abbrev God (P : (e → W → Prop) → W → Prop) (x : e) : W → Prop :=
  fun w => ∀ φ, P φ w → φ x w

/-- Df. 2: φ ess x ⟺ φ(x) ∧ ∀ψ (ψ(x) → □∀y (φ(y) → ψ(y))) -/
abbrev Ess (φ : e → W → Prop) (x : e) : W → Prop :=
  fun w => φ x w ∧ ∀ ψ : e → W → Prop, ψ x w → box R (fun u => ∀ y, φ y u → ψ y u) w

/-- Df. 3: E(x) ⟺ ∀φ (φ ess x → □∃y φ(y))   (necessary existence) -/
abbrev NE (x : e) : W → Prop :=
  fun w => ∀ φ, Ess R φ x w → box R (fun u => ∃ y, φ y u) w
end Defs

/-- A model of the five axioms: a positivity predicate `P` over a frame. -/
structure Ontology (W e : Type) (R : W → W → Prop) where
  P   : (e → W → Prop) → W → Prop
  /-- Ax. 1: P(φ) ∧ □∀x (φ(x) → ψ(x)) → P(ψ) -/
  ax1 : ∀ (φ ψ : e → W → Prop) (w : W),
          P φ w → box R (fun u => ∀ x, φ x u → ψ x u) w → P ψ w
  /-- Ax. 2: P(¬φ) ↔ ¬P(φ) -/
  ax2 : ∀ (φ : e → W → Prop) (w : W), P (fun x u => ¬ φ x u) w ↔ ¬ P φ w
  /-- Ax. 3: P(G) -/
  ax3 : ∀ w, P (God P) w
  /-- Ax. 4: P(φ) → □P(φ) -/
  ax4 : ∀ (φ : e → W → Prop) (w : W), P φ w → box R (P φ) w
  /-- Ax. 5: P(E) -/
  ax5 : ∀ w, P (NE R) w

namespace Ontology
variable {W e : Type} {R : W → W → Prop} (T : Ontology W e R)

/-- Th. 1: P(φ) → ◇∃x φ(x).  No frame condition needed. -/
theorem th1 (φ : e → W → Prop) (w : W) (h : T.P φ w) :
    dia R (fun u => ∃ x, φ x u) w := by
  apply Classical.byContradiction
  intro hn
  have hbox : box R (fun u => ∀ x, φ x u → ¬ φ x u) w := by
    intro v hv x hx _
    exact hn ⟨v, hv, x, hx⟩
  exact (T.ax2 φ w).mp (T.ax1 φ (fun x u => ¬ φ x u) w h hbox) h

/-- Th. 2: ◇∃x G(x). -/
theorem th2 (w : W) : dia R (fun u => ∃ x, God T.P x u) w :=
  T.th1 (God T.P) w (T.ax3 w)

/-- A God-like being has only positive properties (uses Ax. 2 classically). -/
theorem god_props_positive (ψ : e → W → Prop) (x : e) (w : W)
    (hG : God T.P x w) (hψ : ψ x w) : T.P ψ w := by
  apply Classical.byContradiction
  intro hn
  exact hG _ ((T.ax2 ψ w).mpr hn) hψ

/-- Th. 3: G(x) → G ess x.  No frame condition needed. -/
theorem th3 (x : e) (w : W) (hG : God T.P x w) : Ess R (God T.P) x w := by
  refine ⟨hG, ?_⟩
  intro ψ hψ v hv y hy
  exact hy ψ (T.ax4 ψ w (T.god_props_positive ψ x w hG hψ) v hv)

/-- With a symmetric accessibility relation, a God-like being exists in every world. -/
theorem god_exists (hsym : ∀ u v, R u v → R v u) (w : W) : ∃ x, God T.P x w := by
  obtain ⟨u, hwu, x, hx⟩ := T.th2 w
  have hE : NE R x u := hx (NE R) (T.ax5 u)
  exact hE (God T.P) (T.th3 x u hx) w (hsym w u hwu)

/-- Th. 4: □∃x G(x).  Needs only symmetry (logic KB), not full S5. -/
theorem th4 (hsym : ∀ u v, R u v → R v u) (w : W) :
    box R (fun u => ∃ x, God T.P x u) w :=
  fun v _ => T.god_exists hsym v

include T in
/-- Sobel's objection: the same axioms give modal collapse, p → □p for
    every proposition p, so nothing is contingent. -/
theorem modal_collapse (hsym : ∀ u v, R u v → R v u)
    (p : W → Prop) (w : W) (hp : p w) : box R p w := by
  intro v hv
  obtain ⟨x, hx⟩ := T.god_exists hsym w
  have h := (T.th3 x w hx).2 (fun _ u => p u) hp v hv
  obtain ⟨y, hy⟩ := T.god_exists hsym v
  exact h y hy

end Ontology

/-- The axioms are consistent: a one-world, one-individual model where
    "positive" means "holds of everything". -/
def trivialModel : Ontology Unit Unit (fun _ _ => True) where
  P φ w := ∀ x, φ x w
  ax1 := by
    intro φ ψ w h hb x
    exact hb w trivial x (h x)
  ax2 := by
    intro φ w
    constructor
    · intro h h'
      exact h () (h' ())
    · intro h x hx
      apply h
      intro y
      cases x; cases y
      exact hx
  ax3 := by
    intro w x φ h
    exact h x
  ax4 := by
    intro φ w h v _
    cases v; cases w
    exact h
  ax5 := by
    intro w x φ hess v _
    cases v; cases w
    exact ⟨x, hess.1⟩

end Godel

-- Show which axioms each main result depends on.
#print axioms Godel.Ontology.th4
#print axioms Godel.Ontology.modal_collapse
#print axioms Godel.trivialModel
