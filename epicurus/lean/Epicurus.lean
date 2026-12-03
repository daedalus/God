/-!
# Epicurean theology, parametrised over a world

Instead of global `axiom`s, every primitive and every Epicurean principle is a
field of `EpicureanWorld`. Consistency is then witnessed by building an
instance (`trivialWorld`, `twoBeingWorld` below) — no axioms are added to Lean.

The definition of a god is reduced to what Epicurus takes as primitive
(immortal + blessed); tranquillity, non-disturbance, non-providence and
"not to be feared" are *derived*.
-/

universe u

structure EpicureanWorld where
  Being             : Type u
  Time              : Type u
  ExistsAt          : Being → Time → Prop
  Blessed           : Being → Prop
  Disturbed         : Being → Time → Prop
  CausesDisturbance : Being → Being → Time → Prop
  Intervenes        : Being → Prop
  RationalToFear    : Being → Being → Prop   -- `RationalToFear x g`: x has reason to fear g
  /-- Principal Doctrine I, first half: the blessed and imperishable has no trouble. -/
  pd1_self   : ∀ g, Blessed g → (∀ t, ExistsAt g t) → ∀ t, ¬ Disturbed g t
  /-- Principal Doctrine I, second half: … nor does it cause trouble to another. -/
  pd1_others : ∀ g, Blessed g → (∀ t, ExistsAt g t) → ∀ o t, ¬ CausesDisturbance g o t
  /-- Governing the world is laborious: intervening means being troubled at some time. -/
  intervention_troubles : ∀ g, Intervenes g → ∃ t, Disturbed g t
  /-- Fear is only rational towards something that can trouble you. -/
  fear_needs_harm : ∀ x g, RationalToFear x g → ∃ t, CausesDisturbance g x t

namespace EpicureanWorld

/-- An Epicurean god: only the primitive attributes. -/
structure God (W : EpicureanWorld.{u}) (g : W.Being) : Prop where
  immortal : ∀ t, W.ExistsAt g t
  blessed  : W.Blessed g

variable {W : EpicureanWorld.{u}} {g : W.Being}

theorem God.tranquil (h : W.God g) : ∀ t, ¬ W.Disturbed g t :=
  W.pd1_self g h.blessed h.immortal

theorem God.nonDisturbing (h : W.God g) : ∀ o t, ¬ W.CausesDisturbance g o t :=
  W.pd1_others g h.blessed h.immortal

/-- The gods do not govern the world — derived, not assumed. -/
theorem God.nonProvidential (h : W.God g) : ¬ W.Intervenes g :=
  fun hi => (W.intervention_troubles g hi).elim fun t ht => h.tranquil t ht

/-- First remedy of the tetrapharmakos: god is not to be feared. -/
theorem God.notToBeFeared (h : W.God g) (x : W.Being) : ¬ W.RationalToFear x g :=
  fun hf => (W.fear_needs_harm x g hf).elim fun t ht => h.nonDisturbing x t ht

/-- (Formerly `epicurean_god_exists`.) Existence is a hypothesis, not a conclusion. -/
theorem exists_blessed_of_exists_god (h : ∃ g, W.God g) : ∃ g, W.Blessed g :=
  Exists.imp (fun _ hg => hg.blessed) h

end EpicureanWorld

/-! ## Models: the principles are consistent and not vacuous -/

open EpicureanWorld

/-- One being, one instant, a god and nothing else happening. -/
def trivialWorld : EpicureanWorld.{0} where
  Being := Unit
  Time := Unit
  ExistsAt _ _ := True
  Blessed _ := True
  Disturbed _ _ := False
  CausesDisturbance _ _ _ := False
  Intervenes _ := False
  RationalToFear _ _ := False
  pd1_self _ _ _ _ h := h
  pd1_others _ _ _ _ _ h := h
  intervention_troubles _ h := False.elim h
  fear_needs_harm _ _ h := False.elim h

theorem trivialWorld_has_god : ∃ g, trivialWorld.God g :=
  ⟨(), ⟨fun _ => trivial, trivial⟩⟩

/-- `true` is a god; `false` is a troubled mortal who meddles, causes trouble
    and is (rationally) feared. Shows that `Intervenes`, `Disturbed`, etc. are
    not forced to be empty by the axioms. -/
def twoBeingWorld : EpicureanWorld.{0} where
  Being := Bool
  Time := Unit
  ExistsAt g _ := g = true
  Blessed g := g = true
  Disturbed g _ := g = false
  CausesDisturbance g _ _ := g = false
  Intervenes g := g = false
  RationalToFear _ g := g = false
  pd1_self _ hb _ _ hd := by simp_all
  pd1_others _ hb _ _ _ hc := by simp_all
  intervention_troubles _ h := ⟨(), h⟩
  fear_needs_harm _ _ h := ⟨(), h⟩

example : twoBeingWorld.God true := ⟨fun _ => rfl, rfl⟩
example : twoBeingWorld.Intervenes false := rfl
example : twoBeingWorld.RationalToFear true false := rfl
