/-!
# Deus sive Natura: Spinoza's *Ethics*, Part I, in Lean 4

This file needs only Lean core (no Mathlib).

## What it models
* **I D3, substance:** what is *in itself* and *conceived through itself*.
* **I D4, attribute:** what the intellect perceives as the essence of a substance.
* **I D5, mode:** what is *in another*.
* **I D6, God:** a substance with infinitely many attributes. Here that means *every* attribute.

## How it is built
The primitive relations and Spinoza's axioms go into one class, `Spinozist`.
Three of his propositions are stated as axioms (fields) rather than derived:
* **P5** (two substances cannot share an attribute),
* **P11** (God exists). This is Spinoza's ontological argument, taken here as a premise,
* **P18's premise** (inherence is immanent causation).

From those premises the main monist results are **proved**:
* **P14:** God is the only substance,
* **P14 Cor. 1:** God is unique,
* **P15:** whatever is, is in God,
* **P18:** God is the immanent cause of all things,
* *Deus sive Natura:* every thing is either God or a mode of God.

At the end, a concrete model shows that the axioms are consistent and non-trivial:
the model has one substance, one mode and infinitely many attributes.
-/

universe u v

/-- The ontology of *Ethics* I. `Thing` is everything that is; `Attr` the attributes. -/
class Spinozist (Thing : Type u) (Attr : outParam (Type v)) where
  /-- `inn x y` : *x is in y* (inherence). -/
  inn : Thing → Thing → Prop
  /-- `conceivedThrough x y` : *the concept of x is formed through y*. -/
  conceivedThrough : Thing → Thing → Prop
  /-- `hasAttr s a` : *a constitutes the essence of s* (I D4). -/
  hasAttr : Thing → Attr → Prop
  /-- `causes c x` : *c is a cause of x*. -/
  causes : Thing → Thing → Prop
  /-- **I A1.** Whatever is, is either in itself or in another. -/
  ax1 : ∀ x, inn x x ∨ ∃ y, y ≠ x ∧ inn x y
  /-- **I D4 / P9–P10.** Every substance is expressed through at least one attribute. -/
  subst_has_attr : ∀ s, (inn s s ∧ conceivedThrough s s) → ∃ a, hasAttr s a
  /-- **I P5.** In nature there cannot be two substances of the same attribute. -/
  no_shared_attr : ∀ (s t : Thing) (a : Attr),
    (inn s s ∧ conceivedThrough s s) → (inn t t ∧ conceivedThrough t t) →
    hasAttr s a → hasAttr t a → s = t
  /-- **I D6 + P11.** God, a substance having all attributes, necessarily exists. -/
  god_exists : ∃ g, (inn g g ∧ conceivedThrough g g) ∧ ∀ a, hasAttr g a
  /-- **I D5 + A1.** Every thing inheres, in the end, in some substance. -/
  grounded : ∀ x, ∃ s, (inn s s ∧ conceivedThrough s s) ∧ inn x s
  /-- **I P18 (premise).** What is in another is caused by it; the cause stays within it. -/
  inherence_is_causation : ∀ x y, inn x y → causes y x

namespace Spinozist

/-- **I D3.** Substance: in itself and conceived through itself. -/
abbrev Substance {Thing : Type u} {Attr : Type v} [Spinozist Thing Attr]
    (x : Thing) : Prop :=
  inn x x ∧ conceivedThrough x x

/-- **I D5.** Mode: that which is in another. -/
abbrev Mode {Thing : Type u} {Attr : Type v} [Spinozist Thing Attr]
    (x : Thing) : Prop :=
  ∃ y, y ≠ x ∧ inn x y

/-- **I D6.** *Deus*: the substance with all attributes, chosen by P11. -/
noncomputable def God {Thing : Type u} {Attr : Type v} [Spinozist Thing Attr] : Thing :=
  Classical.choose (god_exists (Thing := Thing) (Attr := Attr))

theorem god_spec {Thing : Type u} {Attr : Type v} [Spinozist Thing Attr] :
    Substance (God : Thing) ∧ ∀ a : Attr, hasAttr (God : Thing) a :=
  Classical.choose_spec (god_exists (Thing := Thing) (Attr := Attr))

/-- **I P14.** Except God, no substance can be or be conceived.
Spinoza's proof: any substance has some attribute (D4), God has all attributes (D6),
and two substances cannot share an attribute (P5). -/
theorem prop14 {Thing : Type u} {Attr : Type v} [Spinozist Thing Attr]
    (s : Thing) (hs : Substance s) : s = God := by
  have hg := god_spec (Thing := Thing) (Attr := Attr)
  obtain ⟨a, ha⟩ := subst_has_attr s hs
  exact no_shared_attr s God a hs hg.1 ha (hg.2 a)

/-- **I P14, Cor. 1.** God is unique: there is only one substance. -/
theorem unique_substance {Thing : Type u} {Attr : Type v} [Spinozist Thing Attr]
    (s t : Thing) (hs : Substance s) (ht : Substance t) : s = t :=
  (prop14 s hs).trans (prop14 t ht).symm

/-- **I P15.** Whatever is, is in God. -/
theorem prop15 {Thing : Type u} {Attr : Type v} [Spinozist Thing Attr]
    (x : Thing) : inn x (God : Thing) := by
  obtain ⟨s, hs, hx⟩ := grounded x
  rw [prop14 s hs] at hx
  exact hx

/-- **I P18.** God is the immanent, not the transitive, cause of all things. -/
theorem prop18 {Thing : Type u} {Attr : Type v} [Spinozist Thing Attr]
    (x : Thing) : causes (God : Thing) x :=
  inherence_is_causation x God (prop15 x)

/-- *Deus sive Natura*: every thing is either God itself or a mode that is in God. -/
theorem deus_sive_natura {Thing : Type u} {Attr : Type v} [Spinozist Thing Attr]
    (x : Thing) : x = God ∨ (¬ Substance x ∧ inn x (God : Thing)) := by
  rcases Classical.em (Substance x) with h | h
  · exact Or.inl (prop14 x h)
  · exact Or.inr ⟨h, prop15 x⟩

/-- Every thing other than God is a mode of God (I D5). -/
theorem mode_of_god {Thing : Type u} {Attr : Type v} [Spinozist Thing Attr]
    (x : Thing) (hx : x ≠ God) : Mode x :=
  ⟨God, fun h => hx h.symm, prop15 x⟩

end Spinozist

/-! ## A model: the axioms are consistent

`Thing := Bool`: `true` is God and `false` is a mode.
`Attr := Nat`: infinitely many attributes, as I D6 requires.
-/
namespace SpinozaModel

open Spinozist

instance : Spinozist Bool Nat where
  inn := fun _ y => y = true
  conceivedThrough := fun _ y => y = true
  hasAttr := fun x _ => x = true
  causes := fun c _ => c = true
  ax1 := by
    intro x
    cases x
    · exact Or.inr ⟨true, by decide, rfl⟩
    · exact Or.inl rfl
  subst_has_attr := fun _ h => ⟨0, h.1⟩
  no_shared_attr := fun _ _ _ _ _ hs ht => hs.trans ht.symm
  god_exists := ⟨true, ⟨rfl, rfl⟩, fun _ => rfl⟩
  grounded := fun _ => ⟨true, ⟨rfl, rfl⟩, rfl⟩
  inherence_is_causation := fun _ _ h => h

/-- In the model, God is `true`. -/
example : (God : Bool) = true :=
  (prop14 (Thing := Bool) (Attr := Nat) true ⟨rfl, rfl⟩).symm

/-- `false` is not a substance: it is a mode, so the model is not trivially monist. -/
example : ¬ Substance (Attr := Nat) false := by
  intro h
  have h' : false = true := h.1
  cases h'

end SpinozaModel

-- #print axioms Spinozist.deus_sive_natura   -- uses Classical.choice (via `God`, `em`)
