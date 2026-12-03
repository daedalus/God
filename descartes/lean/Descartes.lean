/-
  Descartes.lean — Descartes' two proofs of God, in Lean 4 (core only, no Mathlib).

  Part I   Meditation V   the ontological argument
  Part II  Meditation III the causal ("trademark") argument

  Each part has three pieces:
  * the argument itself, stated as a theorem whose hypotheses are Descartes' premises;
  * a concrete model, which shows the premises are consistent and the theorem is
    not vacuously true;
  * countermodels, which show each contested premise is load-bearing.
    These are the classic objections (Leibniz, Kant, Gaunilo/Caterus, Gassendi),
    made precise.
-/

namespace Descartes

/-! ## Part I — Meditation V: the ontological argument

The domain `Being` ranges over *objects of thought*. That includes possibilia, not only
actual things. Actual existence is a predicate `Actual` on that domain, and
`Perfection` says which properties are perfections. Treating existence as one such
property is exactly Descartes' move, and exactly what Kant denies. -/

/-- The supremely perfect being: it has every perfection. -/
def Godlike {Being : Type} (Perfection : (Being → Prop) → Prop) (x : Being) : Prop :=
  ∀ φ : Being → Prop, Perfection φ → φ x

/-- **Meditation V.** If existence is a perfection, and the idea of a supremely perfect
being has an object, then that being exists. -/
theorem ontological {Being : Type}
    (Actual : Being → Prop) (Perfection : (Being → Prop) → Prop)
    (existence_is_perfection : Perfection Actual)
    (god_is_possible : ∃ x, Godlike Perfection x) :
    ∃ x, Godlike Perfection x ∧ Actual x :=
  match god_is_possible with
  | ⟨g, hg⟩ => ⟨g, hg, hg Actual existence_is_perfection⟩

/-- Uniqueness ("there cannot be two or more such Gods"). This needs an extra premise:
beings that agree on every perfection are identical. -/
theorem god_unique {Being : Type} (Perfection : (Being → Prop) → Prop)
    (indiscernible : ∀ x y : Being, (∀ φ, Perfection φ → (φ x ↔ φ y)) → x = y)
    {g h : Being} (hg : Godlike Perfection g) (hh : Godlike Perfection h) : g = h :=
  indiscernible g h (fun φ hφ => ⟨fun _ => hh φ hφ, fun _ => hg φ hφ⟩)

/-- **Gaunilo / Caterus.** The proof of `ontological` uses nothing specific to God, so
the same schema "proves" a most-perfect island. Descartes' reply (First Replies) is that
only an *unlimited* essence contains necessary existence, so for islands the analogue
of `god_is_possible` fails. The form of the argument cannot tell the two cases apart:
all the weight rests on that premise. -/
theorem gaunilo {Place : Type}
    (Actual : Place → Prop) (IslandPerfection : (Place → Prop) → Prop)
    (h₁ : IslandPerfection Actual) (h₂ : ∃ x, Godlike IslandPerfection x) :
    ∃ x, Godlike IslandPerfection x ∧ Actual x :=
  ontological Actual IslandPerfection h₁ h₂

namespace OntologicalModels

/-- Consistency: a one-object world whose only perfection is existence. -/
def actual₁ : Unit → Prop := fun _ => True
def perf₁ : (Unit → Prop) → Prop := fun φ => φ = actual₁

example : perf₁ actual₁ ∧ ∃ x, Godlike perf₁ x :=
  ⟨rfl, (), fun φ hφ => (show φ = actual₁ from hφ) ▸ True.intro⟩

/-- **Leibniz's objection.** Descartes must first show the concept is consistent.
If the perfections are jointly unsatisfiable (here one of them is `False`), then
existence can still be a perfection while nothing is Godlike. -/
def perfL : (Unit → Prop) → Prop := fun φ => φ = actual₁ ∨ φ = (fun _ => False)

example : perfL actual₁ ∧ ¬ ∃ x, Godlike perfL x :=
  ⟨Or.inl rfl, fun ⟨_, hx⟩ => hx (fun _ => False) (Or.inr rfl)⟩

/-- **Kant's objection** ("being is not a real predicate"). If existence is not among
the perfections, a Godlike object of thought can fail to exist. In this model it is
`false`, a merely possible being. -/
def actualK : Bool → Prop := fun b => b = true
def perfK : (Bool → Prop) → Prop := fun φ => φ = (fun _ => True)

theorem kant_godlike (x : Bool) : Godlike perfK x :=
  fun φ hφ => (show φ = (fun _ => True) from hφ) ▸ True.intro

example : ¬ perfK actualK ∧ ∃ x, Godlike perfK x ∧ ¬ actualK x :=
  ⟨fun h =>
     have e : actualK false = (fun _ : Bool => True) false :=
       congrFun (show actualK = (fun _ => True) from h) false
     nomatch (show false = true from cast e.symm True.intro),
   false, kant_godlike false, fun h => nomatch (show false = true from h)⟩

end OntologicalModels


/-! ## Part II — Meditation III: the causal ("trademark") argument

Things have *formal* reality: the reality they actually possess. Ideas have
*objective* reality: the reality of what they represent. The causal adequacy principle
says an idea's cause has at least as much formal reality as the idea has objective
reality. -/

/-- Degrees of reality: finitely many degrees, or infinite. -/
inductive Reality where
  | finite (n : Nat)
  | infinite

namespace Reality

/-- Order on degrees of reality, with `infinite` on top. -/
def le : Reality → Reality → Prop
  | finite a, finite b => a ≤ b
  | finite _, infinite => True
  | infinite, infinite => True
  | infinite, finite _ => False

instance : LE Reality := ⟨le⟩

/-- Only infinite reality is at least as great as infinite reality. -/
theorem eq_infinite_of_infinite_le (r : Reality) (h : infinite ≤ r) : r = infinite := by
  cases r with
  | finite n => exact False.elim h
  | infinite => rfl

end Reality

/-- Descartes' premises in Meditation III, packaged as a structure. -/
structure MeditationIII where
  Thing     : Type
  Idea      : Type
  formal    : Thing → Reality       -- formal reality of a thing
  objective : Idea → Reality        -- objective reality of an idea
  cause     : Idea → Thing          -- every idea has some cause
  me        : Thing                 -- the meditator (secured by the cogito)
  ideaOfGod : Idea                  -- found among my ideas
  i_am_finite      : ∃ n, formal me = .finite n   -- I doubt, so I am imperfect
  idea_is_infinite : objective ideaOfGod = .infinite
  causal_adequacy  : ∀ i, objective i ≤ formal (cause i)

namespace MeditationIII

variable (M : MeditationIII)

/-- To be God is to have infinite formal reality. -/
def IsGod (x : M.Thing) : Prop := M.formal x = .infinite

/-- The cause of my idea of God has infinite formal reality. -/
theorem cause_is_god : M.IsGod (M.cause M.ideaOfGod) := by
  have h := M.causal_adequacy M.ideaOfGod
  rw [M.idea_is_infinite] at h
  exact Reality.eq_infinite_of_infinite_le _ h

/-- The idea of God was not made by me: "the mark of the craftsman stamped on his work". -/
theorem idea_not_self_made : M.cause M.ideaOfGod ≠ M.me := by
  intro heq
  have hg : M.IsGod M.me := heq ▸ M.cause_is_god
  obtain ⟨n, hn⟩ := M.i_am_finite
  have h : Reality.finite n = .infinite := hn ▸ hg
  nomatch h

/-- **Meditation III.** God exists, and God is not me. -/
theorem god_exists : ∃ g, M.IsGod g ∧ g ≠ M.me :=
  ⟨M.cause M.ideaOfGod, M.cause_is_god, M.idea_not_self_made⟩

end MeditationIII

/-- The premises are consistent: a two-thing world (me and God). -/
def model : MeditationIII where
  Thing     := Bool                       -- false = me, true = God
  Idea      := Unit
  formal    := fun | true => .infinite | false => .finite 1
  objective := fun _ => .infinite
  cause     := fun _ => true
  me        := false
  ideaOfGod := ()
  i_am_finite      := ⟨1, rfl⟩
  idea_is_infinite := rfl
  causal_adequacy  := fun _ => True.intro

/-- **Gassendi / Hobbes.** Without the causal adequacy principle, I could be the author
of my idea of the infinite (for example by negating or amplifying finite ideas).
Countermodel: a world whose only thing is me. My idea of God has infinite objective
reality and I am its cause. Every premise of `MeditationIII` except `causal_adequacy`
holds; adequacy fails, and nothing is God. -/
namespace Gassendi

abbrev Thing := Unit                    -- only me
abbrev Idea  := Unit                    -- only the idea of God
def formal    : Thing → Reality := fun _ => .finite 1
def objective : Idea → Reality  := fun _ => .infinite
def cause     : Idea → Thing    := fun _ => ()
def me        : Thing := ()
def ideaOfGod : Idea  := ()

example :
    (∃ n, formal me = .finite n)                       -- i_am_finite
    ∧ objective ideaOfGod = .infinite                  -- idea_is_infinite
    ∧ cause ideaOfGod = me                             -- I made the idea
    ∧ ¬ (∀ i, objective i ≤ formal (cause i))          -- adequacy fails
    ∧ ¬ ∃ g, formal g = .infinite :=                   -- nothing is God
  ⟨⟨1, rfl⟩, rfl, rfl,
   fun h => False.elim (h ideaOfGod),
   fun ⟨_, h⟩ => nomatch (show Reality.finite 1 = .infinite from h)⟩

end Gassendi

end Descartes
