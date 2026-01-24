module


public import Mathlib.Init
public import Batteries.Tactic.Alias

/-!
# `ExistsUnique`

This file defines the `ExistsUnique` predicate, notated as `∃!`, and proves some of its
basic properties.
-/

@[expose] public section

variable {α : Sort _}

/-- For `p : α → Prop`, `ExistsUnique p` means that there exists a unique `x : α` with `p x`. -/
def ExistsUnique (p : α → Prop) := ∃ x, p x ∧ ∀ y, p y → y = x


theorem ExistsUnique.elim {p : α → Prop} {b : Prop}
    (h₂ : ExistsUnique fun x => p x) (h₁ : ∀ x, p x → (∀ y, p y → y = x) → b) : b :=
  Exists.elim h₂ (fun w hw ↦ h₁ w (And.left hw) (And.right hw))

theorem ExistsUnique.exists {p : α → Prop} : (ExistsUnique fun x => p x) → ∃ x, p x | ⟨x, h, _⟩ => ⟨x, h⟩

@[simp] theorem existsUnique_iff_exists [Subsingleton α] {p : α → Prop} :
    (ExistsUnique fun x => p x) ↔ ∃ x, p x :=
  ⟨fun h ↦ h.exists, Exists.imp fun x hx ↦ ⟨hx, fun y _ ↦ Subsingleton.elim y x⟩⟩

@[simp] theorem existsUnique_false : ¬ExistsUnique fun _ : α => False := fun ⟨_, h, _⟩ ↦ h

/--
warning: generated tactic cannot close the goal
  · instantiate approx
    cases #6d18 <;>
      instantiate approx <;>
        cases #b5b6 <;>
          cases #a019 <;>
            instantiate approx <;>
              cases #6d18 <;>
                instantiate approx <;>
                  cases #6d18 <;>
                    instantiate approx <;>
                      cases #6d18 <;>
                        instantiate approx <;>
                          cases #6d18 <;>
                            instantiate approx <;>
                              cases #6d18 <;>
                                instantiate approx <;>
                                  cases #6d18 <;>
                                    instantiate approx <;>
                                      cases #6d18 <;>
                                        instantiate approx <;>
                                          cases #6d18 <;>
                                            instantiate approx <;>
                                              cases #6d18 <;>
                                                instantiate approx <;>
                                                  cases #6d18 <;>
                                                    instantiate approx <;>
                                                      cases #6d18 <;> instantiate only [#bf32] <;> sorry
Initial goal
case grind
α : Sort u_2
p : α → Sort u_1
inst✝ : ∀ (x : α), Subsingleton (p x)
q : (x : α) → p x → Prop
b : Prop
h₁ : ∀ (x : α) (h : p x), q x h → (∀ (y : α) (hy : p y), q y hy → y = x) → b
h₂ : ExistsUnique fun x => ∃ h, q x h
x✝ : α
w✝ : p x✝
h✝² : q x✝ w✝
h✝¹ : ∀ (y : α), (∃ h, q y h) → y = x✝
h✝ : ¬b
⊢ False
---
info: Try this:
  [apply] grind =>
    instantiate approx
    cases #6d18 <;>
      instantiate approx <;>
        cases #b5b6 <;>
          cases #a019 <;>
            instantiate approx <;>
              cases #6d18 <;>
                instantiate approx <;>
                  cases #6d18 <;>
                    instantiate approx <;>
                      cases #6d18 <;>
                        instantiate approx <;>
                          cases #6d18 <;>
                            instantiate approx <;>
                              cases #6d18 <;>
                                instantiate approx <;>
                                  cases #6d18 <;>
                                    instantiate approx <;>
                                      cases #6d18 <;>
                                        instantiate approx <;>
                                          cases #6d18 <;>
                                            instantiate approx <;>
                                              cases #6d18 <;>
                                                instantiate approx <;>
                                                  cases #6d18 <;>
                                                    instantiate approx <;>
                                                      cases #6d18 <;> instantiate only [#bf32] <;> sorry
---
warning: declaration uses 'sorry'
-/
#guard_msgs in
theorem ExistsUnique.elim₂ {p : α → Sort _} [∀ x, Subsingleton (p x)]
    {q : ∀ (x) (_ : p x), Prop} {b : Prop} (h₂ : ExistsUnique fun x => ExistsUnique fun h : p x => q x h)
    (h₁ : ∀ (x) (h : p x), q x h → (∀ (y) (hy : p y), q y hy → y = x) → b) : b := by
  simp only [existsUnique_iff_exists] at h₂
  apply h₂.elim
  grind? +suggestions
