import Lean.LibrarySuggestions.Default

public section

variable {α : Sort _}

def ExistsUnique (p : α → Prop) := ∃ x, p x ∧ ∀ y, p y → y = x

theorem ExistsUnique.elim {p : α → Prop} {b : Prop}
    (h₂ : ExistsUnique fun x => p x) (h₁ : ∀ x, p x → (∀ y, p y → y = x) → b) : b :=
  sorry

theorem existsUnique_iff_exists [Subsingleton α] {p : α → Prop} :
    (ExistsUnique fun x => p x) ↔ ∃ x, p x :=
  sorry

theorem existsUnique_false : ¬ExistsUnique fun _ : α => False := sorry

/--
info: Library suggestions:
  eq_iff_true_of_subsingleton (score: 0.969275)
  elim (score: 1.000000)
  existsUnique_false (score: 1.000000)
  Fin.subsingleton_iff_le_one (score: 0.969275)
  existsUnique_iff_exists (score: 1.000000)
  Option.choice_eq_default (score: 0.969275)
  Option.choice_eq_some (score: 0.969275)
  Subsingleton.allEq (score: 0.969275)
  Subsingleton.elim (score: 0.969275)
  Subsingleton.helim (score: 0.969275)
  Option.choice_eq_none_iff_not_nonempty (score: 0.623819)
  Option.getD_choice (score: 0.623819)
  Option.isNone_choice_eq_false (score: 0.623819)
  Option.isNone_choice_iff_not_nonempty (score: 0.623819)
  Option.isSome_choice (score: 0.623819)
  Option.isSome_choice_iff_nonempty (score: 0.623819)
  Option.length_toList_choice_eq_one (score: 0.623819)
  Option.size_toArray_choice_eq_one (score: 0.623819)
  eq_of_heq (score: 0.611662)
  heq_comm (score: 0.611662)
  heq_eq_eq (score: 0.611662)
  heq_of_eq (score: 0.611662)
  heq_of_eq_of_heq (score: 0.611662)
  heq_of_heq_of_eq (score: 0.611662)
  heq_self_iff_true (score: 0.611662)
  proof_irrel_heq (score: 0.611662)
  type_eq_of_heq (score: 0.611662)
  HEq.comm (score: 0.611662)
  HEq.congr_simp (score: 0.611662)
  HEq.subst (score: 0.611662)
  HEq.symm (score: 0.611662)
  HEq.trans (score: 0.611662)
  and_true (score: 0.604642)
  dite_else_true (score: 0.604642)
  dite_then_true (score: 0.604642)
  dite_true (score: 0.604642)
  eq_self (score: 0.604642)
  eq_self_iff_true (score: 0.604642)
  eq_true (score: 0.604642)
  exists_true_left (score: 0.604642)
  false_iff_true (score: 0.604642)
  false_imp_iff (score: 0.604642)
  false_implies (score: 0.604642)
  false_of_true_eq_false (score: 0.604642)
  false_of_true_iff_false (score: 0.604642)
  forall_false (score: 0.604642)
  forall_prop_of_false (score: 0.604642)
  if_true (score: 0.604642)
  if_true_left (score: 0.604642)
  if_true_right (score: 0.604642)
  iff_self (score: 0.604642)
  iff_true (score: 0.604642)
  iff_true_intro (score: 0.604642)
---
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
  suggestions
  grind? +suggestions
