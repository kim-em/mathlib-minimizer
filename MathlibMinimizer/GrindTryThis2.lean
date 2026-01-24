/-
Copyright (c) 2017 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro
-/
module

public import Batteries.Tactic.Alias
public import Mathlib.Tactic.TypeStar

/-!
# Boolean quantifiers

This proves a few properties about `List.all` and `List.any`, which are the `Bool` universal and
existential quantifiers. Their definitions are in core Lean.
-/

public section


variable {α : Type*} {p : α → Prop} [DecidablePred p] {l : List α} {a : α}

namespace List

theorem all_iff_forall_prop : (all l fun a => p a) ↔ ∀ a ∈ l, p a := by
  simp

#guard_msgs in
example : (any l fun a => p a) ↔ ∃ a ∈ l, p a := by
  grind

/--
warning: generated tactic cannot close the goal
  · instantiate approx
    cases #1385
    · cases #95dd <;> instantiate only [#7e51]
    · done
Initial goal
case grind
α : Type u_1
p : α → Prop
inst✝ : DecidablePred p
l : List α
a : α
h✝ : ((l.any fun a => decide (p a)) = true) = ∀ (a : α), a ∈ l → ¬p a
⊢ False
---
info: Try these:
  [apply] grind only [#1385, #95dd, #7e51]
  [apply] grind only
  [apply] grind =>
    instantiate approx
    cases #1385
    · cases #95dd <;> instantiate only [#7e51]
    · done
-/
#guard_msgs in
example : (any l fun a => p a) ↔ ∃ a ∈ l, p a := by
  grind?

/--
error: `grind` failed
case grind.1
α : Type u_1
p : α → Prop
inst✝ : DecidablePred p
l : List α
a : α
h✝¹ : ((l.any fun a => decide (p a)) = true) = ∀ (a : α), a ∈ l → ¬p a
left✝ : (l.any fun a => decide (p a)) = true
right✝ : ∀ (a : α), a ∈ l → ¬p a
⊢ False
[grind] Goal diagnostics
  [facts] Asserted facts
    [prop] ((l.any fun a => decide (p a)) = true) = ∀ (a : α), a ∈ l → ¬p a
    [prop] (l.any fun a => decide (p a)) = true
    [prop] ∀ (a : α), a ∈ l → ¬p a
  [eqc] True propositions
    [prop] ((l.any fun a => decide (p a)) = true) = ∀ (a : α), a ∈ l → ¬p a
    [prop] (l.any fun a => decide (p a)) = true
    [prop] ∀ (a : α), a ∈ l → ¬p a
  [eqc] Equivalence classes
    [eqc] {true, l.any fun a => decide (p a)}
  [cases] Case analyses
    [cases] [1/2]: ((l.any fun a => decide (p a)) = true) = ∀ (a : α), a ∈ l → ¬p a
      [cases] source: Initial goal
  [ematch] E-matching patterns
    [thm] local_0: [@Membership.mem `[α] `[List α] `[instMembership] `[l] #1]
    [thm] local_0: [p #1]
-/
#guard_msgs in
example : (any l fun a => p a) ↔ ∃ a ∈ l, p a := by
  grind only [#1385, #95dd, #7e51]

/--
error: `grind` failed
case grind.1
α : Type u_1
p : α → Prop
inst : DecidablePred p
l : List α
a : α
h : ((l.any fun a => decide (p a)) = true) = ∀ (a : α), a ∈ l → ¬p a
left : (l.any fun a => decide (p a)) = true
right : ∀ (a : α), a ∈ l → ¬p a
⊢ False
[grind] Goal diagnostics
  [facts] Asserted facts
    [prop] ((l.any fun a => decide (p a)) = true) = ∀ (a : α), a ∈ l → ¬p a
    [prop] (l.any fun a => decide (p a)) = true
    [prop] ∀ (a : α), a ∈ l → ¬p a
  [eqc] True propositions
    [prop] ((l.any fun a => decide (p a)) = true) = ∀ (a : α), a ∈ l → ¬p a
    [prop] (l.any fun a => decide (p a)) = true
    [prop] ∀ (a : α), a ∈ l → ¬p a
  [eqc] Equivalence classes
    [eqc] {true, l.any fun a => decide (p a)}
  [cases] Case analyses
    [cases] [1/2]: ((l.any fun a => decide (p a)) = true) = ∀ (a : α), a ∈ l → ¬p a
      [cases] source: Initial goal
  [ematch] E-matching patterns
    [thm] local_0: [@Membership.mem `[α] `[List α] `[instMembership] `[l] #1]
    [thm] local_0: [p #1]
-/
#guard_msgs in
example : (any l fun a => p a) ↔ ∃ a ∈ l, p a := by
  grind only

end List
