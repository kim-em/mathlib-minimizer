import Lean.Elab.Command

section Mathlib.Logic.Function.Basic

namespace Function

section Update

variable {α : Sort u} {β : α → Sort v} {α' : Sort w} [DecidableEq α]
  {f : (a : α) → β a} {a : α} {b : β a}

@[grind]
def update (f : ∀ a, β a) (a' : α) (v : β a') (a : α) : β a :=
  if h : a = a' then Eq.ndrec v sorry else f a

end Update

end Function

end Mathlib.Logic.Function.Basic

section Mathlib.Order.Defs.PartialOrder

section Preorder

class Preorder (α : Type) extends LE α, LT α where
  le_refl : ∀ a : α, a ≤ a
  le_trans : ∀ a b c : α, a ≤ b → b ≤ c → a ≤ c
  lt := fun a b => a ≤ b ∧ ¬b ≤ a
  lt_iff_le_not_ge : ∀ a b : α, a < b ↔ a ≤ b ∧ ¬b ≤ a := by intros; rfl

instance [Preorder α] : Std.IsPreorder α where
  le_refl := sorry
  le_trans := sorry

end Preorder

section PartialOrder

class PartialOrder (α : Type) extends Preorder α where
  le_antisymm : ∀ a b : α, a ≤ b → b ≤ a → a = b

instance [PartialOrder α] : Std.IsPartialOrder α where
  le_antisymm := sorry

end PartialOrder

end Mathlib.Order.Defs.PartialOrder

section Mathlib.Order.Notation

syntax:68 term:68 " ⊔ " term:69 : term

syntax:69 term:69 " ⊓ " term:70 : term

macro_rules
| `($a ⊔ $b) => `(Max.max $a $b)
| `($a ⊓ $b) => `(Min.min $a $b)

end Mathlib.Order.Notation

section Mathlib.Order.Basic

open Function

variable {ι α β : Type} {π : ι → Type}

instance Pi.hasLe [∀ i, LE (π i)] :
    LE (∀ i, π i) where le x y := sorry

instance Pi.preorder [∀ i, Preorder (π i)] : Preorder (∀ i, π i) where
  le_refl := sorry
  le_trans := sorry

instance Pi.partialOrder [∀ i, PartialOrder (π i)] : PartialOrder (∀ i, π i) where
  le_antisymm := sorry

section Function

variable [DecidableEq ι] [∀ i, Preorder (π i)] {x y : ∀ i, π i} {i : ι} {a b : π i}

theorem le_update_iff : x ≤ Function.update y i a ↔ x i ≤ a ∧ ∀ (j) (_ : j ≠ i), x j ≤ y j :=
  sorry

theorem le_update_self_iff : x ≤ update x i a ↔ x i ≤ a := sorry

theorem _root_.update_le_self_iff : ∀ {ι : Type} {π : ι → Type} [inst : DecidableEq ι] [inst_1 : (i : ι) → Preorder (π i)] {x : (i : ι) → π i}
  {i : ι} {a : π i}, Function.update x i a ≤ x ↔ a ≤ x i := sorry

end Function

end Mathlib.Order.Basic

public section

class SemilatticeSup (α : Type) extends PartialOrder α where
  sup : α → α → α
  le_sup_left : ∀ a b : α, a ≤ sup a b
  le_sup_right : ∀ a b : α, b ≤ sup a b
  sup_le : ∀ a b c : α, a ≤ c → b ≤ c → sup a b ≤ c

open Lean Parser Elab Command

elab "#guard_panic " "in " cmd:command : command => do
  withReader ({ · with snap? := none }) do
    elabCommandTopLevel cmd
  let init : MessageLog := .empty
  let msgs := (← get).messages ++
    (← get).snapshotTasks.foldl (fun acc t => acc ++ t.get.getAll.foldl (· ++ ·.diagnostics.msgLog) init) init
  modify ({ · with snapshotTasks := #[] })
  let mut foundPanic := false
  for msg in msgs.toList do
    if msg.isSilent then continue
    let msgStr ← msg.data.toString
    let parts := msgStr.splitOn "PANIC"
    if parts.length > 1 then
      foundPanic := true
      break
  if foundPanic then
    modify fun st => { st with messages := .empty }
  else
    modify fun st => { st with messages := msgs }
    logError "Expected a PANIC but none was found"

namespace Function

variable {ι : Type} {π : ι → Type} [DecidableEq ι]

#guard_msgs in
#guard_panic in
theorem update_sup [∀ i, SemilatticeSup (π i)] (f : ∀ i, π i) (i : ι) (a b : π i) :
    update f i (a ⊔ b) = update f i a ⊔ update f i b := by
  grind? +lax [le_update_iff, le_update_self_iff, update_le_self_iff]

end Function

