section Mathlib.Order.Notation

class Top (α : Type) where
  top : α

end Mathlib.Order.Notation

section Mathlib.Tactic.OfNat

macro "ofNat(" n:term ")" : term => `(no_index (OfNat.ofNat $n))

end Mathlib.Tactic.OfNat

section Mathlib.Data.Nat.Init

namespace Nat

class AtLeastTwo (n : Nat) : Prop where
  prop : 2 ≤ n

instance (n : Nat) [NeZero n] : (n + 1).AtLeastTwo :=
  sorry

end Nat

end Mathlib.Data.Nat.Init

section Mathlib.Order.TypeTags

def WithTop : Type → Type := fun α => Option α

instance WithTop.top : {α : Type} → Top (WithTop α) := sorry

end Mathlib.Order.TypeTags

section Mathlib.Data.Nat.Cast.Defs

instance instOfNatAtLeastTwo {n : Nat} [NatCast R] [Nat.AtLeastTwo n] :
    OfNat R n where
  ofNat := sorry

@[simp, norm_cast] theorem Nat.cast_ofNat {n : Nat} [NatCast R] [Nat.AtLeastTwo n] :
    (Nat.cast ofNat(n) : R) = ofNat(n) := sorry

end Mathlib.Data.Nat.Cast.Defs

section Mathlib.Data.ENat.Defs

def ENat : Type := WithTop Nat deriving Top, Inhabited

notation "ℕ∞" => ENat

instance ENat.instNatCast : NatCast ℕ∞ := sorry

end Mathlib.Data.ENat.Defs

variable {Foo : ℕ∞ → Prop} {Bar : Prop}

#guard_msgs in
example (foo_imp_bar : ∀ x, Foo x → Bar) (h : Foo 2) : Bar := by
  grind

#guard_msgs in
example (foo_imp_bar : ∀ x, Foo x → Bar) (h : Foo 2) : Bar := by
  norm_cast at h
  grind

#guard_msgs in
example (foo_imp_bar : ∀ x, Foo x → Bar) (h : Foo 2) : Bar := by
  norm_cast at h
  norm_cast at h
  grind
