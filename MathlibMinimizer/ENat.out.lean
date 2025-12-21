section Mathlib.Order.Notation

public section

/-- Typeclass for the `⊤` (`\top`) notation -/

class Top (α : Type) where
  /-- The top (`⊤`, `\top`) element -/
  top : α

end

end Mathlib.Order.Notation

section Mathlib.Tactic.OfNat

public meta section

/--
This macro is a shorthand for `OfNat.ofNat` combined with `no_index`.

When writing lemmas about `OfNat.ofNat`, the term needs to be wrapped
in `no_index` so as not to confuse `simp`, as `no_index (OfNat.ofNat n)`.

Some discussion is [on Zulip here](https://leanprover.zulipchat.com/#narrow/stream/287929-mathlib4/topic/.E2.9C.94.20Polynomial.2Ecoeff.20example/near/395438147).
-/
macro "ofNat(" n:term ")" : term => `(no_index (OfNat.ofNat $n))

end

end Mathlib.Tactic.OfNat

section Mathlib.Data.Nat.Init

public section

namespace Nat

/-- A type class for natural numbers which are greater than or equal to `2`.

`NeZero` and `AtLeastTwo` are used for numeric literals, and also for groups of related lemmas
sharing a common value of `n` that needs to be nonzero, or at least `2`, and where it is
convenient to pass this information implicitly. Instances for these classes cover some of the
cases where it is most structurally obvious from the syntactic form of `n` that it satisfies the
required conditions, such as `m + 1`. Less widely used cases may be defined as lemmas rather than
global instances and then made into instances locally where needed. If implicit arguments,
appearing before other explicit arguments, are allowed to be `autoParam`s in a future version of
Lean, such an `autoParam` that is proved `by lia` might be a more general replacement for the
use of typeclass inference for this purpose. -/
class AtLeastTwo (n : Nat) : Prop where
  prop : 2 ≤ n

instance (n : Nat) [NeZero n] : (n + 1).AtLeastTwo :=
  sorry

end Nat

end

end Mathlib.Data.Nat.Init

section Mathlib.Order.TypeTags

public section

def _root_.WithTop : Type → Type := fun α => Option α

namespace WithBot

instance _root_.WithTop.top : {α : Type} → Top (WithTop α) := sorry

end WithBot

end

end Mathlib.Order.TypeTags

section Mathlib.Data.Nat.Cast.Defs

public section

/-- Recognize numeric literals which are at least `2` as terms of `R` via `Nat.cast`. This
instance is what makes things like `37 : R` type check.  Note that `0` and `1` are not needed
because they are recognized as terms of `R` (at least when `R` is an `AddMonoidWithOne`) through
`Zero` and `One`, respectively. -/

instance instOfNatAtLeastTwo {n : Nat} [NatCast R] [Nat.AtLeastTwo n] :
    OfNat R n where
  ofNat := sorry

@[simp, norm_cast] theorem Nat.cast_ofNat {n : Nat} [NatCast R] [Nat.AtLeastTwo n] :
    (Nat.cast ofNat(n) : R) = ofNat(n) := sorry

end

end Mathlib.Data.Nat.Cast.Defs

section Mathlib.Data.ENat.Defs

public section

/-- Extended natural numbers `ℕ∞ = WithTop ℕ`. -/
def ENat : Type := WithTop Nat deriving Top, Inhabited

notation "ℕ∞" => ENat

namespace ENat

instance instNatCast : NatCast ℕ∞ := sorry

end ENat

end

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

