import Mathlib.Data.ENat.Defs
import Mathlib.Data.Nat.Cast.Defs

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
