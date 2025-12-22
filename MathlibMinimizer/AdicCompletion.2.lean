import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.Analysis.Normed.Module.Basic

open IsDedekindDomain HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)

/--
error: failed to synthesize
  MulAction (↥(adicCompletionIntegers K v)) (adicCompletion K v)
(deterministic) timeout at `typeclass`, maximum number of heartbeats (20000) has been reached

Note: Use `set_option synthInstance.maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
#synth MulAction (↥(adicCompletionIntegers K v)) (adicCompletion K v)
