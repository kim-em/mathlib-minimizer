import Mathlib

open IsDedekindDomain HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)

-- On v4.28.0-rc1 this `#synth` hit the typeclass heartbeat limit; on v4.37.0 it succeeds.
/-- info: Algebra.toModule.toMulAction -/
#guard_msgs in
#synth MulAction (↥(adicCompletionIntegers K v)) (adicCompletion K v)
