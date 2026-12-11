import SedenionicHopf.GaussianWindowFourier

/-!
# Gaussian localization in the restriction argument
-/

namespace SedenionicHopf.RestrictGaussian

open EuclideanWirtinger GaussianWindowNorms

/-- Localize a physical-space function near `y` with a Gaussian of width `R`. -/
noncomputable def localize {n : ℕ} (R : ℝ) (Φ : Source n → ℂ) (y x : Source n) : ℂ :=
  (W R (x-y) : ℂ) * Φ x

end SedenionicHopf.RestrictGaussian
