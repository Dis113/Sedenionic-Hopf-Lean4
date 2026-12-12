import SedenionicHopf.LaguerreTest

/-!
# Finite polynomial conditions for the planar interpolation test

Only coefficient identities, degree bounds and finite sign tests enter.
The analytic construction uses all 168 coefficients, including degree 167.
-/

namespace SedenionicHopf.RationalNodes

open EuclideanWirtinger RationalSign FourierPositive FourierTestMargin
open scoped FourierTransform Real Polynomial

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

local notation "E" => Source 1

def A : ℝ := 299915880331474819921778233
def B : ℝ := 41338072755651595008451120

/-- The simple node at 1 is treated separately. -/
def doubleNodes : Finset ℕ :=
  {3,4,7,9,12,13,16,19,21,25,27,28,31,36,37,39,43,48,49,52,57,61,
    63,64,67,73,75,76,79,81,84,91,93,97,100,103,108,109,111,112,117}

def linear : ℝ[X] := Polynomial.C A - Polynomial.C B * Polynomial.X

def D : ℝ[X] :=
  ∏ q ∈ doubleNodes, (Polynomial.C (A * q) - Polynomial.C B * Polynomial.X)^2

def R : ℝ[X] := linear * D

theorem nodes : doubleNodes.card = 41 ∧ ∀ q ∈ doubleNodes, 0 < q := by
  decide +kernel

theorem D_pos : (∀ t, 0 ≤ D.eval t) ∧ 0 < D.eval 0 := by
  have h := square_nodes doubleNodes nodes.2 (by norm_num [A] : 0 < A) B
  simpa only [D,Polynomial.eval_prod,Polynomial.eval_pow,Polynomial.eval_sub,
    Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X] using h

/-- S and T are the rescaled polynomials. The quotient H is a witness
of exact division by the simple linear factor. -/
def Conditions (S T H : ℝ[X]) : Prop :=
  let G := S + T
  S - T = linear * H ∧
  (R*S).natDegree < 168 ∧ (R*T).natDegree < 168 ∧
  (∀ b < 168, Odd b → LaguerreParity.coeff 168 (R*S).coeff b = 0) ∧
  (∀ b < 168, Even b → LaguerreParity.coeff 168 (R*T).coeff b = 0) ∧
  G.natDegree ≤ 84 ∧ H.natDegree ≤ 83 ∧
  0 < G.eval 0 ∧
  (∀ j ≤ 84, 0 < (G.comp (Polynomial.C (A/B) + Polynomial.X)).coeff j) ∧
  (∀ j ≤ 83, 0 < H.coeff j)

private theorem expansion {s t : ℝ[X]} (hs : s.natDegree < 168) (ht : t.natDegree < 168)
    (x : ℝ) :
    s.eval x + t.eval x = LaguerreParity.eval 168 (s.coeff + t.coeff) x ∧
    s.eval x - t.eval x = LaguerreParity.eval 168 (s.coeff - t.coeff) x := by
  rw [Polynomial.eval_eq_sum_range' hs, Polynomial.eval_eq_sum_range' ht]
  simp only [LaguerreParity.eval, Pi.add_apply,Pi.sub_apply,add_mul,sub_mul,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,and_self]

/-- Keep both scaled formulas and admissibility for the very same Schwartz function. -/
theorem certificate_pair {S T H : ℝ[X]} (hc : Conditions S T H) :
    ∃ f : SchwartzMap E ℂ,
      (∀ x, f x = primal (A/B) (P A B D.eval (S+T).eval) x) ∧
      (∀ ξ, 𝓕 f ξ = dual (A/B) (P A B D.eval (S+T).eval) (Q A B D.eval H.eval) ξ) ∧
      HasNonnegativeFourier f ∧ 0 < (𝓕 f 0).re ∧
      (∀ x, (f x).im = 0) ∧ (∀ x, 1 ≤ ‖x‖ → (f x).re ≤ 0) ∧
      (∃ r : ℝ → ℝ, ∀ x, (f x).re = r ‖x‖) ∧ (f 0).re = 1 ∧
      exponent f = (S+T).eval 0 / (4 * B * H.eval 0) := by
  obtain ⟨hdiv,hs,ht,hu,hv,hg,hh,hg0,hsg,hsh⟩ := hc
  have ha : 0 < A := by norm_num [A]
  have hb : 0 < B := by norm_num [B]
  obtain ⟨hG,hH⟩ := coefficient_signs (A/B) (S+T) H hg hh hsg hsh
  have hp (x : ℝ) : P A B D.eval (S+T).eval x =
      LaguerreParity.eval 168 ((R*S).coeff + (R*T).coeff) x := by
    rw [← (expansion hs ht x).1, ← Polynomial.eval_add, ← mul_add]
    simp only [P,ell,R,linear,Polynomial.eval_mul,Polynomial.eval_sub,
      Polynomial.eval_C,Polynomial.eval_X]
  have hq (x : ℝ) : Q A B D.eval H.eval x =
      LaguerreParity.eval 168 ((R*S).coeff - (R*T).coeff) x := by
    rw [← (expansion hs ht x).2,← Polynomial.eval_sub,← mul_sub,hdiv]
    simp only [Q,ell,R,linear,Polynomial.eval_mul,Polynomial.eval_sub,
      Polynomial.eval_C,Polynomial.eval_X]
    ring
  obtain ⟨f,hf,hF⟩ := LaguerreTest.pair (div_pos ha hb) hu hv hp hq
  exact ⟨f,hf,hF,RationalSign.admissible_of_pair ha hb D_pos.1 D_pos.2 hg0 hG hH hf hF⟩

theorem certificate {S T H : ℝ[X]} (hc : Conditions S T H) :
    ∃ f : SchwartzMap E ℂ, HasNonnegativeFourier f ∧ 0 < (𝓕 f 0).re ∧
      (∀ x, (f x).im = 0) ∧ (∀ x, 1 ≤ ‖x‖ → (f x).re ≤ 0) ∧
      (∃ r : ℝ → ℝ, ∀ x, (f x).re = r ‖x‖) ∧ (f 0).re = 1 ∧
      exponent f = (S+T).eval 0 / (4 * B * H.eval 0) := by
  obtain ⟨f,_,_,h⟩ := certificate_pair hc
  exact ⟨f,h⟩

end
end SedenionicHopf.RationalNodes
