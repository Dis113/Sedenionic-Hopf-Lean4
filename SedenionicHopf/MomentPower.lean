import SedenionicHopf.DampSum

/-!
# The two powers on the planar annuli of Corollary 20.20

At p = 4/3 the direct pairing gives the exponent 1/4.
The quadratic bound supplies zero loss above the second endpoint.
-/

namespace SedenionicHopf.MomentPower

noncomputable section

def loss (p : ℝ) : ℝ := if p < 4/3 then 1/p+1/2 else 1/p-1/2

def alpha (p : ℝ) : ℝ := if p < 4/3 then p/(4-p) else 1

variable {p : ℝ}

theorem small (hp : 1 ≤ p) (hp' : p < 4/3) :
    loss p * alpha p = (2+p)/(2*(4-p)) := by
  have h : 0 < p := by linarith
  have hk : 0 < 4-p := by linarith
  rw [loss,alpha,if_pos hp',if_pos hp']
  field_simp
  ring

theorem bounds (hp : 1 ≤ p) (hp' : p ≤ 2) :
    0 ≤ loss p ∧ loss p ≤ 3/2 ∧ 0 < alpha p := by
  have h : 0 < p := by linarith
  have h1 : 1 / p ≤ 1 := (div_le_one h).mpr hp
  have h2 : 1 / 2 ≤ 1 / p := one_div_le_one_div_of_le h hp'
  unfold loss alpha
  split
  · exact ⟨by linarith,by linarith,div_pos h (by linarith)⟩
  · exact ⟨by linarith,by linarith,zero_lt_one⟩

theorem endpoint : loss (4/3) = 1/4 ∧ alpha (4/3) = 1 ∧ loss 1 = 3/2 ∧ loss 2 = 0 := by
  norm_num [loss,alpha]

end
end SedenionicHopf.MomentPower
