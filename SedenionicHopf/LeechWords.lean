import SedenionicHopf.PolarizedGolay

/-!
# The code and residue classes of the Leech lattice

The first twelve coordinates determine the other twelve modulo two.
Before reflection and division by √8, a shortest vector has squared
sum 32. Its parity, the next binary digit and the sum modulo eight
determine the lattice congruences.
-/

namespace SedenionicHopf.LeechWords

open PolarizedLeechData

def code (c : Fin 24 → ℤ) : Prop :=
  (∀ i, 0 ≤ c i ∧ c i ≤ 1) ∧ ∀ i : Fin 12,
    c (i.natAdd 12) % 2 = (∑ j : Fin 12, A i j * c (j.castAdd 12)) % 2

def bits (p : ℤ) (v : Fin 24 → ℤ) (i : Fin 24) : ℤ := ((v i - p) / 2) % 2

def valid (p : ℤ) (v : Fin 24 → ℤ) : Prop :=
  (∀ i, v i % 2 = p) ∧ code (bits p v) ∧
    (∑ i, v i) % 8 = (4 * p) % 8 ∧ (∑ i, v i ^ 2) = 32

def encode (u : Fin 12 → Fin 2) : Fin 24 → ℤ :=
  Fin.append (fun j => ((u j).val : ℤ))
    (fun i => (∑ j, A i j * (u j).val) % 2)

theorem first (u : Fin 12 → Fin 2) (j : Fin 12) :
    encode u (j.castAdd 12) = (u j).val := by simp [encode]

theorem second (u : Fin 12 → Fin 2) (i : Fin 12) :
    encode u (i.natAdd 12) = (∑ j, A i j * (u j).val) % 2 := by rw [encode, Fin.append_right]

theorem encode_code (u : Fin 12 → Fin 2) : code (encode u) := by
  constructor
  · intro i
    induction i using Fin.addCases (m := 12) (n := 12)
    · rw [first]; omega
    · rw [second]; omega
  · intro i
    simp only [first, second, Int.emod_emod]

theorem encode_injective : Function.Injective encode := by
  intro u w h
  funext j
  have he := congrFun h (j.castAdd 12)
  rw [first, first] at he
  exact Fin.ext (by exact_mod_cast he)

def words : Finset (Fin 24 → ℤ) := Finset.univ.image encode

theorem mem_words (c : Fin 24 → ℤ) : c ∈ words ↔ code c := by
  rw [words, Finset.mem_image]
  constructor
  · rintro ⟨u,_,rfl⟩
    exact encode_code u
  intro hc
  let u : Fin 12 → Fin 2 := fun j => ⟨(c (j.castAdd 12)).toNat, by
    have := hc.1 (j.castAdd 12)
    omega⟩
  have h (j : Fin 12) : ((u j).val : ℤ) = c (j.castAdd 12) :=
    Int.toNat_of_nonneg (hc.1 _).1
  refine ⟨u,Finset.mem_univ _,?_⟩
  funext i
  induction i using Fin.addCases (m := 12) (n := 12) with
  | left j => exact (first u j).trans (h j)
  | right i =>
    simp only [second, h, ← hc.2 i]
    have := hc.1 (i.natAdd 12)
    omega

theorem card_words : words.card = 4096 := by
  rw [words, Finset.card_image_of_injective _ encode_injective, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  decide

theorem weight_gap {c : Fin 24 → ℤ} (hc : code c) :
    (∑ i, c i) = 0 ∨ 8 ≤ ∑ i, c i := by
  have he (i : Fin 24) : c i % 2 = c i := by have := hc.1 i; omega
  have h := PolarizedGolay.weight_zero_or_ge_eight (fun i => c (i.castAdd 12))
  simp only [← hc.2, he] at h
  rw [Fin.sum_univ_add (a := 12) (b := 12)]
  exact h

def generator (i : Fin 24) (j : Fin 12) : ℤ :=
  Fin.append (fun k => if k = j then 1 else 0) (fun k => A k j) i

private def gram (j k : Fin 12) : ℤ := ∑ i, generator i j * generator i k

private def triangular (j k : Fin 12) : ℤ :=
  if j < k then gram j k / 2 else if j = k then gram j k / 4 else 0

set_option maxHeartbeats 2000000 in
private theorem gram_eq : ∀ j k, gram j k = 2 * (triangular j k + triangular k j) := by
  decide +kernel

private theorem sum_sq (u : Fin 12 → ℤ) :
    4 ∣ ∑ i, (∑ j, generator i j * u j) ^ 2 := by
  have he : ∑ i, (∑ j, generator i j * u j) ^ 2 =
      ∑ j, ∑ k, u j * u k * gram j k := by
    simp only [pow_two, gram, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [he]
  refine ⟨∑ j, ∑ k, u j * u k * triangular j k, ?_⟩
  rw [show (4 : ℤ) = 2 + 2 by norm_num, add_mul]
  conv_rhs => rhs; arg 2; rw [Finset.sum_comm]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [gram_eq]
  ring

private theorem square_mod (x : ℤ) : 4 ∣ x ^ 2 - x % 2 := by
  have h : x = 2 * (x / 2) ∨ x = 2 * (x / 2) + 1 := by omega
  rcases h with he|he
  · rw [show x % 2 = 0 by omega]
    exact ⟨(x / 2)^2, by linear_combination (x + 2 * (x / 2)) * he⟩
  · rw [show x % 2 = 1 by omega]
    exact ⟨(x / 2)^2 + x / 2, by linear_combination (x + 2 * (x / 2) + 1) * he⟩

/-- Every word of this code has weight divisible by four. -/
theorem weight_dvd {c : Fin 24 → ℤ} (hc : code c) : 4 ∣ ∑ i, c i := by
  let u (j : Fin 12) := c (j.castAdd 12)
  have h (i : Fin 24) : (∑ j, generator i j * u j) % 2 = c i := by
    have hi : c i % 2 = c i := by have := hc.1 i; omega
    induction i using Fin.addCases (m := 12) (n := 12) with
    | left j =>
      simp only [generator, Fin.append_left, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, u, hi]
    | right i =>
      simp only [generator, Fin.append_right, u]
      exact (hc.2 i).symm.trans hi
  have hd : 4 ∣ (∑ i, (∑ j, generator i j * u j) ^ 2) - ∑ i, c i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun i _ => by rw [← h i]; exact square_mod _
  exact (dvd_sub_right (sum_sq u)).mp hd

end SedenionicHopf.LeechWords
