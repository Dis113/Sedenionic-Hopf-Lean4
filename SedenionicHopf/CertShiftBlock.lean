import SedenionicHopf.CertShiftCore

/-!
# Splitting the integer Horner shift into short blocks

Each checked list represents the shift of the suffix beginning at its
index. The power of b is computed from the length of the unprocessed
input tail, so the shift inside each block has the same denominator
clearing as the full shift.
-/

namespace SedenionicHopf.CertShiftBlock

open CertShiftCore
export CertShiftCore (block)


private theorem agree {l u : List ℤ} {j : ℕ}
    (h : shift (l.drop j) = u) : shift l = resume u j l := by
  induction j generalizing l with
  | zero => simpa only [List.drop_zero,resume] using h
  | succ j ih =>
    cases l with
    | nil => simpa only [List.drop_nil,resume] using h
    | cons c l =>
      rw [List.drop_succ_cons] at h
      rw [shift,resume,ih h]

theorem start {l : List ℤ} {i : ℕ} (h : l.length ≤ i) :
    shift (l.drop i) = [] := by
  rw [List.drop_eq_nil_of_le h,shift]

theorem step {l u v : List ℤ} {i j : ℕ}
    (h : shift (l.drop (i+j)) = u) (he : block l i j u = v) :
    shift (l.drop i) = v := by
  rw [← List.drop_drop] at h
  exact (agree h).trans he

theorem finish {l v : List ℤ} (h : shift (l.drop 0) = v)
    (hp : allPositive v = true) : allPositive (shift l) = true := by
  rw [List.drop_zero] at h
  rw [h,hp]

end SedenionicHopf.CertShiftBlock
