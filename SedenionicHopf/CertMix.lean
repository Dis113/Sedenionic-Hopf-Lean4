import SedenionicHopf.CertS
import SedenionicHopf.CertT
import SedenionicHopf.CertScaling
import SedenionicHopf.CertPoly
import SedenionicHopf.CertSnapshot

/-!
# Normalization of the two interpolation vectors

The two scales and the primitive vectors are candidate integers.
All operations below are checked in the kernel. No uniqueness of
either null vector is required.
-/

namespace SedenionicHopf.CertMix

open CertPoly
open scoped CertSnapshot

def u : ℤ := CertScaling.values.getD 0 0
def v : ℤ := CertScaling.values.getD 1 0

def mix (a b : ℤ) (s t : List ℤ) : List ℤ :=
  CertPoly.add (s.map (a * ·)) (t.map (b * ·))

theorem poly_mix (a b : ℤ) (s t : List ℤ) :
    poly (mix a b s t) =
      Polynomial.C (a:ℝ) * poly s + Polynomial.C (b:ℝ) * poly t := by
  rw [mix,poly_add,poly_scale,poly_scale]

theorem length_mix (a b : ℤ) (s t : List ℤ) :
    (mix a b s t).length = max s.length t.length := by
  rw [mix,length_add,List.length_map,List.length_map]

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option Elab.async false

def g : List ℤ := eval% (mix u v CertS.values CertT.values)
def diff : List ℤ := eval% (mix u (-v) CertS.values CertT.values)

theorem g_eq : mix u v CertS.values CertT.values = g := by decide +kernel
theorem diff_eq : mix u (-v) CertS.values CertT.values = diff := by decide +kernel

theorem length_s : CertS.values.length = 84 := by decide +kernel
theorem length_t : CertT.values.length = 85 := by decide +kernel
theorem length_g : g.length = 85 := by rw [← g_eq,length_mix,length_s,length_t]; rfl
theorem length_diff : diff.length = 85 := by rw [← diff_eq,length_mix,length_s,length_t]; rfl

theorem origin : 0 < g.getD 0 0 := by decide +kernel

end SedenionicHopf.CertMix
