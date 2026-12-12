import SedenionicHopf.CertParity
import SedenionicHopf.CertProductS

/-!
# Vanishing of the odd Laguerre coefficients of the S product

The blocks cover all indices of this parity below 168.
-/

namespace SedenionicHopf.CertParityS

open CertParity CertProductS

set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
set_option Elab.async false

private theorem e0 : check expanded 1 0 4 = true := by decide +kernel
private theorem e4 : check expanded 1 4 4 = true := by decide +kernel
private theorem e8 : check expanded 1 8 4 = true := by decide +kernel
private theorem e12 : check expanded 1 12 4 = true := by decide +kernel
private theorem e16 : check expanded 1 16 4 = true := by decide +kernel
private theorem e20 : check expanded 1 20 4 = true := by decide +kernel
private theorem e24 : check expanded 1 24 4 = true := by decide +kernel
private theorem e28 : check expanded 1 28 4 = true := by decide +kernel
private theorem e32 : check expanded 1 32 4 = true := by decide +kernel
private theorem e36 : check expanded 1 36 4 = true := by decide +kernel
private theorem e40 : check expanded 1 40 4 = true := by decide +kernel
private theorem e44 : check expanded 1 44 4 = true := by decide +kernel
private theorem e48 : check expanded 1 48 4 = true := by decide +kernel
private theorem e52 : check expanded 1 52 4 = true := by decide +kernel
private theorem e56 : check expanded 1 56 4 = true := by decide +kernel
private theorem e60 : check expanded 1 60 4 = true := by decide +kernel
private theorem e64 : check expanded 1 64 4 = true := by decide +kernel
private theorem e68 : check expanded 1 68 4 = true := by decide +kernel
private theorem e72 : check expanded 1 72 4 = true := by decide +kernel
private theorem e76 : check expanded 1 76 4 = true := by decide +kernel
private theorem e80 : check expanded 1 80 4 = true := by decide +kernel

theorem checked : check (CertFactors.product CertS.values) 1 0 84 = true := by
  rw [exact_product]
  have h0 := CertParity.join (CertParity.join e0 e4) e8
  have h12 := CertParity.join (CertParity.join e12 e16) e20
  have h24 := CertParity.join (CertParity.join e24 e28) e32
  have h36 := CertParity.join (CertParity.join e36 e40) e44
  have h48 := CertParity.join (CertParity.join e48 e52) e56
  have h60 := CertParity.join (CertParity.join e60 e64) e68
  have h72 := CertParity.join (CertParity.join e72 e76) e80
  exact CertParity.join (CertParity.join (CertParity.join h0 h12) (CertParity.join h24 h36))
    (CertParity.join (CertParity.join h48 h60) h72)

end SedenionicHopf.CertParityS
