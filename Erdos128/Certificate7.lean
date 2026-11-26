module
public import Erdos128.Certificate7Data
public import Erdos128.CertCheck0
public import Erdos128.CertCheck1
public import Erdos128.CertCheck2
public import Erdos128.CertCheck3

@[expose] public section

namespace Erdos128

/-- **Exact Rational Flag Algebra Certificate Verification (all 107 canonical graphs in `M_7`):**
    For every `i : Fin 107`, `(evalCertG (canonG7 i.val)).1 + CERT_MARGIN_NAT ≤ (evalCertG (canonG7 i.val)).2`!
    Verified 100% by pure kernel `decide` (zero `native_decide`, zero floating point). -/
theorem checkCert_all : ∀ i : Fin 107, checkCertOne i.val = true := by
  intro ⟨i, hi⟩
  by_cases h0 : i < 27
  · exact certShard0_all i (by omega) h0
  · by_cases h1 : i < 54
    · exact certShard1_all i (by omega) h1
    · by_cases h2 : i < 81
      · exact certShard2_all i (by omega) h2
      · exact certShard3_all i (by omega) hi

end Erdos128
