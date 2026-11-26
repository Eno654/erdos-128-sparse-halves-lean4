module
public import Erdos128.Certificate7Data

@[expose] public section

namespace Erdos128

set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
theorem certShard0_c0 : checkCertRange 0 6 = true := by decide
theorem certShard0_c1 : checkCertRange 6 6 = true := by decide
theorem certShard0_c2 : checkCertRange 12 6 = true := by decide
theorem certShard0_c3 : checkCertRange 18 6 = true := by decide
theorem certShard0_c4 : checkCertRange 24 3 = true := by decide

theorem certShard0_all (k : Nat) (h1 : 0 ≤ k) (h2 : k < 27) : checkCertOne k = true := by
  have hchunk : ∀ s c, checkCertRange s c = true → ∀ j, s ≤ j → j < s + c → checkCertOne j = true := by
    intro s c hc j hj1 hj2
    unfold checkCertRange at hc
    rw [List.all_eq_true] at hc
    have hres := hc (j - s) (List.mem_range.mpr (by omega))
    have heq : s + (j - s) = j := by omega
    rw [heq] at hres
    exact hres
  by_cases hc0 : k < 6
  · exact hchunk 0 6 certShard0_c0 k (by omega) (by omega)
  ·
    by_cases hc1 : k < 12
    · exact hchunk 6 6 certShard0_c1 k (by omega) (by omega)
    ·
      by_cases hc2 : k < 18
      · exact hchunk 12 6 certShard0_c2 k (by omega) (by omega)
      ·
        by_cases hc3 : k < 24
        · exact hchunk 18 6 certShard0_c3 k (by omega) (by omega)
        ·
          exact hchunk 24 3 certShard0_c4 k (by omega) (by omega)

end Erdos128
