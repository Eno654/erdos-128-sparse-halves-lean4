module
public import Erdos128.Certificate7Data

@[expose] public section

namespace Erdos128

set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
theorem certShard3_c0 : checkCertRange 81 6 = true := by decide
theorem certShard3_c1 : checkCertRange 87 6 = true := by decide
theorem certShard3_c2 : checkCertRange 93 6 = true := by decide
theorem certShard3_c3 : checkCertRange 99 6 = true := by decide
theorem certShard3_c4 : checkCertRange 105 2 = true := by decide

theorem certShard3_all (k : Nat) (h1 : 81 ≤ k) (h2 : k < 107) : checkCertOne k = true := by
  have hchunk : ∀ s c, checkCertRange s c = true → ∀ j, s ≤ j → j < s + c → checkCertOne j = true := by
    intro s c hc j hj1 hj2
    unfold checkCertRange at hc
    rw [List.all_eq_true] at hc
    have hres := hc (j - s) (List.mem_range.mpr (by omega))
    have heq : s + (j - s) = j := by omega
    rw [heq] at hres
    exact hres
  by_cases hc0 : k < 87
  · exact hchunk 81 6 certShard3_c0 k (by omega) (by omega)
  ·
    by_cases hc1 : k < 93
    · exact hchunk 87 6 certShard3_c1 k (by omega) (by omega)
    ·
      by_cases hc2 : k < 99
      · exact hchunk 93 6 certShard3_c2 k (by omega) (by omega)
      ·
        by_cases hc3 : k < 105
        · exact hchunk 99 6 certShard3_c3 k (by omega) (by omega)
        ·
          exact hchunk 105 2 certShard3_c4 k (by omega) (by omega)

end Erdos128
