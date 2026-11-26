module
public import Erdos128.Certificate7Data

@[expose] public section

namespace Erdos128

set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
theorem certShard2_c0 : checkCertRange 54 6 = true := by decide
theorem certShard2_c1 : checkCertRange 60 6 = true := by decide
theorem certShard2_c2 : checkCertRange 66 6 = true := by decide
theorem certShard2_c3 : checkCertRange 72 6 = true := by decide
theorem certShard2_c4 : checkCertRange 78 3 = true := by decide

theorem certShard2_all (k : Nat) (h1 : 54 ≤ k) (h2 : k < 81) : checkCertOne k = true := by
  have hchunk : ∀ s c, checkCertRange s c = true → ∀ j, s ≤ j → j < s + c → checkCertOne j = true := by
    intro s c hc j hj1 hj2
    unfold checkCertRange at hc
    rw [List.all_eq_true] at hc
    have hres := hc (j - s) (List.mem_range.mpr (by omega))
    have heq : s + (j - s) = j := by omega
    rw [heq] at hres
    exact hres
  by_cases hc0 : k < 60
  · exact hchunk 54 6 certShard2_c0 k (by omega) (by omega)
  ·
    by_cases hc1 : k < 66
    · exact hchunk 60 6 certShard2_c1 k (by omega) (by omega)
    ·
      by_cases hc2 : k < 72
      · exact hchunk 66 6 certShard2_c2 k (by omega) (by omega)
      ·
        by_cases hc3 : k < 78
        · exact hchunk 72 6 certShard2_c3 k (by omega) (by omega)
        ·
          exact hchunk 78 3 certShard2_c4 k (by omega) (by omega)

end Erdos128
