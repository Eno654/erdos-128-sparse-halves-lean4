module
public import Erdos128.Certificate7Data

@[expose] public section

namespace Erdos128

set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
theorem certShard1_c0 : checkCertRange 27 6 = true := by decide
theorem certShard1_c1 : checkCertRange 33 6 = true := by decide
theorem certShard1_c2 : checkCertRange 39 6 = true := by decide
theorem certShard1_c3 : checkCertRange 45 6 = true := by decide
theorem certShard1_c4 : checkCertRange 51 3 = true := by decide

theorem certShard1_all (k : Nat) (h1 : 27 ≤ k) (h2 : k < 54) : checkCertOne k = true := by
  have hchunk : ∀ s c, checkCertRange s c = true → ∀ j, s ≤ j → j < s + c → checkCertOne j = true := by
    intro s c hc j hj1 hj2
    unfold checkCertRange at hc
    rw [List.all_eq_true] at hc
    have hres := hc (j - s) (List.mem_range.mpr (by omega))
    have heq : s + (j - s) = j := by omega
    rw [heq] at hres
    exact hres
  by_cases hc0 : k < 33
  · exact hchunk 27 6 certShard1_c0 k (by omega) (by omega)
  ·
    by_cases hc1 : k < 39
    · exact hchunk 33 6 certShard1_c1 k (by omega) (by omega)
    ·
      by_cases hc2 : k < 45
      · exact hchunk 39 6 certShard1_c2 k (by omega) (by omega)
      ·
        by_cases hc3 : k < 51
        · exact hchunk 45 6 certShard1_c3 k (by omega) (by omega)
        ·
          exact hchunk 51 3 certShard1_c4 k (by omega) (by omega)

end Erdos128
