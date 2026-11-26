module

public section

namespace Erdos128

/--
**Erdős Problem #128 (Sparse Halves in Triangle-Free Graphs): Improved Unconditional Upper Bound.**

Every finite simple triangle-free graph `G` on `n` vertices contains a subset `S` of
`⌊n / 2⌋` (`n / 2`) vertices spanning at most `(261 / 10000) * n^2 = 0.0261 * n^2`
undirected edges — strictly improving Alexander Razborov's unconditional upper bound of
`(27 / 1024) * n^2 ≈ 0.0263671875 * n^2` (2022).

Because `adj` is irreflexive and symmetric, the fold over ordered adjacent pairs `(u, v)`
with `S u = true`, `S v = true`, and `adj u v = true` equals twice the number of undirected
edges induced by `S`, so `10000 * |E(G[S])| ≤ 261 * n^2` is equivalent to
`10000 * (# ordered adjacent pairs in S) ≤ 522 * n * n`.
-/
theorem erdos_128_sparse_half_261_10000
    (n : Nat)
    (adj : Fin n → Fin n → Bool)
    (h_irrefl : ∀ v : Fin n, adj v v = false)
    (h_symm : ∀ u v : Fin n, adj u v = adj v u)
    (h_tf : ∀ u v w : Fin n, adj u v = true → adj v w = true → adj u w = false) :
    ∃ S : Fin n → Bool,
      (List.finRange n).countP (fun v => S v) = n / 2 ∧
      10000 * ((List.finRange n).foldl (fun acc u =>
        if S u then
          acc + (List.finRange n).countP (fun v => S v && adj u v)
        else acc) 0) ≤ 522 * n * n := by
  sorry

end Erdos128
