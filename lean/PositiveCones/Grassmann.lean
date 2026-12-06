/-
# Grassmann 代数 `Λ_n`（論文 Lemma 2.3, Theorem 5.1 = 定理 B(i)）

`Λ_n` は Mathlib の `ExteriorAlgebra ℝ (Fin n → ℝ)` で表す。極大イデアル `𝔪` は
body 写像 `ExteriorAlgebra.algebraMapInv : Λ_n → ℝ` の核。

* `grassmann_nil_index` : 論文 Lemma 2.3 の主張 `x ∈ 𝔪 ⇒ x^{⌈n/2⌉+1} = 0`。
  （超可換性などの部品は `GrassmannNil.lean`。）
* `grassmann_upper` : **定理 B(i)**（論文 Theorem 5.1）。`grassmann_nil_index` と定理 A から従う。
-/
import PositiveCones.NagataHigman
import PositiveCones.GrassmannNil

namespace PositiveCones


/-- 実 Grassmann 代数 `Λ_n`。 -/
abbrev Grassmann (n : ℕ) := ExteriorAlgebra ℝ (Fin n → ℝ)

/-- 極大イデアル `𝔪`（body が 0 の元全体）。加法について閉じた部分集合として扱う。 -/
def maxIdeal (n : ℕ) : AddSubmonoid (Grassmann n) :=
  (RingHom.ker (ExteriorAlgebra.algebraMapInv (R := ℝ) (M := Fin n → ℝ))).toAddSubmonoid

/-- `N(n) = ⌈n/2⌉ + 1`（自然数では `(n+1)/2 + 1`）。 -/
def nilBound (n : ℕ) : ℕ := (n + 1) / 2 + 1

/-- **論文 Lemma 2.3（前半）**: `x ∈ 𝔪` なら `x^{N(n)} = 0`（`N(n) = ⌈n/2⌉ + 1`）。
証明の部品は `GrassmannNil.lean` にある。 -/
theorem grassmann_nil_index (n : ℕ) {x : Grassmann n} (hx : x ∈ maxIdeal n) :
    x ^ nilBound n = 0 := by
  classical
  let 𝒜 : ℕ → Submodule ℝ (Grassmann n) := fun i => ⋀[ℝ]^i (Fin n → ℝ)
  -- x の k 次成分
  let c : ℕ → Grassmann n := fun k => (DirectSum.decompose 𝒜 x k : Grassmann n)
  have hc : ∀ k, c k ∈ ⋀[ℝ]^k (Fin n → ℝ) := fun k => (DirectSum.decompose 𝒜 x k).2
  have hcz : ∀ k, n < k → c k = 0 := by
    intro k hk
    have := hc k
    rw [exteriorPower_eq_bot n hk] at this
    exact (Submodule.mem_bot ℝ).1 this
  -- x = ∑_{k ≤ n} c_k
  have hsum : x = ∑ k ∈ Finset.range (n + 1), c k := by
    conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 x]
    apply Finset.sum_subset
    · intro k hk
      rw [Finset.mem_range]
      by_contra h
      apply DFinsupp.mem_support_iff.1 hk
      exact Subtype.ext (hcz k (by omega))
    · intro k _ hk
      have := DFinsupp.notMem_support_iff.1 hk
      simp only [c, this, ZeroMemClass.coe_zero]
  -- 0 次成分は body なので 0
  have hc0 : c 0 = 0 := by
    have h1 := homog_zero (hc 0)
    have hx0 : ExteriorAlgebra.algebraMapInv x = 0 := RingHom.mem_ker.1 hx
    have h2 : ExteriorAlgebra.algebraMapInv x = ExteriorAlgebra.algebraMapInv (c 0) := by
      rw [hsum, map_sum, Finset.sum_eq_single 0]
      · intro k _ hk; exact algebraMapInv_homog (by omega) (hc k)
      · simp
    rw [h1, ← h2, hx0, map_zero]
  -- 奇数次部分 o と偶数次部分 e
  set o := ∑ k ∈ (Finset.range (n + 1)).filter Odd, c k with ho_def
  set e := ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ Odd k), c k with he_def
  have hxoe : x = o + e := by rw [hsum, Finset.sum_filter_add_sum_filter_not]
  have ho : o ∈ filt (Fin n → ℝ) 1 := by
    refine Submodule.sum_mem _ fun k hk => ?_
    have hodd := (Finset.mem_filter.1 hk).2
    exact mem_filt (by obtain ⟨m, rfl⟩ := hodd; omega) (hc k)
  have he : e ∈ filt (Fin n → ℝ) 2 := by
    refine Submodule.sum_mem _ fun k hk => ?_
    have hev : Even k := Nat.not_odd_iff_even.1 (Finset.mem_filter.1 hk).2
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · rw [hc0]; exact Submodule.zero_mem _
    · exact mem_filt (by obtain ⟨m, rfl⟩ := hev; omega) (hc k)
  -- 超可換性から oe = eo
  have hcomm : o * e = e * o := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    have hev : Even a := Nat.not_odd_iff_even.1 (Finset.mem_filter.1 ha).2
    rw [homog_anticomm (hc b) (hc a), (hev.mul_right b).neg_one_pow, one_smul]
  -- 超可換性から o² = 0
  have hsq : o * o = 0 := by
    have hneg : o * o = -(o * o) := by
      conv_lhs => rw [Finset.sum_mul_sum]
      conv_rhs => rw [Finset.sum_mul_sum, Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hoa : Odd a := (Finset.mem_filter.1 ha).2
      have hob : Odd b := (Finset.mem_filter.1 hb).2
      rw [homog_anticomm (hc a) (hc b), (hob.mul hoa).neg_one_pow, Units.neg_smul, one_smul]
    have h2 : (2 : ℝ) • (o * o) = 0 := by
      rw [two_smul]; nth_rewrite 2 [hneg]; exact add_neg_cancel _
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  -- 二項公式と F_d = 0 (d > n)
  have key : nilBound n = (n + 1) / 2 + 1 := rfl
  have h1 : e ^ ((n + 1) / 2 + 1) = 0 := by
    have := filt_pow he ((n + 1) / 2 + 1)
    rw [filt_eq_bot n (by omega)] at this
    exact (Submodule.mem_bot ℝ).1 this
  have h2 : o * e ^ ((n + 1) / 2) = 0 := by
    have := filt_mul ho (filt_pow he ((n + 1) / 2))
    rw [filt_eq_bot n (by omega)] at this
    exact (Submodule.mem_bot ℝ).1 this
  rw [hxoe, key, pow_add_of_sq_zero hcomm hsq, h1, h2, smul_zero, add_zero]

/-- **定理 B(i)（論文 Theorem 5.1）**: `Λ_n` の任意の正錐 `P` について、`P ∩ 𝔪` の元の
`N(n) = ⌈n/2⌉ + 1` 個の積（どんな順番でも）は `0`。 -/
theorem grassmann_upper (n : ℕ) (P : PositiveCone (Grassmann n))
    (x : Fin (nilBound n) → Grassmann n) (hP : ∀ i, x i ∈ P) (hm : ∀ i, x i ∈ maxIdeal n)
    (σ : Equiv.Perm (Fin (nilBound n))) : word x σ = 0 :=
  positive_nagata_higman P (maxIdeal n) (fun _ hy => grassmann_nil_index n hy) x hP hm σ

end PositiveCones
