/-
# 局所代数で body が非負（論文 Theorem 4.1）

論文の設定は `A = ℝ1 ⊕ 𝔫`（`𝔫` は冪零イデアル）で、`body : A → ℝ` は実数成分への射影。
ここではもう少し一般に、

* `A` は実代数（有限次元でなくてよい）、
* `b : A →ₐ[ℝ] ℝ` は代数準同型（論文の body に当たる）、
* `b x = 0` となる `x` はすべて冪零（論文の `𝔫 = ker b` が冪零イデアルであることから従う）

と仮定し、任意の ℝ-cone `P` について `x ∈ P → 0 ≤ b x` を示す。
-/
import PositiveCones.Basic
import Mathlib.RingTheory.Nilpotent.Defs

namespace PositiveCones

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- 証明の核心（論文 Theorem 4.1 の証明そのもの）。
`u` が冪零、`α > 0` のとき、`a = -α(1 - u)` は ℝ-cone に入りえない。 -/
theorem not_mem_of_neg_body [Nontrivial A] (P : RCone A) {u : A} (hu : IsNilpotent u)
    {α : ℝ} (hα : 0 < α) (ha : -(α • (1 - u)) ∈ P) : False := by
  set t : A := 1 - u with ht
  -- f j k := (-t)^(j+1) * u^k  （論文の f_{j+1,k}）
  -- まず (-t)^(j+1) = α^{-(j+1)} a^(j+1) ∈ P
  have hpow : ∀ j : ℕ, (-t) ^ (j + 1) ∈ P := by
    intro j
    have h1 : (-(α • t)) ^ (j + 1) ∈ P := P.toPositiveCone.pow_succ_mem ha j
    have h2 : (-t) ^ (j + 1) = (α⁻¹) ^ (j + 1) • (-(α • t)) ^ (j + 1) := by
      rw [← smul_neg, smul_pow, smul_smul, ← mul_pow, inv_mul_cancel₀ hα.ne', one_pow, one_smul]
    rw [h2]
    exact P.smul_mem (pow_nonneg (inv_nonneg.2 hα.le) _) h1
  -- 漸化式 f j k + f (j+1) k = f j (k+1)
  have hrec : ∀ j k : ℕ, (-t) ^ (j + 1) * u ^ k + (-t) ^ (j + 2) * u ^ k =
      (-t) ^ (j + 1) * u ^ (k + 1) := by
    intro j k
    rw [pow_succ (-t) (j + 1), mul_assoc, ← mul_add, pow_succ' u k]
    congr 1
    rw [ht]; noncomm_ring
  -- k についての帰納法で、すべての f j k が P に入る
  have hall : ∀ k j : ℕ, (-t) ^ (j + 1) * u ^ k ∈ P := by
    intro k
    induction k with
    | zero => intro j; simpa using hpow j
    | succ k ih => intro j; rw [← hrec]; exact P.toPositiveCone.add_mem (ih j) (ih (j + 1))
  -- m を「u^m ≠ 0 となる最大の m」とする
  classical
  have hex : ∃ n, u ^ n = 0 := hu
  let n₀ := Nat.find hex
  have hn₀ : u ^ n₀ = 0 := Nat.find_spec hex
  have hn₀pos : n₀ ≠ 0 := by
    intro h
    have : u ^ n₀ = 1 := by rw [h, pow_zero]
    exact one_ne_zero (this.symm.trans hn₀)
  obtain ⟨m, hm⟩ : ∃ m, n₀ = m + 1 := Nat.exists_eq_succ_of_ne_zero hn₀pos
  have hum : u ^ m ≠ 0 := by
    have := Nat.find_min hex (show m < n₀ by omega)
    exact this
  have hum1 : u ^ (m + 1) = 0 := hm ▸ hn₀
  -- t * u^m = u^m
  have htu : t * u ^ m = u ^ m := by
    rw [ht, sub_mul, one_mul, ← pow_succ', hum1, sub_zero]
  -- f 0 m = -u^m,  f 1 m = u^m
  have hf0 : (-t) ^ (0 + 1) * u ^ m = -(u ^ m) := by
    rw [zero_add, pow_one, neg_mul, htu]
  have hf1 : (-t) ^ (1 + 1) * u ^ m = u ^ m := by
    rw [show (1 + 1 : ℕ) = 2 from rfl, neg_sq, sq, mul_assoc, htu, htu]
  have hneg : -(u ^ m) ∈ P := hf0 ▸ hall m 0
  have hpos : u ^ m ∈ P := hf1 ▸ hall m 1
  exact hum (P.toPositiveCone.pointed hpos hneg)

/-- **論文 Theorem 4.1**: `b : A → ℝ` を代数準同型で、その核の元がすべて冪零とする。
このとき任意の ℝ-cone `P` の元 `x` について `b(x) ≥ 0`。 -/
theorem body_nonneg [Nontrivial A] (P : RCone A) (b : A →ₐ[ℝ] ℝ)
    (hnil : ∀ x, b x = 0 → IsNilpotent x) {x : A} (hx : x ∈ P) : 0 ≤ b x := by
  by_contra hneg
  push Not at hneg
  set α : ℝ := -b x with hα
  have hαpos : 0 < α := by rw [hα]; linarith
  -- u' = x - b(x)·1 は核に入るので冪零
  set u' : A := x - b x • (1 : A) with hu'
  have hbu' : b u' = 0 := by simp [hu', map_sub, map_smul, smul_eq_mul]
  obtain ⟨n, hn⟩ := hnil u' hbu'
  -- u = α⁻¹ u' も冪零
  have hu : IsNilpotent (α⁻¹ • u') := ⟨n, by rw [smul_pow, hn, smul_zero]⟩
  have hxeq : -(α • (1 - α⁻¹ • u')) = x := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hαpos.ne', one_smul, hu', hα]
    simp only [neg_smul]
    abel
  exact not_mem_of_neg_body P hu hαpos (hxeq.symm ▸ hx)

/-- 言い換え: `x ≤ y`（すなわち `y - x ∈ P`）なら `b(x) ≤ b(y)`。body は単調。 -/
theorem body_monotone [Nontrivial A] (P : RCone A) (b : A →ₐ[ℝ] ℝ)
    (hnil : ∀ x, b x = 0 → IsNilpotent x) {x y : A} (hxy : y - x ∈ P) : b x ≤ b y := by
  have := body_nonneg P b hnil hxy
  rw [map_sub] at this
  linarith

end PositiveCones
