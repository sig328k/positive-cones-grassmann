/-
# ℂ と ℍ の ℝ-cone は自明（論文 Lemma 6.1）

論文の証明は「偏角が 2π の無理数倍なら e^{ikφ} が単位円で稠密」と「凸錐の閉包と分離超平面」
を使っている。ここでは形式化しやすい、次の別証明を使う。

1. `z` が `z² = 2a z - N`（`a, N` は実数, `N ≥ 0`）を満たし `a ≤ 0` なら、
   `z³ + N z + (-2a) z² = 0` は正の元の和なので、sum-zero 補題から `z³ = 0`。
   ℂ でも ℍ でも `z² = 2 Re(z) z - |z|²` が成り立つので、**実部が `≤ 0` の非零元は正になれない**。
2. `z` が実数でなければ、適当なべき `z^n` の実部が `≤ 0` になる
   （偏角 `φ ≠ 0` に対し `n|φ| ∈ [π/2, 3π/2]` となる `n` をとる）。
   `z^n ∈ P` なので 1. に矛盾。
3. 四元数 `z` については、`z^n = p_n z + q_n` の係数 `p_n, q_n` が `Re z` と `|z|²` だけで
   決まることを使い、同じ `Re z`, `|z|²` をもつ複素数 `ζ` に帰着する。
-/
import PositiveCones.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Algebra.Quaternion

namespace PositiveCones

open Complex

section General

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- ステップ 1: `w ∈ P` が `w² = 2a w - N` を満たし、`a ≤ 0`, `N ≥ 0` なら `w³ = 0`。 -/
theorem cube_eq_zero_of_quadratic (P : RCone A) {w : A} (hw : w ∈ P) {a N : ℝ}
    (hq : w ^ 2 = (2 * a) • w - N • (1 : A)) (ha : a ≤ 0) (hN : 0 ≤ N) : w ^ 3 = 0 := by
  have hid : (w ^ 3 + N • w) + (-2 * a) • w ^ 2 = 0 := by
    have h3 : w ^ 3 = w * w ^ 2 := by rw [pow_succ']
    rw [h3, hq, mul_sub, mul_smul_comm, mul_smul_comm, mul_one, ← sq, hq]
    simp only [smul_sub, smul_smul, neg_mul, neg_smul]
    module
  have h1 : w ^ 3 ∈ P := P.toPositiveCone.pow_succ_mem hw 2
  have h2 : N • w ∈ P := P.smul_mem hN hw
  have h3 : (-2 * a) • w ^ 2 ∈ P := P.smul_mem (by linarith) (P.toPositiveCone.pow_succ_mem hw 1)
  have := (P.toPositiveCone.eq_zero_of_add_eq_zero (P.toPositiveCone.add_mem h1 h2) h3 hid).1
  exact (P.toPositiveCone.eq_zero_of_add_eq_zero h1 h2 this).1

/-- `w² = 2a w - N` のときの `w^n = p_n w + q_n` の係数（漸化式で定義）。 -/
def quadCoeff (a N : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | n + 1 => (2 * a * (quadCoeff a N n).1 + (quadCoeff a N n).2, -N * (quadCoeff a N n).1)

theorem pow_eq_quadCoeff {w : A} {a N : ℝ} (hq : w ^ 2 = (2 * a) • w - N • (1 : A)) (n : ℕ) :
    w ^ n = (quadCoeff a N n).1 • w + (quadCoeff a N n).2 • (1 : A) := by
  induction n with
  | zero => simp [quadCoeff]
  | succ n ih =>
    rw [pow_succ', ih, mul_add, mul_smul_comm, mul_smul_comm, mul_one, ← sq, hq]
    simp only [quadCoeff, smul_sub, smul_smul, add_smul]
    module

end General

/-! ## 複素数 -/

theorem complex_sq (z : ℂ) : z ^ 2 = (2 * z.re) • z - (normSq z) • (1 : ℂ) := by
  apply Complex.ext <;> simp [sq, normSq_apply, Complex.real_smul] <;> ring

/-- 実部が `≤ 0` の非零複素数は ℝ-cone に入らない。 -/
theorem complex_re_pos (P : RCone ℂ) {z : ℂ} (hz : z ∈ P) (h0 : z ≠ 0) : 0 < z.re := by
  by_contra h
  push Not at h
  have := cube_eq_zero_of_quadratic P hz (complex_sq z) h (normSq_nonneg z)
  exact h0 (pow_eq_zero_iff (by norm_num) |>.1 this)

/-- 極形式: `Re(z^n) = |z|^n cos(n arg z)`。 -/
theorem re_pow_eq (z : ℂ) (n : ℕ) : (z ^ n).re = ‖z‖ ^ n * Real.cos (n * arg z) := by
  conv_lhs => rw [← norm_mul_cos_add_sin_mul_I z]
  rw [mul_pow, cos_add_sin_mul_I_pow, ← ofReal_pow, ← ofReal_natCast, ← ofReal_mul,
    ← ofReal_cos, ← ofReal_sin, re_ofReal_mul]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im]
  ring

/-- ステップ 2: 実数でない複素数には、実部が `≤ 0` になるべき `z^n`（`n ≥ 1`）がある。 -/
theorem exists_pow_re_nonpos {z : ℂ} (him : z.im ≠ 0) : ∃ n : ℕ, 1 ≤ n ∧ (z ^ n).re ≤ 0 := by
  set φ := arg z
  have hφ0 : φ ≠ 0 := fun h => him (arg_eq_zero_iff.1 h).2
  have hφpos : 0 < |φ| := abs_pos.2 hφ0
  have hφle : |φ| ≤ Real.pi := abs_arg_le_pi z
  set n := ⌈(Real.pi / 2) / |φ|⌉₊ with hn
  have hq : 0 < (Real.pi / 2) / |φ| := div_pos (by positivity) hφpos
  refine ⟨n, Nat.one_le_iff_ne_zero.2 (by positivity), ?_⟩
  rw [re_pow_eq]
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  have hcos : Real.cos (n * φ) = Real.cos (n * |φ|) := by
    rcases abs_choice φ with h | h <;> rw [h]
    rw [mul_neg, Real.cos_neg]
  rw [hcos]
  have h1 : (Real.pi / 2) / |φ| ≤ n := Nat.le_ceil _
  have h2 : (n : ℝ) < (Real.pi / 2) / |φ| + 1 := Nat.ceil_lt_add_one hq.le
  apply Real.cos_nonpos_of_pi_div_two_le_of_le
  · calc Real.pi / 2 = (Real.pi / 2) / |φ| * |φ| := by field_simp
      _ ≤ n * |φ| := by gcongr
  · calc (n : ℝ) * |φ| ≤ ((Real.pi / 2) / |φ| + 1) * |φ| := by gcongr
      _ = Real.pi / 2 + |φ| := by field_simp
      _ ≤ Real.pi + Real.pi / 2 := by linarith

/-- **論文 Lemma 6.1（ℂ の場合）**: ℂ の任意の ℝ-cone は `ℝ≥0 · 1` に含まれる。 -/
theorem complex_rcone_trivial (P : RCone ℂ) {z : ℂ} (hz : z ∈ P) :
    ∃ r : ℝ, 0 ≤ r ∧ z = r := by
  by_cases h0 : z = 0
  · exact ⟨0, le_rfl, by simp [h0]⟩
  by_cases him : z.im = 0
  · refine ⟨z.re, (complex_re_pos P hz h0).le, ?_⟩
    apply Complex.ext <;> simp [him]
  · exfalso
    obtain ⟨n, hn, hre⟩ := exists_pow_re_nonpos him
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hmem : z ^ (k + 1) ∈ P := P.toPositiveCone.pow_succ_mem hz k
    have hne : z ^ (k + 1) ≠ 0 := pow_ne_zero _ h0
    exact absurd (complex_re_pos P hmem hne) (not_lt.2 hre)

/-! ## 四元数 -/

theorem quaternion_sq (z : Quaternion ℝ) :
    z ^ 2 = (2 * z.re) • z - (Quaternion.normSq z) • (1 : Quaternion ℝ) := by
  ext <;> simp [sq, Quaternion.normSq_def'] <;> ring

/-- 実部が `≤ 0` の非零四元数は ℝ-cone に入らない。 -/
theorem quaternion_re_pos (P : RCone (Quaternion ℝ)) {z : Quaternion ℝ} (hz : z ∈ P) (h0 : z ≠ 0) :
    0 < z.re := by
  by_contra h
  push Not at h
  have := cube_eq_zero_of_quadratic P hz (quaternion_sq z) h (Quaternion.normSq_nonneg)
  exact h0 (pow_eq_zero_iff (by norm_num) |>.1 this)

/-- **論文 Lemma 6.1（ℍ の場合）**: ℍ の任意の ℝ-cone は `ℝ≥0 · 1` に含まれる。 -/
theorem quaternion_rcone_trivial (P : RCone (Quaternion ℝ)) {z : Quaternion ℝ} (hz : z ∈ P) :
    ∃ r : ℝ, 0 ≤ r ∧ z = r := by
  by_cases h0 : z = 0
  · exact ⟨0, le_rfl, by simp [h0]⟩
  set s : ℝ := z.imI ^ 2 + z.imJ ^ 2 + z.imK ^ 2 with hs
  by_cases him : s = 0
  · have hI : z.imI = 0 := by nlinarith [sq_nonneg z.imI, sq_nonneg z.imJ, sq_nonneg z.imK]
    have hJ : z.imJ = 0 := by nlinarith [sq_nonneg z.imI, sq_nonneg z.imJ, sq_nonneg z.imK]
    have hK : z.imK = 0 := by nlinarith [sq_nonneg z.imI, sq_nonneg z.imJ, sq_nonneg z.imK]
    refine ⟨z.re, (quaternion_re_pos P hz h0).le, ?_⟩
    ext <;> simp [hI, hJ, hK]
  · exfalso
    have hspos : 0 < s := lt_of_le_of_ne (by positivity) (Ne.symm him)
    -- 同じ実部と同じノルムをもつ複素数 ζ
    let ζ : ℂ := ⟨z.re, Real.sqrt s⟩
    have hζim : ζ.im ≠ 0 := (Real.sqrt_pos.2 hspos).ne'
    have hnorm : normSq ζ = Quaternion.normSq z := by
      simp only [normSq_apply, ζ, Quaternion.normSq_def']
      rw [← sq, ← sq, Real.sq_sqrt hspos.le, hs]; ring
    obtain ⟨n, hn, hre⟩ := exists_pow_re_nonpos hζim
    -- Re(z^n) = Re(ζ^n)
    have hzq := pow_eq_quadCoeff (quaternion_sq z) n
    have hζq := pow_eq_quadCoeff (complex_sq ζ) n
    have hζre : ζ.re = z.re := rfl
    rw [hnorm, hζre] at hζq
    have hreeq : (z ^ n).re = (ζ ^ n).re := by
      rw [hzq, hζq]
      simp [Complex.real_smul, hζre]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hmem : z ^ (k + 1) ∈ P := P.toPositiveCone.pow_succ_mem hz k
    have hne : z ^ (k + 1) ≠ 0 := pow_ne_zero _ h0
    have := quaternion_re_pos P hmem hne
    rw [hreeq] at this
    exact absurd this (not_lt.2 hre)

end PositiveCones
