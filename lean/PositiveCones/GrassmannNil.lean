/-
# Grassmann 代数の冪零指数（論文 Lemma 2.3 の前半）

`Λ_n = ExteriorAlgebra ℝ (Fin n → ℝ)` の極大イデアル `𝔪`（body が 0 の元）の任意の元 `x` は
`x^{⌈n/2⌉+1} = 0` を満たす。

証明の流れ（論文どおり）:
1. 斉次元の超可換性: `a ∈ Λ^i`, `b ∈ Λ^j` なら `ab = (-1)^{ij} ba`。
2. フィルトレーション `F_d = ⨁_{k ≥ d} Λ^k` を導入し、`F_a F_b ⊆ F_{a+b}`, `d > n` なら `F_d = 0`。
3. `x` を次数分解し、奇数次部分 `o ∈ F_1` と偶数次部分 `e ∈ F_2` に分ける（`x ∈ 𝔪` より 0 次成分は 0）。
4. 1. より `oe = eo`, `o² = 0`。二項公式から `x^{k+1} = e^{k+1} + (k+1) o e^k ∈ F_{2k+1}`。
5. `k = ⌈n/2⌉` のとき `2k + 1 > n` なので `x^{k+1} = 0`。
-/
import PositiveCones.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorPower.Basis

namespace PositiveCones



open ExteriorAlgebra

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

local notation "Λ" => ExteriorAlgebra ℝ M

/-- ステップ 1: 斉次元の超可換性 `ab = (-1)^{ij} ba`。 -/
theorem homog_anticomm {i j : ℕ} {a b : Λ} (ha : a ∈ ⋀[ℝ]^i M) (hb : b ∈ ⋀[ℝ]^j M) :
    a * b = ((-1 : ℤˣ) ^ (j * i)) • (b * a) := by
  rw [← ιMulti_span_fixedDegree] at ha hb
  refine Submodule.span_induction₂ (p := fun x y _ _ ↦
    x * y = ((-1 : ℤˣ) ^ (j * i)) • (y * x)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha hb
  · rintro x y ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ιMulti_mul_ιMulti_anticomm ℝ u v
  all_goals (try simp +contextual [add_mul, mul_add, smul_add])
  all_goals (intro r x y _ _ _; exact smul_comm _ _ _)

variable (M) in
/-- フィルトレーション `F_d = ⨆_{k ≥ d} Λ^k`。 -/
def filt (d : ℕ) : Submodule ℝ Λ :=
  ⨆ k : {k : ℕ // d ≤ k}, ⋀[ℝ]^(k : ℕ) M

theorem mem_filt {d k : ℕ} (h : d ≤ k) {a : Λ} (ha : a ∈ ⋀[ℝ]^k M) : a ∈ filt M d :=
  Submodule.mem_iSup_of_mem (⟨k, h⟩ : {k : ℕ // d ≤ k}) ha

theorem filt_mul {d₁ d₂ : ℕ} {a b : Λ} (ha : a ∈ filt M d₁) (hb : b ∈ filt M d₂) :
    a * b ∈ filt M (d₁ + d₂) := by
  refine Submodule.iSup_induction _ (motive := fun a => a * b ∈ filt M (d₁ + d₂)) ha
    ?_ (by simp) (fun a₁ a₂ h₁ h₂ => by rw [add_mul]; exact Submodule.add_mem _ h₁ h₂)
  intro k a ha
  refine Submodule.iSup_induction _ (motive := fun b => a * b ∈ filt M (d₁ + d₂)) hb
    ?_ (by simp) (fun b₁ b₂ h₁ h₂ => by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)
  intro l b hb
  have : a * b ∈ ⋀[ℝ]^((k : ℕ) + l) M := by
    rw [exteriorPower, pow_add]; exact Submodule.mul_mem_mul ha hb
  exact mem_filt (by have := k.2; have := l.2; omega) this

theorem filt_antitone {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) {a : Λ} (ha : a ∈ filt M d₂) :
    a ∈ filt M d₁ := by
  exact Submodule.iSup_induction _ (motive := fun a => a ∈ filt M d₁) ha
    (fun k a ha => mem_filt (le_trans h k.2) ha) (by simp)
    (fun a₁ a₂ h₁ h₂ => Submodule.add_mem _ h₁ h₂)

theorem one_mem_filt_zero : (1 : Λ) ∈ filt M 0 :=
  mem_filt (le_refl 0) (by rw [exteriorPower, pow_zero]; exact Submodule.one_le.1 le_rfl)

theorem filt_pow {e : Λ} (he : e ∈ filt M 2) (k : ℕ) : e ^ k ∈ filt M (2 * k) := by
  induction k with
  | zero => simpa using one_mem_filt_zero
  | succ k ih => rw [pow_succ, show 2 * (k + 1) = 2 * k + 2 by ring]; exact filt_mul ih he

/-- 次元 `n` の空間では `k > n` 次の外冪は `0`。 -/
theorem exteriorPower_eq_bot (n : ℕ) {k : ℕ} (hk : n < k) :
    ⋀[ℝ]^k (Fin n → ℝ) = ⊥ := by
  rw [← Submodule.finrank_eq_zero, exteriorPower.finrank_eq (R := ℝ) (Fin n → ℝ),
    Module.finrank_fin_fun]
  exact Nat.choose_eq_zero_of_lt hk

theorem filt_eq_bot (n : ℕ) {d : ℕ} (hd : n < d) : filt (Fin n → ℝ) d = ⊥ := by
  rw [filt, iSup_eq_bot]
  intro k
  exact exteriorPower_eq_bot n (lt_of_lt_of_le hd k.2)

/-- `k ≥ 1` 次の元の body は `0`。 -/
theorem algebraMapInv_homog {k : ℕ} (hk : 1 ≤ k) {a : Λ} (ha : a ∈ ⋀[ℝ]^k M) :
    algebraMapInv a = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [exteriorPower, pow_succ'] at ha
  refine Submodule.mul_induction_on (C := fun a => algebraMapInv a = 0) ha ?_
    (fun x y hx hy => by simp only [map_add, hx, hy, add_zero])
  rintro m ⟨v, rfl⟩ b _
  simp [algebraMapInv]

/-- 0 次の元はスカラー。 -/
theorem homog_zero {a : Λ} (ha : a ∈ ⋀[ℝ]^0 M) :
    a = algebraMap ℝ Λ (algebraMapInv a) := by
  rw [exteriorPower, pow_zero, Submodule.mem_one] at ha
  obtain ⟨r, rfl⟩ := ha
  simp

end PositiveCones
