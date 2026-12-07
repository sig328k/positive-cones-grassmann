/-
# `n = 2` の凸部分半群 `K` の分類（`open_problems/solutions.md` 定理 3 の形式化できた部分）

`Λ_2` で、`K ⊆ 𝔪` が凸で `K ∘ K ⊆ K`（`x ∘ y = x + y + xy`）を満たすとする。

* `plane_circ_iff` : `K` が平面 `ℝv ⊕ ℝθ₁θ₂` に含まれるなら、`K ∘ K ⊆ K ⇔ K + K ⊆ K`
  （平面上では積が `0`）。定理 3 の (A) の「逆」。
* `heisenberg_fiber` : **Heisenberg 型のずれ**。`x, y ∈ K` の線形部分が平行でない（`xy ≠ 0`）なら、
  `x ∘ y` の上のファイバーは直線全体: すべての `h ∈ ℝ` で `x ∘ y + h θ₁θ₂ ∈ K`。
  定理 3 の証明 (ii) の中心部分。
* `classification_dichotomy` : `K` は (A) 平面型（ある `v` で `K ⊆ ℝv ⊕ ℝθ₁θ₂` かつ `K + K ⊆ K`）か、
  (B) 線形部分が平行でない `x, y ∈ K` をもち、`x ∘ y` の上のファイバーが直線全体、のどちらか。

（定理 3 の (B) の完全な記述、つまり `π(K)` の内部全体の上でファイバーが直線全体であることと
境界の条件は、平面の凸集合の位相的な議論を要するので紙の上の証明のままにしてある。）
-/
import PositiveCones.MaxK2

namespace PositiveCones

open ExteriorAlgebra

local notation "Λ2" => Grassmann 2
local notation "bd" => (ExteriorAlgebra.algebraMapInv : Grassmann 2 →ₐ[ℝ] ℝ)

variable {K : Set Λ2}

/-- 平面上では `K ∘ K ⊆ K` と `K + K ⊆ K` は同値。 -/
theorem plane_circ_iff (v : Fin 2 → ℝ) (hK : K ⊆ plane v) :
    (∀ x ∈ K, ∀ y ∈ K, x + y + x * y ∈ K) ↔ (∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) := by
  have hmul : ∀ x ∈ K, ∀ y ∈ K, x * y = 0 := by
    intro x hx y hy
    obtain ⟨_, s, hs⟩ := hK hx
    obtain ⟨_, t, ht⟩ := hK hy
    rw [mul_of_lin hs ht]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show s * v 0 * (t * v 1) - s * v 1 * (t * v 0) = 0 by ring, zero_smul]
  constructor
  · intro h x hx y hy
    have := h x hx y hy
    rwa [hmul x hx y hy, add_zero] at this
  · intro h x hx y hy
    rw [hmul x hx y hy, add_zero]
    exact h x hx y hy

section

variable (hker : ∀ k ∈ K, bd k = 0)
  (hconv : ∀ x ∈ K, ∀ y ∈ K, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t = 1 → s • x + t • y ∈ K)
  (hcirc : ∀ x ∈ K, ∀ y ∈ K, x + y + x * y ∈ K)
include hker hconv hcirc

/-- **Heisenberg 型のずれ**: 線形部分が平行でない `x, y ∈ K` について、`x ∘ y` の上のファイバーは
直線全体。 -/
theorem heisenberg_fiber {x y : Λ2} (hx : x ∈ K) (hy : y ∈ K) (hxy : x * y ≠ 0) (h : ℝ) :
    x + y + x * y + h • θ12 ∈ K := by
  obtain ⟨a, ha⟩ := linPart_exists 2 (show x ∈ maxIdeal 2 from hker x hx)
  obtain ⟨c, hc⟩ := linPart_exists 2 (show y ∈ maxIdeal 2 from hker y hy)
  set ω := a 0 * c 1 - a 1 * c 0 with hω
  have hxy' : x * y = ω • θ12 := mul_of_lin ha hc
  have hyx' : y * x = (-ω) • θ12 := by rw [mul_of_lin hc ha, hω]; congr 1; ring
  have hω0 : ω ≠ 0 := by intro h0; apply hxy; rw [hxy', h0, zero_smul]
  -- `p x`, `p y ∈ K`
  have hpx := nsmul_mem_of_circ hcirc hx (hker x hx)
  have hpy := nsmul_mem_of_circ hcirc hy (hker y hy)
  -- 中点
  have hM : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ K := hconv x hx y hy _ _ (by norm_num) (by norm_num)
    (by norm_num)
  -- `x + y + (± R ω) θ₁θ₂ ∈ K`（`R = p² / (2p - 1)`）
  have key : ∀ (q : ℕ) (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
      x + y + (sgn * (((q : ℝ) + 1) ^ 2 / (2 * ((q : ℝ) + 1) - 1)) * ω) • θ12 ∈ K := by
    intro q sgn hsgn
    set p : ℝ := (q : ℝ) + 1 with hp
    have hp1 : 1 ≤ p := by rw [hp]; have := q.cast_nonneg (α := ℝ); linarith
    have hden : 0 < 2 * p - 1 := by linarith
    -- `A = (p x) ∘ (p y)` または `(p y) ∘ (p x)`
    have hA : p • x + p • y + (sgn * (p * p) * ω) • θ12 ∈ K := by
      rcases hsgn with rfl | rfl
      · have := hcirc _ (hpx q) _ (hpy q)
        rw [smul_mul_smul_comm, hxy', smul_smul] at this
        rw [hp]; convert this using 3; ring
      · have := hcirc _ (hpy q) _ (hpx q)
        rw [smul_mul_smul_comm, hyx', smul_smul] at this
        convert this using 1
        · rw [add_comm (p • x) (p • y)]; congr 2; ring
    set t : ℝ := 1 / (2 * p - 1) with ht
    have ht0 : 0 ≤ t := by rw [ht]; positivity
    have ht1 : 0 ≤ 1 - t := by
      rw [ht, sub_nonneg, div_le_one hden]; linarith
    have := hconv _ hA _ hM t (1 - t) ht0 ht1 (by ring)
    convert this using 1
    have e1 : t * p + (1 - t) * (1 / 2) = 1 := by rw [ht]; field_simp; ring
    have e2 : t * (sgn * (p * p) * ω) = sgn * (p ^ 2 / (2 * p - 1)) * ω := by
      rw [ht]; field_simp
    calc x + y + (sgn * (p ^ 2 / (2 * p - 1)) * ω) • θ12
        = (t * p + (1 - t) * (1 / 2)) • (x + y) + (t * (sgn * (p * p) * ω)) • θ12 := by
          rw [e1, e2, one_smul]
      _ = t • (p • x + p • y + (sgn * (p * p) * ω) • θ12) +
            (1 - t) • ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := by module
  -- 十分大きい `p` を取って、ファイバーの凸性を使う
  obtain ⟨q, hq⟩ := exists_nat_gt (2 * |ω + h| / |ω|)
  set p : ℝ := (q : ℝ) + 1 with hp
  have hp1 : 1 ≤ p := by rw [hp]; have := q.cast_nonneg (α := ℝ); linarith
  set R : ℝ := p ^ 2 / (2 * p - 1) with hR
  have hRp : p / 2 ≤ R := by
    rw [hR, le_div_iff₀ (by linarith)]; nlinarith
  have hωpos : 0 < |ω| := abs_pos.2 hω0
  have hbig : |ω + h| ≤ R * |ω| := by
    have h1 : 2 * |ω + h| / |ω| < p := by rw [hp]; linarith
    rw [div_lt_iff₀ hωpos] at h1
    nlinarith
  have hRω : 0 < R * |ω| := by
    have : 0 < R := by linarith
    positivity
  -- `x + y + (ω + h) θ = λ (x + y + Rω θ) + (1 - λ)(x + y - Rω θ)`
  set H := ω + h with hH
  set lam : ℝ := (1 + H / (R * ω)) / 2 with hlam
  have hRω' : R * ω ≠ 0 := mul_ne_zero (by linarith) hω0
  have habs : |H / (R * ω)| ≤ 1 := by
    rw [abs_div, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < R), div_le_one hRω]; exact hbig
  have hl0 : 0 ≤ lam := by rw [hlam]; have := neg_abs_le (H / (R * ω)); linarith
  have hl1 : 0 ≤ 1 - lam := by rw [hlam]; have := le_abs_self (H / (R * ω)); linarith
  have := hconv _ (key q 1 (Or.inl rfl)) _ (key q (-1) (Or.inr rfl)) lam (1 - lam) hl0 hl1 (by ring)
  convert this using 1
  rw [hxy', add_assoc, ← add_smul]
  have hR0 : R ≠ 0 := by linarith
  have e : lam * (1 * R * ω) + (1 - lam) * (-1 * R * ω) = H := by
    rw [hlam]; field_simp; ring
  calc x + y + (ω + h) • θ12
      = (lam + (1 - lam)) • (x + y) + (lam * (1 * R * ω) + (1 - lam) * (-1 * R * ω)) • θ12 := by
        rw [e, hH]; simp
    _ = lam • (x + y + (1 * R * ω) • θ12) + (1 - lam) • (x + y + (-1 * R * ω) • θ12) := by
        module

/-- **定理 3 の二分法**: (A) 平面型 か (B) 線形部分が平行でない 2 元をもちファイバーが直線全体。 -/
theorem classification_dichotomy :
    (∃ v : Fin 2 → ℝ, K ⊆ plane v ∧ ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) ∨
    (∃ x ∈ K, ∃ y ∈ K, x * y ≠ 0 ∧ ∀ h : ℝ, x + y + x * y + h • θ12 ∈ K) := by
  by_cases hall : ∀ x ∈ K, ∀ y ∈ K, x * y = 0
  · left
    have hadd : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K := by
      intro x hx y hy
      have := hcirc x hx y hy
      rwa [hall x hx y hy, add_zero] at this
    by_cases hex : ∃ x₀ ∈ K, x₀ ∉ filt (Fin 2 → ℝ) 2
    · obtain ⟨x₀, hx₀, hx₀f⟩ := hex
      obtain ⟨a, ha⟩ := linPart_exists 2 (show x₀ ∈ maxIdeal 2 from hker x₀ hx₀)
      have ha0 : a ≠ 0 := by rintro rfl; simp at ha; exact hx₀f ha
      refine ⟨a, fun y hy => ⟨hker y hy, ?_⟩, hadd⟩
      obtain ⟨c, hc⟩ := linPart_exists 2 (show y ∈ maxIdeal 2 from hker y hy)
      have hw : ι ℝ a * ι ℝ c = (0 : Λ2) := by
        rw [← mul_eq_wedge_two ha hc]; exact hall x₀ hx₀ y hy
      obtain ⟨s, rfl⟩ := proportional_of_wedge_zero ha0 hw
      exact ⟨s, hc⟩
    · push Not at hex
      refine ⟨0, fun y hy => ⟨hker y hy, 0, ?_⟩, hadd⟩
      simpa using hex y hy
  · right
    push Not at hall
    obtain ⟨x, hx, y, hy, hxy⟩ := hall
    exact ⟨x, hx, y, hy, hxy, heisenberg_fiber hker hconv hcirc hx hy hxy⟩

end

end PositiveCones
