/-
# `n = 2` で、与えられた `P₀` に対する極大な `K`（論文 Section 7, Problem 1 後半への解答。
`open_problems/solutions.md` の定理 4）

`Λ_2` で `P₀` を `𝔪` に含まれる ℝ-cone とする。`K ⊆ 𝔪` が `P₀` と**両立する**
（`Admissible P₀ K`）とは、論文 Theorem 4.2 の条件
（`K` は凸、`K ∘ K ⊆ K`、`K + P₀ ⊆ K`、`(1+K)P₀ ⊆ P₀`、`P₀(1+K) ⊆ P₀`）を満たすこと。

`P₀` が**飽和している**とは、`2` 次以上でない（線形部分が `0` でない）すべての `z ∈ P₀` について
`z + t θ₁θ₂ ∈ P₀`（`t ∈ ℝ`）となること。

* `admissible_maxIdeal` : `P₀ ⊆ F_2` または `P₀` が飽和なら、`K = 𝔪` が両立する（したがって最大）。
* `admissible_plane` / `subset_plane` : そうでなければ、`z₀ ∈ P₀ \ F_2` の線形部分 `v` について、
  平面 `ℝv ⊕ ℝθ₁θ₂` が両立し、両立するどの `K` もこの平面に含まれる。
* `exists_max_admissible` : いずれにせよ、両立する `K` の中に最大のものが存在する。
-/
import PositiveCones.GrassmannTwo
import PositiveCones.Tilting

namespace PositiveCones

open ExteriorAlgebra

local notation "Λ2" => Grassmann 2
local notation "bd" => (ExteriorAlgebra.algebraMapInv : Grassmann 2 →ₐ[ℝ] ℝ)

/-- `θ₁θ₂`。 -/
noncomputable def θ12 : Λ2 := ι' 0 * ι' 1

/-- `ι a ι c = ω(a, c) θ₁θ₂`、`ω(a, c) = a₀c₁ - a₁c₀`。 -/
theorem wedge_two (a c : Fin 2 → ℝ) :
    ι ℝ a * ι ℝ c = (a 0 * c 1 - a 1 * c 0) • θ12 := by
  have ha : a = a 0 • (Pi.single 0 1 : Fin 2 → ℝ) + a 1 • Pi.single 1 1 := by
    funext i; fin_cases i <;> simp
  have hc : c = c 0 • (Pi.single 0 1 : Fin 2 → ℝ) + c 1 • Pi.single 1 1 := by
    funext i; fin_cases i <;> simp
  have h10 : ι' (1 : Fin 2) * ι' 0 = -θ12 := by rw [θ12, ι'_anticomm]
  conv_lhs => rw [ha, hc]
  simp only [map_add, map_smul, add_mul, mul_add, smul_mul_smul_comm, ι_sq_zero, smul_zero,
    zero_add, add_zero]
  rw [show ι ℝ (Pi.single (1 : Fin 2) (1 : ℝ)) * ι ℝ (Pi.single 0 1) = -θ12 from h10,
    show ι ℝ (Pi.single (0 : Fin 2) (1 : ℝ)) * ι ℝ (Pi.single 1 1) = θ12 from rfl,
    smul_neg, sub_smul]
  abel

/-- `P₀` と両立する `K`（論文 Theorem 4.2 の条件）。 -/
structure Admissible (P₀ : Set Λ2) (K : Set Λ2) : Prop where
  ker : ∀ k ∈ K, bd k = 0
  convex : ∀ x ∈ K, ∀ y ∈ K, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t = 1 → s • x + t • y ∈ K
  circ : ∀ x ∈ K, ∀ y ∈ K, x + y + x * y ∈ K
  compat_add : ∀ k ∈ K, ∀ z ∈ P₀, k + z ∈ K
  compat_mul_left : ∀ k ∈ K, ∀ z ∈ P₀, (1 + k) * z ∈ P₀
  compat_mul_right : ∀ k ∈ K, ∀ z ∈ P₀, z * (1 + k) ∈ P₀

/-- 飽和: 線形部分が `0` でない `z ∈ P₀` について `z + t θ₁θ₂ ∈ P₀`。 -/
def Saturated (P₀ : Set Λ2) : Prop :=
  ∀ z ∈ P₀, z ∉ filt (Fin 2 → ℝ) 2 → ∀ t : ℝ, z + t • θ12 ∈ P₀

/-- 平面 `ℝv ⊕ ℝθ₁θ₂`（body が `0` で線形部分が `v` の倍数）。 -/
def plane (v : Fin 2 → ℝ) : Set Λ2 :=
  {x | bd x = 0 ∧ ∃ t : ℝ, x - ι ℝ (t • v) ∈ filt (Fin 2 → ℝ) 2}

/-- `𝔪` の元の積は線形部分の外積。 -/
theorem mul_of_lin {x y : Λ2} {a c : Fin 2 → ℝ} (hx : x - ι ℝ a ∈ filt (Fin 2 → ℝ) 2)
    (hy : y - ι ℝ c ∈ filt (Fin 2 → ℝ) 2) : x * y = (a 0 * c 1 - a 1 * c 0) • θ12 := by
  rw [mul_eq_wedge_two hx hy, wedge_two]

theorem mem_filt_of_mul {z : Λ2} (hz : z ∈ filt (Fin 2 → ℝ) 2) {k : Λ2} (hk : bd k = 0) :
    k * z = 0 ∧ z * k = 0 := by
  obtain ⟨a, ha⟩ := linPart_exists 2 (show k ∈ maxIdeal 2 from hk)
  have hk1 : k ∈ filt (Fin 2 → ℝ) 1 := by
    have : k = ι ℝ a + (k - ι ℝ a) := by abel
    rw [this]
    exact Submodule.add_mem _ (mem_filt le_rfl (ι_mem_one a)) (filt_antitone (by norm_num) ha)
  have h1 := filt_mul hk1 hz
  have h2 := filt_mul hz hk1
  rw [filt_eq_bot 2 (by norm_num)] at h1 h2
  exact ⟨(Submodule.mem_bot ℝ).1 h1, (Submodule.mem_bot ℝ).1 h2⟩

/-- `K ∘ K ⊆ K` なら `p k ∈ K`（`k ∘ k = 2k` だから）。 -/
theorem nsmul_mem_of_circ {K : Set Λ2} (hcirc : ∀ x ∈ K, ∀ y ∈ K, x + y + x * y ∈ K)
    {k : Λ2} (hk : k ∈ K) (hkb : bd k = 0) : ∀ p : ℕ, ((p : ℝ) + 1) • k ∈ K := by
  obtain ⟨a, ha⟩ := linPart_exists 2 (show k ∈ maxIdeal 2 from hkb)
  have hkk : ∀ q : ℝ, (q • k) * k = 0 := by
    intro q
    rw [smul_mul_assoc, mul_of_lin ha ha]
    simp [mul_comm]
  intro p
  induction p with
  | zero => simpa using hk
  | succ p ih =>
    have := hcirc _ ih _ hk
    rw [hkk, add_zero] at this
    convert this using 1
    push_cast; rw [add_smul, one_smul]

section

variable (P₀ : RCone Λ2) (hP₀ : ∀ z ∈ P₀, bd z = 0)
include hP₀

/-- `P₀` の元の線形部分は、`z₀ ∉ F_2` の線形部分 `v` の倍数。 -/
theorem lin_mult {z₀ : Λ2} (hz₀ : z₀ ∈ P₀) (hz₀f : z₀ ∉ filt (Fin 2 → ℝ) 2) {v : Fin 2 → ℝ}
    (hv : z₀ - ι ℝ v ∈ filt (Fin 2 → ℝ) 2) {z : Λ2} (hz : z ∈ P₀) :
    ∃ s : ℝ, z - ι ℝ (s • v) ∈ filt (Fin 2 → ℝ) 2 := by
  have hprod : z₀ * z = 0 := by
    have := grassmann_upper 2 P₀.toPositiveCone ![z₀, z] (fun i => by fin_cases i <;> assumption)
      (fun i => by fin_cases i; exact hP₀ _ hz₀; exact hP₀ _ hz) 1
    change (List.ofFn fun j : Fin 2 => ![z₀, z] j).prod = 0 at this
    simpa [List.ofFn_succ] using this
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv; exact hz₀f hv
  obtain ⟨c, hc⟩ := linPart_exists 2 (show z ∈ maxIdeal 2 from hP₀ z hz)
  have hw : ι ℝ v * ι ℝ c = (0 : Λ2) := by rw [← mul_eq_wedge_two hv hc]; exact hprod
  obtain ⟨s, rfl⟩ := proportional_of_wedge_zero hv0 hw
  exact ⟨s, hc⟩

/-- **定理 4 (1)**: `P₀ ⊆ F_2` または `P₀` が飽和なら、`K = 𝔪` は両立する。 -/
theorem admissible_maxIdeal (h : (∀ z ∈ P₀, z ∈ filt (Fin 2 → ℝ) 2) ∨ Saturated P₀) :
    Admissible P₀ {x | bd x = 0} := by
  -- (1+k) z と z (1+k) の計算
  have key : ∀ k : Λ2, bd k = 0 → ∀ z ∈ P₀, (1 + k) * z ∈ P₀ ∧ z * (1 + k) ∈ P₀ := by
    intro k hk z hz
    by_cases hzf : z ∈ filt (Fin 2 → ℝ) 2
    · obtain ⟨h1, h2⟩ := mem_filt_of_mul hzf hk
      rw [add_mul, one_mul, h1, add_zero, mul_add, mul_one, h2, add_zero]
      exact ⟨hz, hz⟩
    · have hsat : Saturated P₀ := h.resolve_left fun hall => hzf (hall z hz)
      obtain ⟨a, ha⟩ := linPart_exists 2 (show k ∈ maxIdeal 2 from hk)
      obtain ⟨c, hc⟩ := linPart_exists 2 (show z ∈ maxIdeal 2 from hP₀ z hz)
      rw [add_mul, one_mul, mul_of_lin ha hc, mul_add, mul_one, mul_of_lin hc ha]
      exact ⟨hsat z hz hzf _, hsat z hz hzf _⟩
  refine ⟨fun k hk => hk, ?_, ?_, ?_, fun k hk z hz => (key k hk z hz).1,
    fun k hk z hz => (key k hk z hz).2⟩
  · intro x hx y hy s t _ _ _
    show bd (s • x + t • y) = 0
    rw [map_add, map_smul, map_smul, show bd x = 0 from hx, show bd y = 0 from hy]; simp
  · intro x hx y hy
    show bd (x + y + x * y) = 0
    rw [map_add, map_add, map_mul, show bd x = 0 from hx, show bd y = 0 from hy]; simp
  · intro k hk z hz
    show bd (k + z) = 0
    rw [map_add, show bd k = 0 from hk, hP₀ z hz, add_zero]

/-- **定理 4 (2)**: 両立する `K` が `v` の倍数でない線形部分をもつなら、`P₀` は飽和。 -/
theorem saturated_of_admissible {z₀ : Λ2} (hz₀ : z₀ ∈ P₀) (hz₀f : z₀ ∉ filt (Fin 2 → ℝ) 2)
    {v : Fin 2 → ℝ} (hv : z₀ - ι ℝ v ∈ filt (Fin 2 → ℝ) 2) {K : Set Λ2}
    (hK : Admissible P₀ K) {k : Λ2} (hk : k ∈ K) (hkp : k ∉ plane v) : Saturated P₀ := by
  have hkb := hK.ker k hk
  obtain ⟨a, ha⟩ := linPart_exists 2 (show k ∈ maxIdeal 2 from hkb)
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv; exact hz₀f hv
  -- ω(a, v) ≠ 0
  have hω : a 0 * v 1 - a 1 * v 0 ≠ 0 := by
    intro h0
    have hw : ι ℝ v * ι ℝ a = (0 : Λ2) := by
      rw [wedge_two]
      have : v 0 * a 1 - v 1 * a 0 = 0 := by linarith
      rw [this, zero_smul]
    obtain ⟨t, rfl⟩ := proportional_of_wedge_zero hv0 hw
    exact hkp ⟨hkb, t, ha⟩
  intro z hz hzf t
  obtain ⟨s, hs⟩ := lin_mult P₀ hP₀ hz₀ hz₀f hv hz
  have hs0 : s ≠ 0 := by
    rintro rfl; apply hzf; simpa using hs
  set ω := a 0 * v 1 - a 1 * v 0
  have hsω : s * ω ≠ 0 := mul_ne_zero hs0 hω
  -- (1 + q k) z = z + q s ω θ₁θ₂, z (1 + q k) = z - q s ω θ₁θ₂
  have hmem : ∀ p : ℕ, z + (((p : ℝ) + 1) * (s * ω)) • θ12 ∈ P₀ ∧
      z - (((p : ℝ) + 1) * (s * ω)) • θ12 ∈ P₀ := by
    intro p
    have hq := nsmul_mem_of_circ hK.circ hk hkb p
    set q : ℝ := (p : ℝ) + 1
    have hqa : q • k - ι ℝ (q • a) ∈ filt (Fin 2 → ℝ) 2 := by
      rw [map_smul, ← smul_sub]; exact Submodule.smul_mem _ _ ha
    have e1 : (1 + q • k) * z = z + (q * (s * ω)) • θ12 := by
      rw [add_mul, one_mul, mul_of_lin hqa hs]
      congr 2; simp only [Pi.smul_apply, smul_eq_mul, ω]; ring
    have e2 : z * (1 + q • k) = z - (q * (s * ω)) • θ12 := by
      rw [mul_add, mul_one, mul_of_lin hs hqa, sub_eq_add_neg (a := z), ← neg_smul]
      congr 2; simp only [Pi.smul_apply, smul_eq_mul, ω]; ring
    exact ⟨e1 ▸ hK.compat_mul_left _ hq z hz, e2 ▸ hK.compat_mul_right _ hq z hz⟩
  -- 十分大きい p をとって凸結合
  obtain ⟨p, hp⟩ := exists_nat_ge (|t| / |s * ω|)
  set M : ℝ := ((p : ℝ) + 1) * (s * ω) with hM
  have hMabs : |t| ≤ |M| := by
    rw [hM, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (p : ℝ) + 1)]
    have h1 : |t| / |s * ω| ≤ (p : ℝ) + 1 := by linarith
    rwa [div_le_iff₀ (abs_pos.2 hsω)] at h1
  have hM0 : M ≠ 0 := mul_ne_zero (by positivity) hsω
  obtain ⟨h1, h2⟩ := hmem p
  have hl1 : 0 ≤ (M + t) / (2 * M) := by
    rcases lt_or_gt_of_ne hM0 with hneg | hpos
    · apply div_nonneg_of_nonpos
      · have := neg_abs_le t; rw [abs_of_neg hneg] at hMabs; linarith [le_abs_self t]
      · linarith
    · apply div_nonneg
      · rw [abs_of_pos hpos] at hMabs; linarith [neg_abs_le t]
      · linarith
  have hl2 : 0 ≤ (M - t) / (2 * M) := by
    rcases lt_or_gt_of_ne hM0 with hneg | hpos
    · apply div_nonneg_of_nonpos
      · rw [abs_of_neg hneg] at hMabs; linarith [neg_abs_le t]
      · linarith
    · apply div_nonneg
      · rw [abs_of_pos hpos] at hMabs; linarith [le_abs_self t]
      · linarith
  have hcomb : z + t • θ12 = ((M + t) / (2 * M)) • (z + M • θ12) +
      ((M - t) / (2 * M)) • (z - M • θ12) := by
    have e1 : (M + t) / (2 * M) + (M - t) / (2 * M) = 1 := by field_simp; ring
    have e2 : (M + t) / (2 * M) * M - (M - t) / (2 * M) * M = t := by field_simp; ring
    generalize (M + t) / (2 * M) = α at e1 e2 ⊢
    generalize (M - t) / (2 * M) = β at e1 e2 ⊢
    calc z + t • θ12 = (α + β) • z + (α * M - β * M) • θ12 := by rw [e1, e2, one_smul]
      _ = _ := by simp only [smul_add, smul_sub, smul_smul, add_smul, sub_smul]; abel
  rw [hcomb]
  exact P₀.toPositiveCone.add_mem (P₀.smul_mem hl1 h1) (P₀.smul_mem hl2 h2)

/-- **定理 4 (3)**: `P₀` が `F_2` に含まれず飽和でもないなら、平面 `ℝv ⊕ ℝθ₁θ₂` が両立する。 -/
theorem admissible_plane {z₀ : Λ2} (hz₀ : z₀ ∈ P₀) (hz₀f : z₀ ∉ filt (Fin 2 → ℝ) 2)
    {v : Fin 2 → ℝ} (hv : z₀ - ι ℝ v ∈ filt (Fin 2 → ℝ) 2) : Admissible P₀ (plane v) := by
  have hmul0 : ∀ k ∈ plane v, ∀ z ∈ P₀, k * z = 0 ∧ z * k = 0 := by
    rintro k ⟨_, t, ht⟩ z hz
    obtain ⟨s, hs⟩ := lin_mult P₀ hP₀ hz₀ hz₀f hv hz
    rw [mul_of_lin ht hs, mul_of_lin hs ht]
    simp only [Pi.smul_apply, smul_eq_mul]
    constructor
    · rw [show t * v 0 * (s * v 1) - t * v 1 * (s * v 0) = 0 by ring, zero_smul]
    · rw [show s * v 0 * (t * v 1) - s * v 1 * (t * v 0) = 0 by ring, zero_smul]
  refine ⟨fun k hk => hk.1, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨hx, a, ha⟩ y ⟨hy, c, hc⟩ s t _ _ _
    refine ⟨by rw [map_add, map_smul, map_smul, hx, hy, smul_zero, smul_zero, add_zero], s * a + t * c, ?_⟩
    have : s • x + t • y - ι ℝ ((s * a + t * c) • v) =
        s • (x - ι ℝ (a • v)) + t • (y - ι ℝ (c • v)) := by
      simp only [add_smul, map_add, map_smul, smul_sub, smul_smul]; abel
    rw [this]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ ha) (Submodule.smul_mem _ _ hc)
  · rintro x ⟨hx, a, ha⟩ y ⟨hy, c, hc⟩
    refine ⟨by rw [map_add, map_add, map_mul, hx, hy, mul_zero, add_zero, add_zero], a + c, ?_⟩
    have hxy : x * y = 0 := by
      rw [mul_of_lin ha hc]; simp only [Pi.smul_apply, smul_eq_mul]
      rw [show a * v 0 * (c * v 1) - a * v 1 * (c * v 0) = 0 by ring, zero_smul]
    have : x + y + x * y - ι ℝ ((a + c) • v) = (x - ι ℝ (a • v)) + (y - ι ℝ (c • v)) := by
      rw [hxy, add_smul, map_add]; abel
    rw [this]; exact Submodule.add_mem _ ha hc
  · rintro k ⟨hk, a, ha⟩ z hz
    obtain ⟨s, hs⟩ := lin_mult P₀ hP₀ hz₀ hz₀f hv hz
    refine ⟨by rw [map_add, hk, hP₀ z hz, add_zero], a + s, ?_⟩
    have : k + z - ι ℝ ((a + s) • v) = (k - ι ℝ (a • v)) + (z - ι ℝ (s • v)) := by
      rw [add_smul, map_add]; abel
    rw [this]; exact Submodule.add_mem _ ha hs
  · intro k hk z hz
    rw [add_mul, one_mul, (hmul0 k hk z hz).1, add_zero]; exact hz
  · intro k hk z hz
    rw [mul_add, mul_one, (hmul0 k hk z hz).2, add_zero]; exact hz

/-- **定理 4 (4)**: 同じ状況で、両立するどの `K` も平面に含まれる。 -/
theorem subset_plane {z₀ : Λ2} (hz₀ : z₀ ∈ P₀) (hz₀f : z₀ ∉ filt (Fin 2 → ℝ) 2)
    {v : Fin 2 → ℝ} (hv : z₀ - ι ℝ v ∈ filt (Fin 2 → ℝ) 2) (hns : ¬ Saturated P₀)
    {K : Set Λ2} (hK : Admissible P₀ K) : K ⊆ plane v := by
  intro k hk
  by_contra hkp
  exact hns (saturated_of_admissible P₀ hP₀ hz₀ hz₀f hv hK hk hkp)

/-- **定理 4（まとめ）**: 両立する `K` の中に最大のものが存在する。 -/
theorem exists_max_admissible :
    ∃ Kmax : Set Λ2, Admissible P₀ Kmax ∧ ∀ K, Admissible P₀ K → K ⊆ Kmax := by
  by_cases h : (∀ z ∈ P₀, z ∈ filt (Fin 2 → ℝ) 2) ∨ Saturated P₀
  · exact ⟨_, admissible_maxIdeal P₀ hP₀ h, fun K hK k hk => hK.ker k hk⟩
  · push Not at h
    obtain ⟨⟨z₀, hz₀, hz₀f⟩, hns⟩ := h
    obtain ⟨v, hv⟩ := linPart_exists 2 (show z₀ ∈ maxIdeal 2 from hP₀ z₀ hz₀)
    exact ⟨plane v, admissible_plane P₀ hP₀ hz₀ hz₀f hv,
      fun K hK => subset_plane P₀ hP₀ hz₀ hz₀f hv hns hK⟩

end

end PositiveCones
