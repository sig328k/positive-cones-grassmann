/-
# `n = 2` の凸部分半群 `K` の完全な分類（`open_problems/solutions.md` 定理 3）

`Λ_2` の `𝔪` の元を `x = ι(a) + c θ₁θ₂`（`mk2 a c`）と書き、`π(x) = a`、`Π = π(K)` とする。

* `omega_eq_zero_of_not_interior` : `Π` が凸で `Π + Π ⊆ Π`、内部が空でないとき、
  `b + b'` が `Π` の内部にない `b, b' ∈ Π` は平行（`ω(b, b') = 0`）。証明は支持汎関数
  （Hahn–Banach の分離定理 `geometric_hahn_banach_of_nonempty_interior`）。定理 3 の証明 (iii)。
* `interior_fiber` : ファイバーが直線全体の点が一つあれば、`Π` の内部のすべての点でファイバーは
  直線全体。定理 3 の証明 (ii)（`heisenberg_fiber` と組み合わせて使う）。
* `typeB_iff` : 開型 (B) の特徴づけ（必要十分）。
* `classification_n2` : **定理 3**。`K ∘ K ⊆ K` ⇔ 平面型 (A) または 開型 (B)。
-/
import PositiveCones.K2Classification
import PositiveCones.DeltaUpper
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

namespace PositiveCones

open ExteriorAlgebra Module

local notation "Λ2" => Grassmann 2
local notation "bd" => (ExteriorAlgebra.algebraMapInv : Grassmann 2 →ₐ[ℝ] ℝ)

/-! ## 座標 `x = ι(a) + c θ₁θ₂` -/

/-- `(a, c) ↦ ι(a) + c θ₁θ₂`。 -/
noncomputable def mk2 (a : Fin 2 → ℝ) (c : ℝ) : Λ2 := ι ℝ a + c • θ12

/-- `ω(a, b) = a₀b₁ - a₁b₀`。 -/
def ω2 (a b : Fin 2 → ℝ) : ℝ := a 0 * b 1 - a 1 * b 0

theorem θ12_eq_B : θ12 = Bs 2 Finset.univ := by
  have := prod_sorted (n := 2) (L := [0, 1]) (by decide) (by decide)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at this
  rw [θ12, this]
  congr 1

theorem filt_two_eq {w : Λ2} (hw : w ∈ filt (Fin 2 → ℝ) 2) : w = coeff Finset.univ w • θ12 := by
  have hG := filt_le_Gw 2 hw
  conv_lhs => rw [sum_coeff w]
  rw [Finset.sum_eq_single Finset.univ, θ12_eq_B]
  · intro T _ hT
    have : T.card < 2 := by
      have h1 := Finset.card_le_univ T
      simp only [Fintype.card_fin] at h1
      rcases (show T.card < 2 ∨ T.card = 2 by omega) with h | h
      · exact h
      · exact absurd (Finset.eq_univ_of_card T (by simp [h])) hT
    rw [hG T (by simpa [wt] using this), zero_smul]
  · simp

theorem coeff_univ_ι (v : Fin 2 → ℝ) : coeff (Finset.univ : Finset (Fin 2)) (ι ℝ v) = 0 := by
  have hv : ι ℝ v = ∑ i, v i • ι' i := by
    conv_lhs => rw [show v = ∑ i, v i • Pi.single i 1 by
      funext j; simp [Finset.sum_apply, Pi.single_apply]]
    simp [map_sum, map_smul, ι']
  rw [hv, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, ι'_eq_B, coeff_B, if_neg, smul_zero]
  intro h
  have := congrArg Finset.card h
  simp at this

/-- `𝔪` の元は `mk2 (線形部分) (θ₁θ₂ の係数)`。 -/
theorem eq_mk2 {x : Λ2} (hx : bd x = 0) : x = mk2 (linCoeff x) (coeff Finset.univ x) := by
  have h := sub_linCoeff_mem_of_maxIdeal (show x ∈ maxIdeal 2 from hx)
  have h2 := filt_two_eq h
  have hc : coeff Finset.univ (x - ι ℝ (linCoeff x)) = coeff Finset.univ x := by
    rw [map_sub]
    have : coeff (Finset.univ : Finset (Fin 2)) (ι ℝ (linCoeff x)) = 0 := coeff_univ_ι _
    rw [this, sub_zero]
  rw [hc] at h2
  rw [mk2, ← h2]; abel

theorem θ12_mem_filt : θ12 ∈ filt (Fin 2 → ℝ) 2 :=
  filt_mul (mem_filt le_rfl (ι_mem_one _)) (mem_filt le_rfl (ι_mem_one _))

theorem mk2_sub_ι (a : Fin 2 → ℝ) (c : ℝ) : mk2 a c - ι ℝ a ∈ filt (Fin 2 → ℝ) 2 := by
  rw [mk2, add_sub_cancel_left]; exact Submodule.smul_mem _ _ θ12_mem_filt

theorem mk2_mul (a b : Fin 2 → ℝ) (c d : ℝ) : mk2 a c * mk2 b d = ω2 a b • θ12 :=
  mul_of_lin (mk2_sub_ι a c) (mk2_sub_ι b d)

theorem mk2_comb (a b : Fin 2 → ℝ) (c d s t : ℝ) :
    s • mk2 a c + t • mk2 b d = mk2 (s • a + t • b) (s * c + t * d) := by
  simp only [mk2, map_add, map_smul, smul_add, smul_smul, add_smul]; abel

theorem mk2_add (a b : Fin 2 → ℝ) (c d : ℝ) : mk2 a c + mk2 b d = mk2 (a + b) (c + d) := by
  simp only [mk2, map_add, add_smul]; abel

theorem mk2_add_θ (a : Fin 2 → ℝ) (c h : ℝ) : mk2 a c + h • θ12 = mk2 a (c + h) := by
  simp only [mk2, add_smul]; abel

theorem linCoeff_mk2 (a : Fin 2 → ℝ) (c : ℝ) : linCoeff (mk2 a c) = a := by
  have h1 : linCoeff (mk2 a c) = linCoeff (ι ℝ a) + linCoeff (c • θ12) := by
    funext j; simp [linCoeff, mk2]
  rw [h1, linCoeff_ι, linCoeff_filt (Submodule.smul_mem _ _ θ12_mem_filt), add_zero]

theorem bd_mk2 (a : Fin 2 → ℝ) (c : ℝ) : bd (mk2 a c) = 0 :=
  mem_maxIdeal_of_filt 2 (mk2_sub_ι a c)

/-- 線形部分を取る線形写像。 -/
noncomputable def linL : Λ2 →ₗ[ℝ] (Fin 2 → ℝ) := LinearMap.pi fun j => coeff {j}

theorem linL_apply (x : Λ2) : linL x = linCoeff x := rfl

/-! ## `Π + Π ⊆ Π` の凸集合: 内部に入らない和は平行 -/

theorem eval_basis (f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) (b : Fin 2 → ℝ) :
    f b = b 0 * f (Pi.single 0 1) + b 1 * f (Pi.single 1 1) := by
  have : b = b 0 • (Pi.single 0 1 : Fin 2 → ℝ) + b 1 • Pi.single 1 1 := by
    funext i; fin_cases i <;> simp
  conv_lhs => rw [this]
  simp

/-- **境界の補題**（定理 3 の証明 (iii)）: `Π` が凸で `Π + Π ⊆ Π`、内部が空でないとき、
`b, b' ∈ Π` で `b + b'` が内部にないなら `ω(b, b') = 0`。 -/
theorem omega_eq_zero_of_not_interior {P : Set (Fin 2 → ℝ)} (hP : Convex ℝ P)
    (hadd : ∀ a ∈ P, ∀ b ∈ P, a + b ∈ P) (hint : (interior P).Nonempty) {b b' : Fin 2 → ℝ}
    (hb : b ∈ P) (hb' : b' ∈ P) (hbb : b + b' ∉ interior P) : ω2 b b' = 0 := by
  obtain ⟨f, u, hf0, hle, hge⟩ := geometric_hahn_banach_of_nonempty_interior hP
    (convex_singleton (b + b')) (Set.disjoint_singleton_right.2 hbb) hint (Set.singleton_nonempty _)
  have hu : u ≤ f (b + b') := hge _ rfl
  -- `f(y) ≤ f(b)`, `f(y) ≤ f(b')`
  have h1 : ∀ y ∈ P, f y ≤ f b' := by
    intro y hy
    have := (hle _ (hadd b hb y hy)).trans hu
    rw [map_add, map_add] at this; linarith
  have h2 : ∀ y ∈ P, f y ≤ f b := by
    intro y hy
    have := (hle _ (hadd y hy b' hb')).trans hu
    rw [map_add, map_add] at this; linarith
  have e1 := h1 b hb
  have e2 := h2 b' hb'
  have e3 := h1 _ (hadd b hb b' hb')
  have e4 := hle b hb
  rw [map_add] at e3 hu
  have hfb : f b = 0 := by linarith
  have hfb' : f b' = 0 := by linarith
  by_contra hω
  apply hf0
  have hl := eval_basis f.toLinearMap b
  have hl' := eval_basis f.toLinearMap b'
  simp only [ContinuousLinearMap.coe_coe] at hl hl'
  rw [hfb] at hl; rw [hfb'] at hl'
  have hω' : b 0 * b' 1 - b 1 * b' 0 ≠ 0 := hω
  have f0 : f (Pi.single 0 1) = 0 := by
    have : f (Pi.single 0 1) * (b 0 * b' 1 - b 1 * b' 0) = 0 := by linear_combination -(b' 1) * hl + b 1 * hl'
    exact (mul_eq_zero.1 this).resolve_right hω'
  have f1 : f (Pi.single 1 1) = 0 := by
    have : f (Pi.single 1 1) * (b 0 * b' 1 - b 1 * b' 0) = 0 := by linear_combination -(b 0) * hl' + b' 0 * hl
    exact (mul_eq_zero.1 this).resolve_right hω'
  ext w
  have := eval_basis f.toLinearMap w
  simp only [ContinuousLinearMap.coe_coe] at this
  rw [this, f0, f1]; simp

/-- 平行でない `u, v` と `u + v` を含む凸集合は内部が空でない。 -/
theorem interior_nonempty_of_nonparallel {P : Set (Fin 2 → ℝ)} (hP : Convex ℝ P)
    {u v : Fin 2 → ℝ} (hu : u ∈ P) (hv : v ∈ P) (huv : u + v ∈ P) (hω : ω2 u v ≠ 0) :
    (interior P).Nonempty := by
  rw [hP.interior_nonempty_iff_affineSpan_eq_top,
    AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ ⟨u, hu⟩, eq_top_iff]
  intro w _
  have h1 : u ∈ vectorSpan ℝ P := by
    have := vsub_mem_vectorSpan ℝ huv hv; simpa using this
  have h2 : v ∈ vectorSpan ℝ P := by
    have := vsub_mem_vectorSpan ℝ huv hu; simpa using this
  have hw : w = ((w 0 * v 1 - w 1 * v 0) / ω2 u v) • u + ((u 0 * w 1 - u 1 * w 0) / ω2 u v) • v := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    unfold ω2 at hω ⊢
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hω]
    fin_cases i <;> simp <;> ring
  rw [hw]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)

theorem θ12_ne_zero : θ12 ≠ 0 := by rw [θ12_eq_B]; exact (Bs 2).ne_zero _

theorem circ_mk2 (a b : Fin 2 → ℝ) (c d : ℝ) :
    mk2 a c + mk2 b d + mk2 a c * mk2 b d = mk2 (a + b) (c + d + ω2 a b) := by
  rw [mk2_mul, mk2_add, mk2_add_θ]

theorem mul_eq_omega {x y : Λ2} (hx : bd x = 0) (hy : bd y = 0) :
    x * y = ω2 (linCoeff x) (linCoeff y) • θ12 := by
  rw [eq_mk2 hx, eq_mk2 hy, mk2_mul, linCoeff_mk2, linCoeff_mk2]

section TypeB

variable {K : Set Λ2} (hker : ∀ k ∈ K, bd k = 0)
  (hconv : ∀ x ∈ K, ∀ y ∈ K, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t = 1 → s • x + t • y ∈ K)
include hker hconv

theorem convex_linImage : Convex ℝ (linCoeff '' K) := by
  have hK : Convex ℝ K := fun x hx y hy a b ha hb hab => hconv x hx y hy a b ha hb hab
  have := hK.linear_image linL
  have e : (⇑linL '' K) = linCoeff '' K := rfl
  rw [e] at this
  exact this

/-- **内部のファイバーは直線全体**（定理 3 の証明 (ii)）: ファイバーが直線全体の点 `f₀` が
一つあれば、`π(K)` の内部のすべての点でファイバーは直線全体。 -/
theorem interior_fiber {f0 : Fin 2 → ℝ} (hf0 : ∀ h : ℝ, mk2 f0 h ∈ K) {a : Fin 2 → ℝ}
    (ha : a ∈ interior (linCoeff '' K)) (h : ℝ) : mk2 a h ∈ K := by
  -- `p = a + ε (a - f₀) ∈ π(K)` となる `ε > 0`
  have hmem : linCoeff '' K ∈ nhds a := mem_interior_iff_mem_nhds.1 ha
  let g : ℝ → (Fin 2 → ℝ) := fun ε => a + ε • (a - f0)
  have hg : Continuous g := by fun_prop
  have hpre : g ⁻¹' (linCoeff '' K) ∈ nhds (0 : ℝ) :=
    hg.continuousAt.preimage_mem_nhds (by simpa [g] using hmem)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hpre
  set ε := δ / 2 with hε
  have hε0 : 0 < ε := by positivity
  have hp : g ε ∈ linCoeff '' K := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε0]; linarith)
  obtain ⟨z, hz, hzp⟩ := hp
  set cz := coeff Finset.univ z
  have hzeq : z = mk2 (g ε) cz := by rw [← hzp]; exact eq_mk2 (hker z hz)
  set s := 1 / (1 + ε)
  set t := ε / (1 + ε)
  have ht0 : 0 < t := by positivity
  set H := (h - s * cz) / t
  have hst : s + t = 1 := by simp only [s, t]; field_simp
  have := hconv z hz _ (hf0 H) s t (by positivity) ht0.le hst
  rw [hzeq, mk2_comb] at this
  convert this using 2
  · funext i
    simp only [g, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, s, t]
    field_simp; ring
  · simp only [H]; field_simp; ring

/-- **定理 3 の開型 (B)**: 線形部分が平行でない 2 元をもつ凸集合 `K ⊆ 𝔪` について、
`K ∘ K ⊆ K` ⇔ (`Π + Π ⊆ Π`) かつ（`Π` の内部の上でファイバーが直線全体）かつ
（`π(x) + π(y)` が `Π` の内部にないとき `x + y ∈ K`）。ここで `Π = π(K)`。
最後の条件は、論文の「原点を通る支持直線の上の部分は和で閉じる」の言い換え
（`omega_eq_zero_of_not_interior` により、そのような `π(x), π(y)` は原点を通る同じ直線上にある）。
境界のファイバーが区間であること・辺ごとの凸性は `K` の凸性から自動的に従う。 -/
theorem typeB_iff {x₀ y₀ : Λ2} (hx₀ : x₀ ∈ K) (hy₀ : y₀ ∈ K)
    (hω : ω2 (linCoeff x₀) (linCoeff y₀) ≠ 0) :
    (∀ x ∈ K, ∀ y ∈ K, x + y + x * y ∈ K) ↔
      ((∀ a ∈ linCoeff '' K, ∀ b ∈ linCoeff '' K, a + b ∈ linCoeff '' K) ∧
        (∀ a ∈ interior (linCoeff '' K), ∀ h : ℝ, mk2 a h ∈ K) ∧
        (∀ x ∈ K, ∀ y ∈ K, linCoeff x + linCoeff y ∉ interior (linCoeff '' K) → x + y ∈ K)) := by
  have hlin_circ : ∀ x ∈ K, ∀ y ∈ K, x + y + x * y =
      mk2 (linCoeff x + linCoeff y)
        (coeff Finset.univ x + coeff Finset.univ y + ω2 (linCoeff x) (linCoeff y)) := by
    intro x hx y hy
    conv_lhs => rw [eq_mk2 (hker x hx), eq_mk2 (hker y hy)]
    exact circ_mk2 _ _ _ _
  have hint_of : (∀ a ∈ linCoeff '' K, ∀ b ∈ linCoeff '' K, a + b ∈ linCoeff '' K) →
      (interior (linCoeff '' K)).Nonempty := fun hadd =>
    interior_nonempty_of_nonparallel (convex_linImage hker hconv) ⟨x₀, hx₀, rfl⟩ ⟨y₀, hy₀, rfl⟩
      (hadd _ ⟨x₀, hx₀, rfl⟩ _ ⟨y₀, hy₀, rfl⟩) hω
  constructor
  · intro hcirc
    have hadd : ∀ a ∈ linCoeff '' K, ∀ b ∈ linCoeff '' K, a + b ∈ linCoeff '' K := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      refine ⟨_, hcirc x hx y hy, ?_⟩
      rw [hlin_circ x hx y hy, linCoeff_mk2]
    refine ⟨hadd, ?_, ?_⟩
    · intro a ha h
      have hxy : x₀ * y₀ ≠ 0 := by
        rw [mul_eq_omega (hker _ hx₀) (hker _ hy₀)]
        exact smul_ne_zero hω θ12_ne_zero
      refine interior_fiber hker hconv (f0 := linCoeff x₀ + linCoeff y₀) (fun H => ?_) ha h
      have := heisenberg_fiber hker hconv hcirc hx₀ hy₀ hxy
        (H - (coeff Finset.univ x₀ + coeff Finset.univ y₀ + ω2 (linCoeff x₀) (linCoeff y₀)))
      rw [hlin_circ x₀ hx₀ y₀ hy₀, mk2_add_θ] at this
      convert this using 2; ring
    · intro x hx y hy hnot
      have h0 := omega_eq_zero_of_not_interior (convex_linImage hker hconv) hadd (hint_of hadd)
        ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hnot
      have := hcirc x hx y hy
      rwa [mul_eq_omega (hker _ hx) (hker _ hy), h0, zero_smul, add_zero] at this
  · rintro ⟨hadd, hfib, hbdry⟩ x hx y hy
    by_cases hin : linCoeff x + linCoeff y ∈ interior (linCoeff '' K)
    · rw [hlin_circ x hx y hy]; exact hfib _ hin _
    · have h0 := omega_eq_zero_of_not_interior (convex_linImage hker hconv) hadd (hint_of hadd)
        ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hin
      rw [mul_eq_omega (hker _ hx) (hker _ hy), h0, zero_smul, add_zero]
      exact hbdry x hx y hy hin

/-- **定理 3（`n = 2` の分類）**: 凸集合 `K ⊆ 𝔪` について、`K ∘ K ⊆ K` ⇔
(A) ある `v` で `K ⊆ ℝv ⊕ ℝθ₁θ₂` かつ `K + K ⊆ K`、または
(B) 線形部分が平行でない 2 元をもち、`typeB_iff` の 3 条件を満たす。 -/
theorem classification_n2 :
    (∀ x ∈ K, ∀ y ∈ K, x + y + x * y ∈ K) ↔
      ((∃ v : Fin 2 → ℝ, K ⊆ plane v ∧ ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) ∨
        ((∃ x ∈ K, ∃ y ∈ K, ω2 (linCoeff x) (linCoeff y) ≠ 0) ∧
          (∀ a ∈ linCoeff '' K, ∀ b ∈ linCoeff '' K, a + b ∈ linCoeff '' K) ∧
          (∀ a ∈ interior (linCoeff '' K), ∀ h : ℝ, mk2 a h ∈ K) ∧
          (∀ x ∈ K, ∀ y ∈ K, linCoeff x + linCoeff y ∉ interior (linCoeff '' K) → x + y ∈ K))) := by
  constructor
  · intro hcirc
    rcases classification_dichotomy hker hconv hcirc with hA | ⟨x, hx, y, hy, hxy, -⟩
    · exact Or.inl hA
    · have hω : ω2 (linCoeff x) (linCoeff y) ≠ 0 := by
        intro h0; apply hxy; rw [mul_eq_omega (hker _ hx) (hker _ hy), h0, zero_smul]
      exact Or.inr ⟨⟨x, hx, y, hy, hω⟩, (typeB_iff hker hconv hx hy hω).1 hcirc⟩
  · rintro (⟨v, hv, hadd⟩ | ⟨⟨x, hx, y, hy, hω⟩, hB⟩)
    · exact (plane_circ_iff v hv).2 hadd
    · exact (typeB_iff hker hconv hx hy hω).2 hB

end TypeB

end PositiveCones
