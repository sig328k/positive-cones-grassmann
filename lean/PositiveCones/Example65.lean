/-
# 論文 Example 5.5

`Λ_3` で `z = θ_1 - θ_1θ_3`, `w = θ_2` とおく（Lean では添字を 0 始まりにして `θ_0, θ_1, θ_2`）。

* `zw = θ_1θ_2 + θ_1θ_2θ_3`, `wz = -θ_1θ_2 + θ_1θ_2θ_3`（`z_mul_w`, `w_mul_z`）
* `z, w` の 3 つの積はすべて `0`（`word_three_eq_zero`）
* `θ_1, θ_2, θ_1θ_2θ_3` の係数の和 `f` は `z, w, zw, wz` で値 `1`（`f_z`, `f_w`, `f_zw`, `f_wz`）
* したがって `z, w, zw, wz` の張る凸錐は ℝ-cone（`ex65Cone`, `ex65_main`）。

Lemma 2.2 から「正の無限小方向は高々 1 つ」と考えたくなるが、それは誤りであることを示す例。
-/
import PositiveCones.Tilting

namespace PositiveCones
open ExteriorAlgebra

variable {n : ℕ}

theorem ofFn_orderEmbOfFin (s : Finset (Fin n)) :
    List.ofFn (s.orderEmbOfFin rfl) = s.sort := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp [Finset.orderEmbOfFin_apply]

/-- 添字が増加順に並んだ生成元の積は基底 `θ_T` そのもの。 -/
theorem prod_sorted {L : List (Fin n)} (hnd : L.Nodup) (hs : L.Pairwise (· ≤ ·)) :
    (L.map ι').prod = Bs n L.toFinset := by
  rw [B_eq_prod, ofFn_orderEmbOfFin, (List.toFinset_sort _ hnd).2 hs]

theorem coeff_prod_sorted (T : Finset (Fin n)) {L : List (Fin n)} (hnd : L.Nodup)
    (hs : L.Pairwise (· ≤ ·)) : coeff T (L.map ι').prod = if L.toFinset = T then 1 else 0 := by
  rw [prod_sorted hnd hs, coeff_B]

namespace Ex65

local notation "Λ" => Grassmann 3

/-- `z = θ_1 - θ_1 θ_3` -/
noncomputable def z : Λ := ι' 0 - ι' 0 * ι' 2
/-- `w = θ_2` -/
noncomputable def w : Λ := ι' 1

theorem z_mul_w : z * w = ι' 0 * ι' 1 + ι' 0 * ι' 1 * ι' 2 := by
  have : ι' (n := 3) 2 * ι' 1 = -(ι' 1 * ι' 2) := ι'_anticomm _ _
  rw [z, w, sub_mul, mul_assoc (ι' 0) (ι' 2), this, mul_neg, sub_neg_eq_add, mul_assoc]

theorem w_mul_z : w * z = -(ι' 0 * ι' 1) + ι' 0 * ι' 1 * ι' 2 := by
  have : ι' (n := 3) 1 * ι' 0 = -(ι' 0 * ι' 1) := ι'_anticomm _ _
  rw [z, w, mul_sub, ← mul_assoc, this, neg_mul, sub_neg_eq_add]

/-- 汎関数 `f` = `θ_1`, `θ_2`, `θ_1θ_2θ_3` の係数の和。 -/
noncomputable def f : Λ →ₗ[ℝ] ℝ := coeff {0} + coeff {1} + coeff {0, 1, 2}

theorem f_list (L : List (Fin 3)) (hnd : L.Nodup) (hs : L.Pairwise (· ≤ ·)) :
    f (L.map ι').prod = (if L.toFinset = {0} then 1 else 0) + (if L.toFinset = {1} then 1 else 0)
      + (if L.toFinset = {0, 1, 2} then 1 else 0) := by
  simp only [f, LinearMap.add_apply, coeff_prod_sorted _ hnd hs]

theorem f_0 : f (ι' 0) = 1 := by
  have := f_list [0] (by decide) (by decide)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at this
  rw [this, if_pos (by decide), if_neg (by decide), if_neg (by decide)]; norm_num

theorem f_1 : f (ι' 1) = 1 := by
  have := f_list [1] (by decide) (by decide)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at this
  rw [this, if_neg (by decide), if_pos (by decide), if_neg (by decide)]; norm_num

theorem f_02 : f (ι' 0 * ι' 2) = 0 := by
  have := f_list [0, 2] (by decide) (by decide)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at this
  rw [this, if_neg (by decide), if_neg (by decide), if_neg (by decide)]; norm_num

theorem f_01 : f (ι' 0 * ι' 1) = 0 := by
  have := f_list [0, 1] (by decide) (by decide)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at this
  rw [this, if_neg (by decide), if_neg (by decide), if_neg (by decide)]; norm_num

theorem f_012 : f (ι' 0 * ι' 1 * ι' 2) = 1 := by
  have := f_list [0, 1, 2] (by decide) (by decide)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    ← mul_assoc] at this
  rw [this, if_neg (by decide), if_neg (by decide), if_pos (by decide)]; norm_num

theorem f_z : f z = 1 := by rw [z, map_sub, f_0, f_02, sub_zero]
theorem f_w : f w = 1 := f_1
theorem f_zw : f (z * w) = 1 := by rw [z_mul_w, map_add, f_01, f_012, zero_add]
theorem f_wz : f (w * z) = 1 := by rw [w_mul_z, map_add, map_neg, f_01, f_012, neg_zero, zero_add]

/-- 生成元 `g 0 = z`, `g 1 = w`。 -/
noncomputable def g : Fin 2 → Λ := ![z, w]

/-- 語 -/
noncomputable def W (l : List (Fin 2)) : Λ := (l.map g).prod

theorem g_mul_mul_g (a : Fin 2) (X : Λ) : g a * X * g a = 0 := by
  fin_cases a
  · show z * X * z = 0
    have : z * X * z = ι' 0 * ((1 - ι' 2) * X) * ι' 0 * (1 - ι' 2) := by
      simp only [z, mul_sub, sub_mul, mul_one, one_mul, mul_assoc]
    rw [this, ι'_mul_mul_ι', zero_mul]
  · exact ι'_mul_mul_ι' _ _

theorem W_eq_zero_of_not_nodup {l : List (Fin 2)} (h : ¬ l.Nodup) : W l = 0 := by
  induction l with
  | nil => exact absurd List.nodup_nil h
  | cons a l ih =>
    rw [List.nodup_cons] at h
    simp only [W, List.map_cons, List.prod_cons] at ih ⊢
    by_cases ha : a ∈ l
    · obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
      simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
      rw [← mul_assoc, ← mul_assoc, g_mul_mul_g, zero_mul]
    · rw [ih (fun hl => h ⟨ha, hl⟩), mul_zero]

/-- `z, w` の 3 つの積はすべて `0`。 -/
theorem word_three_eq_zero (l : List (Fin 2)) (hl : l.length = 3) : W l = 0 := by
  apply W_eq_zero_of_not_nodup
  intro hnd
  have := hnd.length_le_card
  simp at this
  omega

/-- `G = {z, w, zw, wz}`（相異なる添字の空でない語の全体）。 -/
def G : Set Λ := {x | ∃ l : List (Fin 2), l.Nodup ∧ l ≠ [] ∧ x = W l}

theorem G_eq : G = {z, w, z * w, w * z} := by
  ext x
  simp only [G, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨l, hnd, hne, rfl⟩
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    · exact absurd rfl hne
    · fin_cases a <;> simp [W, g]
    · fin_cases a <;> fin_cases b <;> simp [W, g] at hnd ⊢
    · exfalso
      have := hnd.length_le_card
      simp at this
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨[0], by decide, by simp, by simp [W, g]⟩
    · exact ⟨[1], by decide, by simp, by simp [W, g]⟩
    · exact ⟨[0, 1], by decide, by simp, by simp [W, g]⟩
    · exact ⟨[1, 0], by decide, by simp, by simp [W, g]⟩

theorem G_mul : ∀ a ∈ G, ∀ b ∈ G, a * b ∈ G ∨ a * b = 0 := by
  rintro _ ⟨l, hl, hl0, rfl⟩ _ ⟨m, hm, hm0, rfl⟩
  have : W l * W m = W (l ++ m) := by simp [W]
  rw [this]
  by_cases h : (l ++ m).Nodup
  · exact Or.inl ⟨_, h, by simp [hl0], rfl⟩
  · exact Or.inr (W_eq_zero_of_not_nodup h)

theorem f_pos : ∀ a ∈ G, 0 < f a := by
  rw [G_eq]
  rintro a (rfl | rfl | rfl | rfl)
  · rw [f_z]; norm_num
  · rw [f_w]; norm_num
  · rw [f_zw]; norm_num
  · rw [f_wz]; norm_num

/-- `z, w, zw, wz` の張る凸錐（ℝ-cone）。 -/
noncomputable def ex65Cone : RCone Λ := coneOf G G_mul f f_pos

/-- **論文 Example 5.5** のまとめ: `z, w` はどちらも正で、線形部分 `θ_1, θ_2` は一次独立、
しかも `zw ≠ 0`。 -/
theorem ex65_main :
    z ∈ ex65Cone ∧ w ∈ ex65Cone ∧ z * w ∈ ex65Cone ∧ w * z ∈ ex65Cone ∧ z * w ≠ 0 ∧
      LinearIndependent ℝ ![(Pi.single 0 1 : Fin 3 → ℝ), Pi.single 1 1] := by
  have hG : ∀ x ∈ ({z, w, z * w, w * z} : Set Λ), x ∈ ex65Cone := fun x hx =>
    subset_coneOf _ _ _ _ (G_eq ▸ hx)
  refine ⟨hG _ (by simp), hG _ (by simp), hG _ (by simp), hG _ (by simp), ?_, ?_⟩
  · intro h; have := f_zw; rw [h, map_zero] at this; norm_num at this
  · rw [LinearIndependent.pair_iff]
    intro s t hst
    have h0 := congrFun hst 0
    have h1 := congrFun hst 1
    simp at h0 h1
    exact ⟨h0, h1⟩

end Ex65

end PositiveCones
