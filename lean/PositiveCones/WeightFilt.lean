/-
# 重み付きフィルトレーションと係数の道具（Problem 2 = `δ(n)` の下界・上界の準備）

* `coeff_mul_expand` : 係数 `θ_T` の積の展開。
* `coeff_word_ne_zero` : 生成元の積（語）の係数が `0` でなければ、添字は相異なり集合は `T`。
* `coeff_B_mul_B_ne_zero` : `θ_S θ_{S'}` の `θ_T` の係数が `0` でなければ `S, S'` は交わらず `S ∪ S' = T`。
* 重み `wt Σ T = |T| + |T ∩ Σ|` と、`G_w = {x | wt T < w ⇒ (θ_T の係数) = 0}`（`Gw`）。
  `G_a G_b ⊆ G_{a+b}`（`Gw_mul`）。
* 生成元の集合 `U` を消す準同型 `σU U`。
* 実数パラメータ `ε` について係数が連続な族（`Cts`）は積で閉じる。
-/
import PositiveCones.Delta

namespace PositiveCones
open ExteriorAlgebra Module

variable {n : ℕ}

/-! ## 基底展開 -/

theorem sum_coeff (x : Grassmann n) : x = ∑ S, coeff S x • Bs n S := by
  have := (Bs n).sum_repr x
  simp only [coeff, Basis.coord_apply]
  exact this.symm

theorem coeff_mul_expand (T : Finset (Fin n)) (x y : Grassmann n) :
    coeff T (x * y) =
      ∑ S, ∑ S', coeff S x * coeff S' y * coeff T (Bs n S * Bs n S') := by
  conv_lhs => rw [sum_coeff x, sum_coeff y]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_comm]

theorem eq_zero_of_coeff (x : Grassmann n) (h : ∀ T, coeff T x = 0) : x = 0 := by
  rw [sum_coeff x]; simp [h]

/-! ## 語（生成元の積） -/

theorem prod_eq_zero_of_not_nodup : ∀ {L : List (Fin n)}, ¬ L.Nodup → (L.map ι').prod = 0
  | [], h => absurd List.nodup_nil h
  | a :: L, h => by
    rw [List.nodup_cons] at h
    by_cases ha : a ∈ L
    · obtain ⟨L1, L2, rfl⟩ := List.append_of_mem ha
      simp only [List.map_cons, List.prod_cons, List.map_append, List.prod_append]
      rw [show ι' a * ((L1.map ι').prod * (ι' a * (L2.map ι').prod)) =
          ι' a * (L1.map ι').prod * ι' a * (L2.map ι').prod by noncomm_ring, ι'_mul_mul_ι',
        zero_mul]
    · have hL : ¬ L.Nodup := fun hL => h ⟨ha, hL⟩
      simp only [List.map_cons, List.prod_cons, prod_eq_zero_of_not_nodup hL, mul_zero]

theorem word_eq_pm_B {L : List (Fin n)} (hL : L.Nodup) :
    (L.map ι').prod = Bs n L.toFinset ∨ (L.map ι').prod = -Bs n L.toFinset := by
  set s := L.toFinset
  have hperm : L.Perm (List.ofFn (s.orderEmbOfFin rfl)) := by
    apply List.perm_of_nodup_nodup_toFinset_eq hL
    · exact List.nodup_ofFn.mpr (s.orderEmbOfFin rfl).injective
    · ext x; simp only [List.mem_toFinset, List.mem_ofFn, exists_oe_iff, s]
  rw [B_eq_prod]
  exact prod_perm_sign hperm

theorem coeff_word_ne_zero {T : Finset (Fin n)} {L : List (Fin n)}
    (h : coeff T (L.map ι').prod ≠ 0) : L.Nodup ∧ L.toFinset = T := by
  by_cases hL : L.Nodup
  · refine ⟨hL, ?_⟩
    by_contra hne
    rcases word_eq_pm_B hL with e | e <;> rw [e] at h <;> simp [coeff_B, hne] at h
  · exact absurd (by rw [prod_eq_zero_of_not_nodup hL, map_zero]) h

theorem B_eq_sort (S : Finset (Fin n)) : Bs n S = ((S.sort).map ι').prod := by
  rw [B_eq_prod]
  congr 2
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp [Finset.orderEmbOfFin_apply]

theorem coeff_B_mul_B_ne_zero {T S S' : Finset (Fin n)}
    (h : coeff T (Bs n S * Bs n S') ≠ 0) : Disjoint S S' ∧ S ∪ S' = T := by
  rw [B_eq_sort S, B_eq_sort S', ← List.prod_append, ← List.map_append] at h
  obtain ⟨hnd, hT⟩ := coeff_word_ne_zero h
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro a haS haS'
    have := (List.nodup_append.1 hnd).2.2 a (by simpa using haS) a (by simpa using haS')
    exact this rfl
  · rw [← hT, List.toFinset_append]
    simp

/-! ## 重み付きフィルトレーション -/

/-- 重み `|T| + |T ∩ Σ|`（特別な生成元 `Σ` は重み `2`、他は `1`）。 -/
def wt (Sig T : Finset (Fin n)) : ℕ := T.card + (T ∩ Sig).card

theorem wt_union {Sig S S' : Finset (Fin n)} (h : Disjoint S S') :
    wt Sig (S ∪ S') = wt Sig S + wt Sig S' := by
  unfold wt
  rw [Finset.card_union_of_disjoint h, Finset.union_inter_distrib_right,
    Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left Finset.inter_subset_left
      (Finset.disjoint_of_subset_right Finset.inter_subset_left h))]
  ring

theorem wt_le (Sig T : Finset (Fin n)) : wt Sig T ≤ T.card + Sig.card :=
  Nat.add_le_add_left (Finset.card_le_card Finset.inter_subset_right) _

/-- `G_w = {x | wt T < w ⇒ (θ_T の係数) = 0}`。 -/
def Gw (Sig : Finset (Fin n)) (w : ℕ) : Submodule ℝ (Grassmann n) where
  carrier := {x | ∀ T, wt Sig T < w → coeff T x = 0}
  zero_mem' := by intro T _; simp
  add_mem' := by
    intro x y hx hy T hT
    rw [map_add, hx T hT, hy T hT, add_zero]
  smul_mem' := by
    intro c x hx T hT
    rw [map_smul, hx T hT, smul_zero]

variable {Sig : Finset (Fin n)}

theorem Gw_antitone {a b : ℕ} (h : a ≤ b) {x : Grassmann n} (hx : x ∈ Gw Sig b) : x ∈ Gw Sig a :=
  fun T hT => hx T (by omega)

theorem Gw_mul {a b : ℕ} {x y : Grassmann n} (hx : x ∈ Gw Sig a) (hy : y ∈ Gw Sig b) :
    x * y ∈ Gw Sig (a + b) := by
  intro T hT
  rw [coeff_mul_expand]
  refine Finset.sum_eq_zero fun S _ => Finset.sum_eq_zero fun S' _ => ?_
  by_cases hS : wt Sig S < a
  · rw [hx S hS]; ring
  by_cases hS' : wt Sig S' < b
  · rw [hy S' hS']; ring
  by_cases hc : coeff T (Bs n S * Bs n S') = 0
  · rw [hc, mul_zero]
  obtain ⟨hd, rfl⟩ := coeff_B_mul_B_ne_zero hc
  rw [wt_union hd] at hT
  omega

theorem one_mem_Gw_zero : (1 : Grassmann n) ∈ Gw Sig 0 := fun T hT => absurd hT (Nat.not_lt_zero _)

theorem list_prod_mem_Gw {w : ℕ} :
    ∀ {l : List (Grassmann n)}, (∀ a ∈ l, a ∈ Gw Sig w) → l.prod ∈ Gw Sig (w * l.length)
  | [], _ => by simpa using one_mem_Gw_zero
  | a :: l, h => by
    rw [List.prod_cons, List.length_cons, show w * (l.length + 1) = w + w * l.length by ring]
    exact Gw_mul (h a (by simp)) (list_prod_mem_Gw fun b hb => h b (List.mem_cons_of_mem a hb))

theorem Gw_eq_zero {w : ℕ} (hw : n + Sig.card < w) {x : Grassmann n} (hx : x ∈ Gw Sig w) :
    x = 0 := by
  apply eq_zero_of_coeff
  intro T
  apply hx T
  have := wt_le Sig T
  have := Finset.card_le_univ T
  simp only [Fintype.card_fin] at this
  omega

/-! ## 生成元の集合 `U` を消す準同型 -/

/-- `U` に属する座標を `0` にする射影。 -/
noncomputable def killU (U : Finset (Fin n)) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun v i := if i ∈ U then 0 else v i
  map_add' v w := by funext i; by_cases h : i ∈ U <;> simp [h]
  map_smul' c v := by funext i; by_cases h : i ∈ U <;> simp [h]

theorem killU_single (U : Finset (Fin n)) (i : Fin n) :
    killU U (Pi.single i 1) = if i ∈ U then 0 else Pi.single i 1 := by
  funext k
  simp only [killU, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hi : i ∈ U <;> by_cases hk : k = i
  · subst hk; simp [hi]
  · simp [hi, hk, Pi.single_apply]
  · subst hk; simp [hi]
  · simp [hi, hk, Pi.single_apply]

noncomputable def σU (U : Finset (Fin n)) : Grassmann n →ₐ[ℝ] Grassmann n :=
  ExteriorAlgebra.map (killU U)

theorem σU_ι' (U : Finset (Fin n)) (i : Fin n) : σU U (ι' i) = if i ∈ U then 0 else ι' i := by
  simp only [σU, ι', ExteriorAlgebra.map_apply_ι, killU_single]
  split_ifs <;> simp

theorem σU_word (U : Finset (Fin n)) (L : List (Fin n)) :
    σU U (L.map ι').prod = if ∀ i ∈ L, i ∉ U then (L.map ι').prod else 0 := by
  rw [map_list_prod, List.map_map]
  split_ifs with h
  · congr 1
    apply List.map_congr_left
    intro i hi
    simp only [Function.comp_apply, σU_ι', if_neg (h i hi)]
  · push Not at h
    obtain ⟨i, hi, hiU⟩ := h
    apply List.prod_eq_zero
    exact List.mem_map.2 ⟨i, hi, by simp [σU_ι', hiU]⟩

theorem coeff_σU (T U : Finset (Fin n)) (x : Grassmann n) :
    coeff T (σU U x) = if Disjoint T U then coeff T x else 0 := by
  have key : (coeff T).comp (σU U).toLinearMap = if Disjoint T U then coeff T else 0 := by
    apply (Bs n).ext
    intro s
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [B_eq_sort s, σU_word]
    by_cases hd : ∀ i ∈ s.sort, i ∉ U
    · rw [if_pos hd]
      by_cases hT : Disjoint T U
      · simp [hT]
      · rw [if_neg hT, LinearMap.zero_apply, ← B_eq_sort, coeff_B, if_neg]
        rintro rfl
        apply hT
        rw [Finset.disjoint_left]
        intro a ha
        exact hd a (by simpa using ha)
    · rw [if_neg hd, map_zero]
      by_cases hT : Disjoint T U
      · rw [if_pos hT, ← B_eq_sort, coeff_B, if_neg]
        rintro rfl
        apply hd
        intro i hi
        exact Finset.disjoint_left.1 hT (by simpa using hi)
      · simp [hT]
  have := LinearMap.congr_fun key x
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at this
  rw [this]; split_ifs <;> rfl

theorem σU_mem_Gw {U : Finset (Fin n)} {w : ℕ} {x : Grassmann n} (hx : x ∈ Gw Sig w) :
    σU U x ∈ Gw Sig w := by
  intro T hT
  rw [coeff_σU]
  split_ifs
  · exact hx T hT
  · rfl

/-! ## パラメータについて連続な族 -/

/-- 各係数が `ε` について連続な族。 -/
def Cts (F : ℝ → Grassmann n) : Prop := ∀ T, Continuous fun ε => coeff T (F ε)

theorem Cts.const (x : Grassmann n) : Cts fun _ => x := fun _ => continuous_const

theorem Cts.affine (x y : Grassmann n) : Cts fun ε => x + ε • y := by
  intro T
  simp only [map_add, map_smul, smul_eq_mul]
  fun_prop

theorem Cts.mul {F G : ℝ → Grassmann n} (hF : Cts F) (hG : Cts G) : Cts fun ε => F ε * G ε := by
  intro T
  have e : (fun ε => coeff T (F ε * G ε)) = fun ε =>
      ∑ S, ∑ S', coeff S (F ε) * coeff S' (G ε) * coeff T (Bs n S * Bs n S') :=
    funext fun ε => coeff_mul_expand T _ _
  rw [e]
  refine continuous_finsetSum _ fun S _ => continuous_finsetSum _ fun S' _ => ?_
  exact ((hF S).mul (hG S')).mul continuous_const

theorem Cts.one : Cts fun _ => (1 : Grassmann n) := Cts.const 1

theorem Cts.list_prod {ι : Type*} (b : ι → ℝ → Grassmann n) (hb : ∀ i, Cts (b i)) :
    ∀ L : List ι, Cts fun ε => (L.map fun i => b i ε).prod
  | [] => by simpa using Cts.one
  | i :: L => by
    have e : (fun ε => ((i :: L).map fun j => b j ε).prod) =
        fun ε => b i ε * (L.map fun j => b j ε).prod := by
      funext ε; rw [List.map_cons, List.prod_cons]
    rw [e]
    exact (hb i).mul (Cts.list_prod b hb L)

end PositiveCones
