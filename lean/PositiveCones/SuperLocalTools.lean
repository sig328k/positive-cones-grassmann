/-
# Problem 3 の準備: Grassmann 代数の係数の道具

* `coeff_scale` : 生成元を `θ_j ↦ d_j θ_j` と拡大する準同型で、係数 `θ_T` は `∏_{j∈T} d_j` 倍。
* `Supp L` : 生成元の集合 `L` の中だけで書ける元。
* `coeff_mul_supp` : `L` の生成元がすべて `H` の生成元より小さいとき、`L` で書ける `y` と
  `H` で書ける `w` について `θ_{T ∪ T'}` の係数は積に分かれる。
* `embL` : 単調な添字の埋め込み `Fin n → Fin N` が誘導する写像と、その係数。
-/
import PositiveCones.DeltaUpper

namespace PositiveCones
open ExteriorAlgebra Module

variable {N : ℕ}

/-! ## 拡大写像 -/

/-- 対角な線形写像 `e_j ↦ d_j e_j`。 -/
noncomputable def scaleL (d : Fin N → ℝ) : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) where
  toFun v j := d j * v j
  map_add' v w := by funext j; simp [mul_add]
  map_smul' c v := by funext j; simp; ring

theorem map_scale_ι' (d : Fin N → ℝ) (j : Fin N) :
    ExteriorAlgebra.map (scaleL d) (ι' j) = d j • ι' j := by
  simp only [ι', map_apply_ι, ← map_smul]
  congr 1
  funext k
  simp only [scaleL, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs with h <;> simp [h]

theorem list_prod_smul_map {A : Type*} [Ring A] [Algebra ℝ A] {α : Type*} (c : α → ℝ) (f : α → A) :
    ∀ L : List α, (L.map fun a => c a • f a).prod = (L.map c).prod • (L.map f).prod
  | [] => by simp
  | a :: L => by
    simp only [List.map_cons, List.prod_cons, list_prod_smul_map c f L, smul_mul_smul_comm]

theorem map_scale_B (d : Fin N → ℝ) (S : Finset (Fin N)) :
    ExteriorAlgebra.map (scaleL d) (Bs N S) = (∏ j ∈ S, d j) • Bs N S := by
  rw [B_eq_sort, map_list_prod, List.map_map]
  have : (ExteriorAlgebra.map (scaleL d)) ∘ ι' = fun j => d j • ι' j := by
    funext j; exact map_scale_ι' d j
  rw [this, list_prod_smul_map, ← B_eq_sort]
  congr 1
  rw [← Finset.prod_map_toList]
  exact List.Perm.prod_eq (List.Perm.map _ ((Finset.sort_perm_toList _ _).trans
    (List.Perm.refl _)))

theorem coeff_scale (d : Fin N → ℝ) (T : Finset (Fin N)) (y : Grassmann N) :
    coeff T (ExteriorAlgebra.map (scaleL d) y) = (∏ j ∈ T, d j) * coeff T y := by
  conv_lhs => rw [sum_coeff y]
  simp only [map_sum, map_smul, map_scale_B, smul_smul, coeff_B, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single T]
  · simp; ring
  · intro S _ hS; rw [if_neg hS]
  · simp

/-! ## 生成元の部分集合で書ける元 -/

/-- `L` の生成元だけで書ける元。 -/
def Supp (L : Finset (Fin N)) : Submodule ℝ (Grassmann N) where
  carrier := {y | ∀ S, ¬ S ⊆ L → coeff S y = 0}
  zero_mem' := by intro S _; simp
  add_mem' := by intro x y hx hy S hS; rw [map_add, hx S hS, hy S hS, add_zero]
  smul_mem' := by intro c x hx S hS; rw [map_smul, hx S hS, smul_zero]

variable {L H : Finset (Fin N)}

theorem B_mem_Supp {S : Finset (Fin N)} (hS : S ⊆ L) : Bs N S ∈ Supp L := by
  intro T hT; rw [coeff_B, if_neg]; rintro rfl; exact hT hS

theorem one_mem_Supp : (1 : Grassmann N) ∈ Supp L := by
  have : (1 : Grassmann N) = Bs N ∅ := by rw [B_eq_prod]; simp
  rw [this]; exact B_mem_Supp (Finset.empty_subset _)

theorem ι'_mem_Supp {j : Fin N} (hj : j ∈ L) : ι' j ∈ Supp L := by
  rw [ι'_eq_B]; exact B_mem_Supp (Finset.singleton_subset_iff.2 hj)

theorem mul_mem_Supp {x y : Grassmann N} (hx : x ∈ Supp L) (hy : y ∈ Supp L) : x * y ∈ Supp L := by
  intro T hT
  rw [coeff_mul_expand]
  refine Finset.sum_eq_zero fun S _ => Finset.sum_eq_zero fun S' _ => ?_
  by_cases hS : S ⊆ L
  · by_cases hS' : S' ⊆ L
    · by_cases hc : coeff T (Bs N S * Bs N S') = 0
      · rw [hc, mul_zero]
      · obtain ⟨_, rfl⟩ := coeff_B_mul_B_ne_zero hc
        exact absurd (Finset.union_subset hS hS') hT
    · rw [hy S' hS']; ring
  · rw [hx S hS]; ring

theorem pow_mem_Supp {x : Grassmann N} (hx : x ∈ Supp L) (k : ℕ) : x ^ k ∈ Supp L := by
  induction k with
  | zero => rw [pow_zero]; exact one_mem_Supp
  | succ k ih => rw [pow_succ]; exact mul_mem_Supp ih hx

theorem list_prod_mem_Supp : ∀ {l : List (Grassmann N)}, (∀ a ∈ l, a ∈ Supp L) → l.prod ∈ Supp L
  | [], _ => by simpa using one_mem_Supp
  | a :: l, h => by
    rw [List.prod_cons]
    exact mul_mem_Supp (h a (by simp)) (list_prod_mem_Supp fun b hb => h b (by simp [hb]))

/-- `L < H` のとき、`L` の部分集合 `S` と `H` の部分集合 `S'` について `θ_S θ_{S'} = θ_{S ∪ S'}`。 -/
theorem B_mul_B_of_lt (hLH : ∀ a ∈ L, ∀ b ∈ H, a < b) {S S' : Finset (Fin N)} (hS : S ⊆ L)
    (hS' : S' ⊆ H) : Bs N S * Bs N S' = Bs N (S ∪ S') := by
  rw [B_eq_sort S, B_eq_sort S', ← List.prod_append, ← List.map_append, prod_sorted]
  · congr 1; ext a; simp
  · rw [List.nodup_append]
    refine ⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _, ?_⟩
    intro a ha b hb hab
    subst hab
    have := hLH a (hS (by simpa using ha)) a (hS' (by simpa using hb))
    exact lt_irrefl _ this
  · rw [List.pairwise_append]
    refine ⟨Finset.pairwise_sort _ _, Finset.pairwise_sort _ _, ?_⟩
    intro a ha b hb
    exact le_of_lt (hLH a (hS (by simpa using ha)) b (hS' (by simpa using hb)))

/-- **係数の分解**。 -/
theorem coeff_mul_supp (hLH : ∀ a ∈ L, ∀ b ∈ H, a < b) {y w : Grassmann N} (hy : y ∈ Supp L)
    (hw : w ∈ Supp H) {T T' : Finset (Fin N)} (hT : T ⊆ L) (hT' : T' ⊆ H) :
    coeff (T ∪ T') (y * w) = coeff T y * coeff T' w := by
  have hdisj : ∀ a ∈ L, a ∉ H := fun a ha hb => lt_irrefl a (hLH a ha a hb)
  rw [coeff_mul_expand, Finset.sum_eq_single T]
  · rw [Finset.sum_eq_single T']
    · rw [B_mul_B_of_lt hLH hT hT', coeff_B, if_pos rfl, mul_one]
    · intro S' _ hS'
      by_cases h : S' ⊆ H
      · rw [B_mul_B_of_lt hLH hT h, coeff_B, if_neg, mul_zero]
        intro he; apply hS'
        ext a; constructor
        · intro ha
          have : a ∈ T ∪ T' := he ▸ Finset.mem_union_right _ ha
          rcases Finset.mem_union.1 this with h1 | h1
          · exact absurd (h ha) (hdisj a (hT h1))
          · exact h1
        · intro ha
          have : a ∈ T ∪ S' := he.symm ▸ Finset.mem_union_right _ ha
          rcases Finset.mem_union.1 this with h1 | h1
          · exact absurd (hT' ha) (hdisj a (hT h1))
          · exact h1
      · rw [hw S' h]; ring
    · simp
  · intro S _ hS
    refine Finset.sum_eq_zero fun S' _ => ?_
    by_cases h : S ⊆ L
    · by_cases h' : S' ⊆ H
      · rw [B_mul_B_of_lt hLH h h', coeff_B, if_neg, mul_zero]
        intro he; apply hS
        ext a; constructor
        · intro ha
          have : a ∈ T ∪ T' := he ▸ Finset.mem_union_left _ ha
          rcases Finset.mem_union.1 this with h1 | h1
          · exact h1
          · exact absurd (hT' h1) (hdisj a (h ha))
        · intro ha
          have : a ∈ S ∪ S' := he.symm ▸ Finset.mem_union_left _ ha
          rcases Finset.mem_union.1 this with h1 | h1
          · exact h1
          · exact absurd (h' h1) (hdisj a (hT ha))
      · rw [hw S' h']; ring
    · rw [hy S h]; ring
  · simp

/-! ## 単調な添字の埋め込み -/

variable {n : ℕ}

/-- 単調な単射 `e : Fin n → Fin N` が誘導する線形写像 `e_j ↦ e_{e(j)}`。 -/
noncomputable def embL (e : Fin n → Fin N) : (Fin n → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
  Fintype.linearCombination ℝ fun j => (Pi.single (e j) 1 : Fin N → ℝ)

theorem embL_single (e : Fin n → Fin N) (j : Fin n) : embL e (Pi.single j 1) = Pi.single (e j) 1 := by
  simp [embL, Fintype.linearCombination_apply, Pi.single_apply]

theorem map_embL_ι' (e : Fin n → Fin N) (j : Fin n) :
    ExteriorAlgebra.map (embL e) (ι' j) = ι' (e j) := by
  simp only [ι', map_apply_ι, embL_single]

theorem map_embL_B (e : Fin n → Fin N) (he : StrictMono e) (S : Finset (Fin n)) :
    ExteriorAlgebra.map (embL e) (Bs n S) = Bs N (S.map ⟨e, he.injective⟩) := by
  rw [B_eq_sort, map_list_prod, List.map_map]
  have : (ExteriorAlgebra.map (embL e)) ∘ ι' = ι' ∘ e := by
    funext j; exact map_embL_ι' e j
  rw [this, ← List.map_map, prod_sorted]
  · congr 1; ext a; simp
  · exact (Finset.sort_nodup _ _).map he.injective
  · exact (Finset.pairwise_sort _ _).map _ fun a b h => he.monotone h

theorem coeff_map_embL (e : Fin n → Fin N) (he : StrictMono e) (S : Finset (Fin n)) (y : Grassmann n) :
    coeff (S.map ⟨e, he.injective⟩) (ExteriorAlgebra.map (embL e) y) = coeff S y := by
  conv_lhs => rw [sum_coeff y]
  simp only [map_sum, map_smul, map_embL_B e he, coeff_B, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single S]
  · simp
  · intro U _ hU; rw [if_neg]; intro h; exact hU (Finset.map_injective _ h)
  · simp

theorem map_embL_mem_Supp (e : Fin n → Fin N) (he : StrictMono e) (y : Grassmann n) :
    ExteriorAlgebra.map (embL e) y ∈ Supp (Finset.univ.map ⟨e, he.injective⟩) := by
  rw [sum_coeff y]
  simp only [map_sum, map_smul, map_embL_B e he]
  exact Submodule.sum_mem _ fun S _ => Submodule.smul_mem _ _
    (B_mem_Supp (Finset.map_subset_map.2 (Finset.subset_univ _)))

end PositiveCones
