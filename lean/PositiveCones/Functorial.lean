/-
# 関手的（座標によらない）正錐には正の無限小がない（論文 Section 7, Problem 4 への部分解答）

`τ_j` を「`θ_j ↦ -θ_j`、他の生成元は固定」で定まる `Λ_n` の代数自己同型とする。

* `flip_add` : `x + τ_j x = 2 σ_j x`（`σ_j` は `θ_j ↦ 0`）。
* `inter_maxIdeal_of_flip_invariant` : 正錐 `P` がすべての `τ_j` で保たれるなら `P ∩ 𝔪 = {0}`。
* `inter_maxIdeal_of_GL_invariant` : 特に `GL(V)` 不変な正錐（`ExteriorAlgebra.map g` で保たれる）は
  `P ∩ 𝔪 = {0}`。

正錐の公理 `P + P ⊆ P`, `P ∩ (-P) = {0}` しか使わない（スカラー倍で閉じることは不要）。
-/
import PositiveCones.Delta

namespace PositiveCones
open ExteriorAlgebra

variable {n : ℕ}

/-- `e_j ↦ -e_j`、他は固定する線形写像。 -/
noncomputable def flipL (j : Fin n) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  LinearMap.id - (2 : ℝ) • (LinearMap.single ℝ (fun _ => ℝ) j).comp (LinearMap.proj j)

theorem flipL_single (j i : Fin n) :
    flipL j (Pi.single i 1) = if i = j then -Pi.single i 1 else Pi.single i 1 := by
  ext k
  by_cases hij : i = j
  · subst hij; by_cases hk : k = i
    · subst hk; simp [flipL]; norm_num
    · simp [flipL, hk]
  · simp [flipL, hij, Pi.single_apply]

/-- `θ_j ↦ -θ_j` で定まる代数準同型 `τ_j`。 -/
noncomputable def τf (j : Fin n) : Grassmann n →ₐ[ℝ] Grassmann n := ExteriorAlgebra.map (flipL j)

theorem τf_ι' (j i : Fin n) : τf j (ι' i) = if i = j then -ι' i else ι' i := by
  simp only [τf, ι', ExteriorAlgebra.map_apply_ι, flipL_single]
  split_ifs <;> simp

theorem τf_B (j : Fin n) (s : Finset (Fin n)) :
    τf j (Bs n s) = if j ∈ s then -Bs n s else Bs n s := by
  rw [B_eq_prod, map_list_prod, List.map_map]
  have hnd : (List.ofFn (s.orderEmbOfFin rfl)).Nodup :=
    List.nodup_ofFn.2 (s.orderEmbOfFin rfl).injective
  split_ifs with h
  · -- ちょうど 1 つの因子だけ符号が変わる
    obtain ⟨L1, L2, hL⟩ : ∃ L1 L2, List.ofFn (s.orderEmbOfFin rfl) = L1 ++ j :: L2 := by
      apply List.append_of_mem
      simp only [List.mem_ofFn, exists_oe_iff]; exact h
    rw [hL] at hnd ⊢
    have hj1 : j ∉ L1 := fun hm => by
      exact (List.nodup_append.1 hnd).2.2 j hm j List.mem_cons_self rfl
    have hj2 : j ∉ L2 := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
    have e1 : L1.map ((τf j) ∘ ι') = L1.map ι' := by
      apply List.map_congr_left; intro i hi
      simp only [Function.comp_apply, τf_ι']; rw [if_neg]; rintro rfl; exact hj1 hi
    have e2 : L2.map ((τf j) ∘ ι') = L2.map ι' := by
      apply List.map_congr_left; intro i hi
      simp only [Function.comp_apply, τf_ι']; rw [if_neg]; rintro rfl; exact hj2 hi
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, e1, e2,
      Function.comp_apply, τf_ι']
    simp
  · congr 1
    apply List.map_congr_left
    intro i hi
    simp only [Function.comp_apply, τf_ι']
    rw [if_neg]
    rintro rfl
    simp only [List.mem_ofFn, exists_oe_iff] at hi
    exact h hi

/-- 鍵となる恒等式 `x + τ_j x = 2 σ_j x`。 -/
theorem flip_add (j : Fin n) (x : Grassmann n) : x + τf j x = (2 : ℝ) • σk j x := by
  have key : (LinearMap.id + (τf j).toLinearMap : Grassmann n →ₗ[ℝ] Grassmann n) =
      (2 : ℝ) • (σk j).toLinearMap := by
    apply (Bs n).ext
    intro s
    simp only [LinearMap.add_apply, LinearMap.id_apply, AlgHom.toLinearMap_apply, τf_B,
      LinearMap.smul_apply, σk_B]
    split_ifs
    · simp
    · rw [two_smul]
  have := LinearMap.congr_fun key x
  simpa using this

theorem σk_σk (j : Fin n) (x : Grassmann n) : σk j (σk j x) = σk j x := by
  have : (σk j).comp (σk j) = σk j := by
    apply ExteriorAlgebra.hom_ext
    apply (Pi.basisFun ℝ (Fin n)).ext
    intro i
    simp only [AlgHom.comp_toLinearMap, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      Pi.basisFun_apply]
    change σk j (σk j (ι' i)) = σk j (ι' i)
    by_cases h : i = j
    · rw [σk_ι', if_pos h, map_zero]
    · rw [σk_ι', if_neg h, σk_ι', if_neg h]
  exact congrArg (fun φ : Grassmann n →ₐ[ℝ] Grassmann n => φ x) this

theorem σk_comm (j k : Fin n) (x : Grassmann n) : σk j (σk k x) = σk k (σk j x) := by
  have : (σk j).comp (σk k) = (σk k).comp (σk j) := by
    apply ExteriorAlgebra.hom_ext
    apply (Pi.basisFun ℝ (Fin n)).ext
    intro i
    simp only [AlgHom.comp_toLinearMap, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      Pi.basisFun_apply]
    change σk j (σk k (ι' i)) = σk k (σk j (ι' i))
    by_cases hk : i = k
    · rw [σk_ι' k i, if_pos hk, map_zero]
      by_cases hj : i = j
      · rw [σk_ι' j i, if_pos hj, map_zero]
      · rw [σk_ι' j i, if_neg hj, σk_ι', if_pos hk]
    · rw [σk_ι' k i, if_neg hk]
      by_cases hj : i = j
      · rw [σk_ι' j i, if_pos hj, map_zero]
      · rw [σk_ι' j i, if_neg hj, σk_ι', if_neg hk]
  exact congrArg (fun φ : Grassmann n →ₐ[ℝ] Grassmann n => φ x) this

theorem algebraMapInv_σk (j : Fin n) (x : Grassmann n) :
    algebraMapInv (σk j x) = algebraMapInv x := by
  rw [← coeff_empty_eq, ← coeff_empty_eq, coeff_σk, if_neg (Finset.notMem_empty j)]

/-- どの `σ_j` でも固定され、body が `0` なら `0`。 -/
theorem eq_zero_of_fixed_all {x : Grassmann n} (hx : ∀ j, σk j x = x)
    (hb : algebraMapInv x = 0) : x = 0 := by
  apply (Bs n).ext_elem
  intro T
  simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  change coeff T x = 0
  rcases Finset.eq_empty_or_nonempty T with rfl | ⟨j, hj⟩
  · rw [coeff_empty_eq, hb]
  · exact coeff_eq_zero_of_fixed hj (hx j)

/-- **主定理**: 正錐 `P ⊆ Λ_n` がすべての符号反転 `τ_j` で保たれるなら、`P ∩ 𝔪 = {0}`。 -/
theorem inter_maxIdeal_of_flip_invariant (P : PositiveCone (Grassmann n))
    (hP : ∀ j, ∀ x ∈ P, τf j x ∈ P) {x : Grassmann n} (hxP : x ∈ P)
    (hxm : x ∈ maxIdeal n) : x = 0 := by
  classical
  have hb : algebraMapInv x = 0 := RingHom.mem_ker.1 hxm
  -- U の外の生成元を含まない元についての帰納法
  suffices H : ∀ U : Finset (Fin n), ∀ y ∈ P, (∀ j, j ∉ U → σk j y = y) →
      algebraMapInv y = 0 → y = 0 by
    exact H Finset.univ x hxP (fun j hj => absurd (Finset.mem_univ j) hj) hb
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro y _ hy hyb
    exact eq_zero_of_fixed_all (fun j => hy j (Finset.notMem_empty j)) hyb
  | insert a U _ ih =>
    intro y hyP hy hyb
    -- z = y + τ_a y = 2 σ_a y ∈ P は U の外の生成元を含まない
    set z := y + τf a y with hz
    have hzP : z ∈ P := P.add_mem hyP (hP a y hyP)
    have hz2 : z = (2 : ℝ) • σk a y := flip_add a y
    have hzfix : ∀ j, j ∉ U → σk j z = z := by
      intro j hj
      rw [hz2, map_smul]
      congr 1
      by_cases hja : j = a
      · subst hja; exact σk_σk j y
      · rw [σk_comm, hy j (by simp [hja, hj])]
    have hzb : algebraMapInv z = 0 := by
      rw [hz2, map_smul, algebraMapInv_σk, hyb, smul_zero]
    have hz0 : z = 0 := ih z hzP hzfix hzb
    have hσ : σk a y = 0 := by
      rw [hz2] at hz0
      exact (smul_eq_zero.1 hz0).resolve_left two_ne_zero
    -- すると τ_a y = -y ∈ P
    have hτ : τf a y = -y := by
      have h := flip_add a y
      rw [hσ, smul_zero] at h
      exact eq_neg_of_add_eq_zero_right h
    have hneg : -y ∈ P := hτ ▸ hP a y hyP
    exact P.pointed hyP hneg

theorem flipL_flipL (j : Fin n) (v : Fin n → ℝ) : flipL j (flipL j v) = v := by
  ext k
  by_cases hk : k = j
  · subst hk; simp [flipL]; ring
  · simp [flipL, hk]

/-- `flipL j` を線形同型として。 -/
noncomputable def flipE (j : Fin n) : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
  LinearEquiv.ofInvolutive (flipL j) (flipL_flipL j)

/-- **系**: `GL(V)` の作用（`ExteriorAlgebra.map g`, `g` は線形同型）で不変な正錐は
`P ∩ 𝔪 = {0}`。座標変換によらない（関手的な）順序では、無限小方向はどれも正になれない。 -/
theorem inter_maxIdeal_of_GL_invariant (P : PositiveCone (Grassmann n))
    (hP : ∀ g : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ), ∀ x ∈ P,
      ExteriorAlgebra.map (g : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) x ∈ P)
    {x : Grassmann n} (hxP : x ∈ P) (hxm : x ∈ maxIdeal n) : x = 0 :=
  inter_maxIdeal_of_flip_invariant P (fun j y hy => hP (flipE j) y hy) hxP hxm

end PositiveCones
