/-
# Problem 3: 偶の冪零元をもつ超可換局所代数（`open_problems/solutions.md` 定理 2）

`B = ℝ[x_1, …, x_m]/(x_1^{k_1}, …, x_m^{k_m})`（`k_i ≥ 1`）、`A = B ⊗ Λ_n`、
`𝔪_A = ker ε`（`ε` は `x_i, θ_j ↦ 0` の augmentation）、`N_A = Σ(k_i - 1) + ⌈n/2⌉ + 1`。

* `superlocal_nil` : (1) `y ∈ 𝔪_A` なら `y^{N_A} = 0`。
* `superlocal_upper` : (2) 任意の正錐 `P` で、`P ∩ 𝔪_A` の `N_A` 個の積は `0`。
* `superlocal_lower` : (3) `1` を含む ℝ-cone で、`x_i` と線形部分が一次独立な `1 ⊗ z_j` を含み、
  `P ∩ 𝔪_A` の `N_A - 1` 個の積 `x_1^{k_1-1} ⋯ x_m^{k_m-1}(1 ⊗ z_1 ⋯ z_r)` が `0` でないもの。

証明の方針: `A` を Grassmann 代数 `Λ_{2K+n}`（`K = Σ(k_i - 1)`）に、
`x_i ↦ Σ θ_{2p}θ_{2p+1}`（`k_i - 1` 組）、`θ_j ↦ θ_{2K+j}` で埋め込む（`ΦA`）。
単項式 `x^α θ_S` の像が線形独立（`SuperLocalRealize.lean`）なので埋め込みは単射（`ΦA_injective`）。
(1) は `Λ_{2K+n}` の冪零指数 `⌈(2K+n)/2⌉ + 1 = N_A` から、(2) は定理 A から従う。
(3) は単項式 `x^α ⊗ w`（`w` は tilting の語）の生成する錐で、正の汎関数を `Λ_{2K+n}` の係数で作る。
-/
import PositiveCones.SuperLocalRealize
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace PositiveCones
open ExteriorAlgebra Module MvPolynomial

/-! ## 代数 `A = ℝ[x_1, …, x_m]/(x_i^{k_i}) ⊗ Λ_n` -/

variable {m n : ℕ}

/-- イデアル `(x_1^{k_1}, …, x_m^{k_m})`。 -/
noncomputable abbrev Ik (k : Fin m → ℕ) : Ideal (MvPolynomial (Fin m) ℝ) :=
  Ideal.span (Set.range fun i => (X i : MvPolynomial (Fin m) ℝ) ^ k i)

/-- `B = ℝ[x_1, …, x_m]/(x_1^{k_1}, …, x_m^{k_m})`。 -/
noncomputable abbrev Bq (k : Fin m → ℕ) := MvPolynomial (Fin m) ℝ ⧸ Ik k

/-- `A = B ⊗ Λ_n`。 -/
noncomputable abbrev SA (k : Fin m → ℕ) (n : ℕ) := TensorProduct ℝ (Bq k) (Grassmann n)

/-- 単項式 `x^α ∈ B`。 -/
noncomputable def monoB (k : Fin m → ℕ) (α : Fin m →₀ ℕ) : Bq k :=
  Ideal.Quotient.mk (Ik k) (monomial α 1)

theorem monoB_eq_zero (k : Fin m → ℕ) {α : Fin m →₀ ℕ} {i : Fin m} (hi : k i ≤ α i) :
    monoB k α = 0 := by
  rw [monoB, Ideal.Quotient.eq_zero_iff_mem]
  have : (monomial α 1 : MvPolynomial (Fin m) ℝ) =
      X i ^ k i * monomial (α - Finsupp.single i (k i)) 1 := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    rw [add_tsub_cancel_of_le (Finsupp.single_le_iff.2 hi)]
  rw [this]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

theorem monoB_mul (k : Fin m → ℕ) (α β : Fin m →₀ ℕ) :
    monoB k α * monoB k β = monoB k (α + β) := by
  rw [monoB, monoB, monoB, ← map_mul, monomial_mul_monomial, one_mul]

/-- 単項式 `x^α ⊗ θ_S` は `A` を張る。 -/
theorem span_monomials (k : Fin m → ℕ) :
    Submodule.span ℝ (Set.range fun q : ((i : Fin m) → Fin (k i)) × Finset (Fin n) =>
      monoB k (Finsupp.equivFunOnFinite.symm fun i => (q.1 i : ℕ)) ⊗ₜ[ℝ] Bs n q.2) = ⊤ := by
  classical
  set V := Submodule.span ℝ (Set.range fun q : ((i : Fin m) → Fin (k i)) × Finset (Fin n) =>
      monoB k (Finsupp.equivFunOnFinite.symm fun i => (q.1 i : ℕ)) ⊗ₜ[ℝ] Bs n q.2)
  -- `B` の元は単項式の一次結合
  have hB : ∀ b : Bq k, ∀ S : Finset (Fin n), b ⊗ₜ[ℝ] Bs n S ∈ V := by
    intro b S
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [p.as_sum, map_sum, TensorProduct.sum_tmul]
    refine Submodule.sum_mem _ fun d _ => ?_
    have hmono : (Ideal.Quotient.mk (Ik k)) (monomial d (p.coeff d)) =
        p.coeff d • monoB k d := by
      rw [monoB, ← Ideal.Quotient.mkₐ_eq_mk ℝ, ← map_smul, smul_monomial, smul_eq_mul, mul_one]
    rw [hmono, ← TensorProduct.smul_tmul']
    refine Submodule.smul_mem _ _ ?_
    by_cases hd : ∀ i, d i < k i
    · apply Submodule.subset_span
      refine ⟨(fun i => ⟨d i, hd i⟩, S), ?_⟩
      simp only
      congr 2
      ext i; simp
    · push Not at hd
      obtain ⟨i, hi⟩ := hd
      rw [monoB_eq_zero k hi, TensorProduct.zero_tmul]
      exact Submodule.zero_mem _
  rw [eq_top_iff, ← TensorProduct.span_tmul_eq_top, Submodule.span_le]
  rintro _ ⟨b, y, rfl⟩
  rw [sum_coeff y, TensorProduct.tmul_sum]
  refine Submodule.sum_mem _ fun S _ => ?_
  rw [TensorProduct.tmul_smul]
  exact Submodule.smul_mem _ _ (hB b S)

/-- `A` の augmentation（body）`ε : A → ℝ`（`x_i ↦ 0`, `θ_j ↦ 0`）。 -/
noncomputable def εA (k : Fin m → ℕ) (hk : ∀ i, 1 ≤ k i) : SA k n →ₐ[ℝ] ℝ :=
  Algebra.TensorProduct.lift
    (Ideal.Quotient.liftₐ (Ik k) (aeval fun _ => (0 : ℝ)) (by
      intro a ha
      have : Ik k ≤ RingHom.ker (aeval (R := ℝ) fun _ : Fin m => (0 : ℝ)) := by
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        simp only [SetLike.mem_coe, RingHom.mem_ker, map_pow, aeval_X]
        exact zero_pow (by have := hk i; omega)
      exact (RingHom.mem_ker).1 (this ha)))
    algebraMapInv (fun _ _ => Commute.all _ _)

theorem εA_tmul (k : Fin m → ℕ) (hk : ∀ i, 1 ≤ k i) (a : MvPolynomial (Fin m) ℝ) (y : Grassmann n) :
    εA k hk (Ideal.Quotient.mk (Ik k) a ⊗ₜ[ℝ] y) = aeval (fun _ => (0 : ℝ)) a * algebraMapInv y := by
  rw [εA, Algebra.TensorProduct.lift_tmul]; rfl

/-- 極大イデアル `𝔪_A = ker ε`。 -/
noncomputable def maxIdealA (k : Fin m → ℕ) (hk : ∀ i, 1 ≤ k i) (n : ℕ) : AddSubmonoid (SA k n) :=
  (RingHom.ker (εA (n := n) k hk)).toAddSubmonoid

/-- `x_i ∈ A`。 -/
noncomputable def xA (k : Fin m → ℕ) (n : ℕ) (i : Fin m) : SA k n :=
  Ideal.Quotient.mk (Ik k) (X i) ⊗ₜ[ℝ] (1 : Grassmann n)

/-! ## `A` の `Λ_{2K+n}` への埋め込み -/

section Embed

variable {K : ℕ} (blk : Fin K → Fin m)

local notation "ΛM" => Grassmann (2 * K + n)

/-- `B → Z(Λ_{2K+n})`, `x_i ↦ X_i`。 -/
noncomputable def ψc : Bq (kb blk) →ₐ[ℝ] Subalgebra.center ℝ ΛM :=
  Ideal.Quotient.liftₐ (Ik (kb blk)) (aeval (Xc (n := n) blk)) (by
    intro a ha
    have : Ik (kb blk) ≤ RingHom.ker (aeval (R := ℝ) (Xc (n := n) blk)) := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, map_pow, aeval_X, kb]
      exact Xc_pow_eq_zero blk i
    exact (RingHom.mem_ker).1 (this ha))

/-- 埋め込み `Φ : A → Λ_{2K+n}`。 -/
noncomputable def ΦA : SA (kb blk) n →ₐ[ℝ] ΛM :=
  Algebra.TensorProduct.lift ((Subalgebra.center ℝ ΛM).val.comp (ψc (n := n) blk))
    (ExteriorAlgebra.map (embL (eHi (K := K) (n := n))))
    (fun x y => (show Commute _ _ from
      Subalgebra.mem_center_iff.1 (ψc (n := n) blk x).2 (ExteriorAlgebra.map (embL eHi) y)).symm)

theorem ΦA_tmul (b : Bq (kb blk)) (y : Grassmann n) :
    ΦA blk (b ⊗ₜ[ℝ] y) = (ψc (n := n) blk b : ΛM) * ExteriorAlgebra.map (embL eHi) y := by
  exact Algebra.TensorProduct.lift_tmul _ _ _ b y

theorem ψc_mk (a : MvPolynomial (Fin m) ℝ) :
    ψc (n := n) blk (Ideal.Quotient.mk _ a) = aeval (Xc (n := n) blk) a := rfl

theorem ψc_monoB (α : Fin m →₀ ℕ) :
    (ψc (n := n) blk (monoB _ α) : ΛM) = Xpow (n := n) blk α := by
  rw [monoB, ψc_mk]
  simp only [aeval_monomial, map_one, one_mul]
  rw [Finsupp.prod_fintype _ _ (by simp), coe_prod_Xc]

theorem ΦA_mono (α : (i : Fin m) → Fin (kb blk i)) (S : Finset (Fin n)) :
    ΦA blk (monoB _ (Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ)) ⊗ₜ[ℝ] Bs n S) =
      vΛ blk (fun i => (α i : ℕ)) S := by
  rw [ΦA_tmul, ψc_monoB, vΛ]
  rfl

/-- **埋め込みは単射**。 -/
theorem ΦA_injective : Function.Injective (ΦA (n := n) blk) := by
  classical
  suffices h : ∀ y, ΦA (n := n) blk y = 0 → y = 0 by
    intro a b hab
    exact sub_eq_zero.1 (h _ (by rw [map_sub, hab, sub_self]))
  intro y hy
  have hmem : y ∈ (⊤ : Submodule ℝ (SA (kb blk) n)) := Submodule.mem_top
  rw [← span_monomials, Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, rfl⟩ := hmem
  have h0 : ∑ q, c q • vΛ (K := K) blk (fun i => (q.1 i : ℕ)) q.2 = 0 := by
    rw [← hy, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul, ΦA_mono]
  have hc := (Fintype.linearIndependent_iff.1 (linIndep_vΛ (n := n) blk)) c h0
  simp [hc]

theorem algebraMapInv_ΦA (hk : ∀ i, 1 ≤ kb blk i) (y : SA (kb blk) n) :
    algebraMapInv (ΦA blk y) = εA (kb blk) hk y := by
  have : (algebraMapInv (R := ℝ) (M := Fin (2 * K + n) → ℝ)).comp (ΦA blk) = εA (kb blk) hk := by
    apply Algebra.TensorProduct.ext
    · apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply, Ideal.Quotient.mkₐ_eq_mk]
      rw [ΦA_tmul, εA_tmul, ψc_mk]
      simp only [map_one, mul_one, aeval_X, Xc, Xg, map_sum, pairE, map_mul]
      simp [ι', algebraMapInv]
    · apply ExteriorAlgebra.hom_ext
      refine LinearMap.ext fun v => ?_
      show algebraMapInv (ΦA blk (Ideal.Quotient.mk (Ik (kb blk)) 1 ⊗ₜ[ℝ] ι ℝ v)) =
        εA (kb blk) hk (Ideal.Quotient.mk (Ik (kb blk)) 1 ⊗ₜ[ℝ] ι ℝ v)
      rw [ΦA_tmul, εA_tmul]
      simp [algebraMapInv]
  exact congrArg (fun f : SA (kb blk) n →ₐ[ℝ] ℝ => f y) this

end Embed

/-! ## 定理 2 (1)(2) -/

/-- 任意の `k`（`k_i ≥ 1`）は、ある割り当て `blk` の `kb blk` として現れる。 -/
theorem exists_blk (k : Fin m → ℕ) (hk : ∀ i, 1 ≤ k i) :
    ∃ (K : ℕ) (blk : Fin K → Fin m), kb blk = k ∧ K = ∑ i, (k i - 1) := by
  classical
  let f : Fin m → ℕ := fun i => k i - 1
  let e := (finSigmaFinEquiv : (Σ i, Fin (f i)) ≃ Fin (∑ i, f i))
  refine ⟨∑ i, f i, fun p => (e.symm p).1, ?_, rfl⟩
  funext i
  simp only [kb]
  have : (Finset.univ.filter fun p : Fin (∑ i, f i) => (e.symm p).1 = i) =
      ((Finset.univ : Finset (Fin (f i))).map ((Function.Embedding.sigmaMk i).trans e.toEmbedding)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.trans_apply, Function.Embedding.sigmaMk_apply, Equiv.coe_toEmbedding]
    constructor
    · intro h
      have key : ∀ x : (Σ i, Fin (f i)), x.1 = i → ∃ a, (⟨i, a⟩ : Σ i, Fin (f i)) = x := by
        rintro ⟨j, a⟩ rfl; exact ⟨a, rfl⟩
      obtain ⟨a, ha⟩ := key (e.symm p) h
      exact ⟨a, by rw [ha, Equiv.apply_symm_apply]⟩
    · rintro ⟨a, rfl⟩; rw [Equiv.symm_apply_apply]
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have := hk i; simp only [f]; omega

/-- **定理 2 (1)**: `y ∈ 𝔪_A` なら `y^{N_A} = 0`（`N_A = Σ(k_i - 1) + ⌈n/2⌉ + 1`）。 -/
theorem superlocal_nil (k : Fin m → ℕ) (hk : ∀ i, 1 ≤ k i) (y : SA k n)
    (hy : y ∈ maxIdealA k hk n) : y ^ (∑ i, (k i - 1) + (n + 1) / 2 + 1) = 0 := by
  obtain ⟨K, blk, hkb, hK⟩ := exists_blk k hk
  subst hkb
  apply ΦA_injective blk
  rw [show ΦA blk (y ^ (∑ i, (kb blk i - 1) + (n + 1) / 2 + 1)) =
      (ΦA blk y) ^ (∑ i, (kb blk i - 1) + (n + 1) / 2 + 1) from (ΦA blk).toRingHom.map_pow y _,
    show (ΦA blk) (0 : SA (kb blk) n) = 0 from (ΦA blk).toRingHom.map_zero, ← hK]
  have hm : ΦA blk y ∈ maxIdeal (2 * K + n) := by
    show algebraMapInv _ = 0
    rw [algebraMapInv_ΦA blk hk]; exact hy
  rw [show K + (n + 1) / 2 + 1 = nilBound (2 * K + n) by unfold nilBound; omega]
  exact grassmann_nil_index (2 * K + n) hm

/-- **定理 2 (2)**: `A` の任意の正錐 `P` について、`P ∩ 𝔪_A` の `N_A` 個の積は `0`。 -/
theorem superlocal_upper (k : Fin m → ℕ) (hk : ∀ i, 1 ≤ k i) (P : PositiveCone (SA k n))
    (x : Fin (∑ i, (k i - 1) + (n + 1) / 2 + 1) → SA k n) (hP : ∀ j, x j ∈ P)
    (hm : ∀ j, x j ∈ maxIdealA k hk n) : (List.ofFn x).prod = 0 := by
  have := positive_nagata_higman P (maxIdealA k hk n) (fun y hy => superlocal_nil k hk y hy) x hP hm 1
  simpa [word] using this

/-! ## 定理 2 (3): 冪零指数を実現する ℝ-cone -/

/-- `α : Π i, Fin k_i` を指数の `Finsupp` に。 -/
noncomputable def toF {k : Fin m → ℕ} (α : (i : Fin m) → Fin (k i)) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ)

@[simp] theorem toF_apply {k : Fin m → ℕ} (α : (i : Fin m) → Fin (k i)) (i : Fin m) :
    toF α i = α i := by simp [toF]

section ConeK

variable {K : ℕ} (blk : Fin K → Fin m) (r : ℕ) (D : TiltData n r)

local notation "ΛM" => Grassmann (2 * K + n)

theorem bound_of_fin (α : (i : Fin m) → Fin (kb blk i)) (i : Fin m) :
    (α i : ℕ) ≤ (Finset.univ.filter (blk · = i)).card := by
  have := (α i).isLt; simp only [kb] at this; omega

/-- `α` に対する組の集合 `J_α`。 -/
noncomputable def Jα (α : (i : Fin m) → Fin (kb blk i)) : Finset (Fin K) :=
  Classical.choose (exists_J blk (fun i => (α i : ℕ)) (bound_of_fin blk α))

theorem Jα_spec (α : (i : Fin m) → Fin (kb blk i)) (i : Fin m) :
    ((Jα blk α).filter (blk · = i)).card = α i :=
  Classical.choose_spec (exists_J blk (fun i => (α i : ℕ)) (bound_of_fin blk α)) i

/-- 汎関数 `F = Σ_α κ_α^{-1} Σ_S c_S [θ_{T(J_α) ∪ ι(T(S))} の係数]`。 -/
noncomputable def FΛ : ΛM →ₗ[ℝ] ℝ :=
  ∑ α : (i : Fin m) → Fin (kb blk i),
    (coeff (pairSet (n := n) (Jα blk α)) (Xpow blk fun i => (α i : ℕ)))⁻¹ •
      ∑ S : Finset (Fin r), D.c S •
        coeff (pairSet (n := n) (Jα blk α) ∪
          (D.Tset S).map ⟨eHi (K := K) (n := n), eHi_strictMono.injective⟩)

theorem FΛ_apply (β : (i : Fin m) → Fin (kb blk i)) (w : Grassmann n) :
    FΛ blk r D (Xpow blk (fun i => (β i : ℕ)) * ExteriorAlgebra.map (embL (eHi (K := K))) w) =
      D.f w := by
  classical
  simp only [FΛ, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single β]
  · rw [Finset.mul_sum]
    simp only [TiltData.f, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [coeff_mul_supp low_lt_hi (Xpow_mem_Supp blk _) (map_embL_mem_Supp _ eHi_strictMono _)
      (pairSet_subset_low _) (Finset.map_subset_map.2 (Finset.subset_univ _)),
      coeff_map_embL _ eHi_strictMono]
    have hκ := coeff_Xpow_ne_zero (n := n) blk _ _ (Jα_spec blk β)
    field_simp
  · intro α _ hαβ
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun S _ => ?_)
    rw [coeff_mul_supp low_lt_hi (Xpow_mem_Supp blk _) (map_embL_mem_Supp _ eHi_strictMono _)
      (pairSet_subset_low _) (Finset.map_subset_map.2 (Finset.subset_univ _)),
      coeff_Xpow_eq_zero blk _ _ _ (Jα_spec blk α) (by
        intro h; apply hαβ; funext i; exact Fin.ext (congrFun h i).symm)]
    ring
  · simp

/-- 錐の生成系 `G = {x^α ⊗ w : w は z の相異なる添字の語}`。 -/
def Gcone : Set (SA (kb blk) n) :=
  {g | ∃ α : (i : Fin m) → Fin (kb blk i), ∃ l : List (Fin r), l.Nodup ∧
    g = monoB _ (toF α) ⊗ₜ[ℝ] D.W l}

theorem Gcone_mul : ∀ g ∈ Gcone blk r D, ∀ h ∈ Gcone blk r D, g * h ∈ Gcone blk r D ∨ g * h = 0 := by
  rintro _ ⟨α, l, hl, rfl⟩ _ ⟨β, l', hl', rfl⟩
  rw [Algebra.TensorProduct.tmul_mul_tmul, monoB_mul, ← TiltData.W_append]
  by_cases hb : ∀ i, (α i : ℕ) + β i < kb blk i
  · by_cases hn : (l ++ l').Nodup
    · left
      refine ⟨fun i => ⟨α i + β i, hb i⟩, l ++ l', hn, ?_⟩
      congr 2
      ext i; simp
    · right; rw [D.W_eq_zero_of_not_nodup hn, TensorProduct.tmul_zero]
  · right
    push Not at hb
    obtain ⟨i, hi⟩ := hb
    rw [monoB_eq_zero _ (i := i) (by simpa using hi), TensorProduct.zero_tmul]

/-- 汎関数 `f = F ∘ Φ`。 -/
noncomputable def fcone : SA (kb blk) n →ₗ[ℝ] ℝ := (FΛ blk r D).comp (ΦA (n := n) blk).toLinearMap

theorem fcone_mono (β : (i : Fin m) → Fin (kb blk i)) (w : Grassmann n) :
    fcone blk r D (monoB _ (toF β) ⊗ₜ[ℝ] w) = D.f w := by
  simp only [fcone, LinearMap.comp_apply, AlgHom.toLinearMap_apply, ΦA_tmul, ψc_monoB]
  have : (⇑(toF β) : Fin m → ℕ) = fun i => (β i : ℕ) := by funext i; simp
  rw [this, FΛ_apply]

theorem fcone_pos : ∀ g ∈ Gcone blk r D, 0 < fcone blk r D g := by
  rintro _ ⟨α, l, hl, rfl⟩
  rw [fcone_mono]
  exact D.f_pos _ ⟨l, hl, rfl⟩

/-- 構成した ℝ-cone。 -/
noncomputable def coneA : RCone (SA (kb blk) n) :=
  coneOf (Gcone blk r D) (Gcone_mul blk r D) (fcone blk r D) (fcone_pos blk r D)

theorem mem_coneA {α : (i : Fin m) → Fin (kb blk i)} {l : List (Fin r)} (hl : l.Nodup) :
    monoB _ (toF α) ⊗ₜ[ℝ] D.W l ∈ coneA blk r D :=
  subset_coneOf _ _ _ _ ⟨α, l, hl, rfl⟩

end ConeK

theorem xA_mem_maxIdealA (k : Fin m → ℕ) (hk : ∀ i, 1 ≤ k i) (i : Fin m) :
    xA k n i ∈ maxIdealA k hk n := by
  show εA k hk (xA k n i) = 0
  rw [xA, εA_tmul]; simp

theorem tmul_mem_maxIdealA (k : Fin m → ℕ) (hk : ∀ i, 1 ≤ k i) {z : Grassmann n}
    (hz : z ∈ maxIdeal n) : (1 : Bq k) ⊗ₜ[ℝ] z ∈ maxIdealA k hk n := by
  show εA k hk (Ideal.Quotient.mk (Ik k) 1 ⊗ₜ[ℝ] z) = 0
  rw [εA_tmul]; simp only [map_one, one_mul]; exact hz

/-- **定理 2 (3)**: `1` を含む ℝ-cone `P` で、`x_1, …, x_m` と、線形部分が一次独立な
`1 ⊗ z_1, …, 1 ⊗ z_r`（`r = ⌈n/2⌉`）を含み、`P ∩ 𝔪_A` の `N_A - 1 = Σ(k_i - 1) + r` 個の積
`x_1^{k_1-1} ⋯ x_m^{k_m-1} · (1 ⊗ z_1 ⋯ z_r)` が `0` でないものがある。 -/
theorem superlocal_lower (k : Fin m → ℕ) (hk : ∀ i, 1 ≤ k i) :
    ∃ P : RCone (SA k n), (1 : SA k n) ∈ P ∧ (∀ i, xA k n i ∈ P) ∧
      ∃ (z : Fin ((n + 1) / 2) → Grassmann n) (ℓ : Fin ((n + 1) / 2) → (Fin n → ℝ)),
        (∀ j, (1 : Bq k) ⊗ₜ[ℝ] z j ∈ P) ∧ (∀ j, z j ∈ maxIdeal n) ∧ LinearIndependent ℝ ℓ ∧
        (∀ j, z j - ι ℝ (ℓ j) ∈ filt (Fin n → ℝ) 2) ∧
        (List.ofFn fun i => xA k n i ^ (k i - 1)).prod * ((1 : Bq k) ⊗ₜ[ℝ] (List.ofFn z).prod) ≠ 0 := by
  classical
  obtain ⟨K, blk, hkb, -⟩ := exists_blk k hk
  subst hkb
  set r := (n + 1) / 2
  let D := tiltStd n r (by omega)
  let α0 : (i : Fin m) → Fin (kb blk i) := fun i => ⟨0, by simp [kb]⟩
  have hα0 : monoB (kb blk) (toF α0) = 1 := by
    have : toF α0 = 0 := by ext i; simp [α0]
    rw [this, monoB, monomial_zero']
    exact (Ideal.Quotient.mk _).map_one
  have hW0 : D.W [] = 1 := by simp [TiltData.W]
  refine ⟨coneA blk r D, ?_, ?_, D.z, _, ?_, D.z_mem_maxIdeal, D.linIndep, D.z_sub_ι, ?_⟩
  · rw [Algebra.TensorProduct.one_def, ← hα0, ← hW0]
    exact mem_coneA blk r D List.nodup_nil
  · intro i
    by_cases h2 : 2 ≤ kb blk i
    · have hpos : ∀ j, 0 < kb blk j := fun j => by simp [kb]
      let α1 : (j : Fin m) → Fin (kb blk j) := fun j =>
        ⟨if j = i then 1 else 0, by
          by_cases hj : j = i
          · subst hj; rw [if_pos rfl]; omega
          · rw [if_neg hj]; exact hpos j⟩
      have : toF α1 = Finsupp.single i 1 := by
        ext j
        rw [toF_apply, Finsupp.single_apply]
        by_cases hj : j = i
        · subst hj; simp [α1]
        · simp [α1, hj, Ne.symm hj]
      have hx : xA (kb blk) n i = monoB _ (toF α1) ⊗ₜ[ℝ] D.W [] := by
        rw [this, hW0, xA, monoB, ← X_pow_eq_monomial, pow_one]
      rw [hx]; exact mem_coneA blk r D List.nodup_nil
    · have : xA (kb blk) n i = 0 := by
        rw [xA, show Ideal.Quotient.mk (Ik (kb blk)) (X i) = monoB _ (Finsupp.single i 1) by
          rw [monoB, ← X_pow_eq_monomial, pow_one], monoB_eq_zero _ (i := i) (by simp; omega),
          TensorProduct.zero_tmul]
      rw [this]; exact (coneA blk r D).toPositiveCone.zero_mem
  · intro j
    have : (1 : Bq (kb blk)) ⊗ₜ[ℝ] D.z j = monoB _ (toF α0) ⊗ₜ[ℝ] D.W [j] := by
      rw [hα0]; simp [TiltData.W]
    rw [this]; exact mem_coneA blk r D (List.nodup_singleton j)
  · let top : (i : Fin m) → Fin (kb blk i) := fun i => ⟨kb blk i - 1, by simp [kb]⟩
    have hprod : (List.ofFn fun i => xA (kb blk) n i ^ (kb blk i - 1)).prod *
        ((1 : Bq (kb blk)) ⊗ₜ[ℝ] (List.ofFn D.z).prod) =
        monoB _ (toF top) ⊗ₜ[ℝ] D.W (List.finRange r) := by
      have hl : ∀ l : List (Bq (kb blk)),
          (l.map fun b => b ⊗ₜ[ℝ] (1 : Grassmann n)).prod = l.prod ⊗ₜ[ℝ] (1 : Grassmann n) := by
        intro l
        induction l with
        | nil => simp [Algebra.TensorProduct.one_def]
        | cons a l ih => rw [List.map_cons, List.prod_cons, ih, Algebra.TensorProduct.tmul_mul_tmul,
            mul_one, List.prod_cons]
      have h1 : (fun i => xA (kb blk) n i ^ (kb blk i - 1)) =
          (fun b => b ⊗ₜ[ℝ] (1 : Grassmann n)) ∘
            (fun i => Ideal.Quotient.mk (Ik (kb blk)) (X i) ^ (kb blk i - 1)) := by
        funext i
        rw [xA, Algebra.TensorProduct.tmul_pow, one_pow]; rfl
      rw [h1, ← List.map_ofFn, hl, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        List.prod_ofFn]
      congr 1
      · rw [monoB, monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by simp), map_prod]
        simp [top]
      · simp [TiltData.W, List.ofFn_eq_map]
    rw [hprod]
    intro h0
    have := fcone_pos blk r D _ ⟨top, List.finRange r, List.nodup_finRange r, rfl⟩
    rw [h0, map_zero] at this
    exact lt_irrefl _ this

end PositiveCones
