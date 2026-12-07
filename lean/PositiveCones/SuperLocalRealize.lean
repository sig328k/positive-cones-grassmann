/-
# Problem 3 の準備: `B ⊗ Λ_n` の Grassmann 代数 `Λ_{2K+n}` への実現

偶の冪零元 `X_i = Σ_{blk p = i} θ_{2p}θ_{2p+1}` と、上半分の生成元 `θ_{2K+j}` で
`ℝ[x]/(x_i^{k_i}) ⊗ Λ_n` を実現する。主な結果は単項式 `x^α θ_S` の線形独立性 `linIndep_vΛ`。
-/
import PositiveCones.SuperLocalTools

namespace PositiveCones
open ExteriorAlgebra Module

/-! ## 平方が 0 の可換な元の和のべき -/

theorem pow_finset_sum_sq_zero {C : Type*} [CommRing C] {ι : Type*} [DecidableEq ι] (b : ι → C)
    (hsq : ∀ p, b p * b p = 0) (s : Finset ι) :
    (∑ p ∈ s, b p) ^ s.card = s.card.factorial • ∏ p ∈ s, b p ∧
      ∀ j, s.card < j → (∑ p ∈ s, b p) ^ j = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, fun j hj => ?_⟩
    rw [Finset.sum_empty, zero_pow (by simp at hj; omega)]
  | insert a s ha ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Finset.prod_insert ha]
    have hc : b a * (∑ p ∈ s, b p) = (∑ p ∈ s, b p) * b a := mul_comm _ _
    refine ⟨?_, fun j hj => ?_⟩
    · rw [pow_add_of_sq_zero hc (hsq a), ih2 _ (by omega), ih1, zero_add, Nat.factorial_succ]
      rw [mul_smul_comm, smul_smul, mul_comm (s.card + 1)]
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [pow_add_of_sq_zero hc (hsq a), ih2 _ (by omega), ih2 _ (by omega), mul_zero, smul_zero,
        add_zero]

/-! ## 偶の冪零元 `X_i` の実現 -/

section Realize

variable {m K n : ℕ} (blk : Fin K → Fin m)

local notation "ΛM" => Grassmann (2 * K + n)

/-- `p` 番目の組の生成元 `θ_{2p}, θ_{2p+1}`。 -/
def loA (p : Fin K) : Fin (2 * K + n) := ⟨2 * p, by omega⟩
def loB (p : Fin K) : Fin (2 * K + n) := ⟨2 * p + 1, by omega⟩

/-- `θ_{2p} θ_{2p+1}`。 -/
noncomputable def pairE (p : Fin K) : ΛM := ι' (loA (n := n) p) * ι' (loB (n := n) p)

theorem pairE_commute (p : Fin K) (x : ΛM) : Commute (pairE (n := n) p) x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => exact Algebra.commutes r _ |>.symm
  | ι v =>
    have h1 := ι_add_mul_swap (R := ℝ) (Pi.single (loA (n := n) p) (1 : ℝ)) v
    have h2 := ι_add_mul_swap (R := ℝ) (Pi.single (loB (n := n) p) (1 : ℝ)) v
    show ι' _ * ι' _ * ι ℝ v = ι ℝ v * (ι' _ * ι' _)
    have e1 := eq_neg_of_add_eq_zero_left h1
    have e2 := eq_neg_of_add_eq_zero_left h2
    simp only [ι']
    rw [mul_assoc, e2, mul_neg, ← mul_assoc, e1, neg_mul, neg_neg, mul_assoc]
  | mul a b ha hb => exact ha.mul_right hb
  | add a b ha hb => exact ha.add_right hb

theorem pairE_sq (p : Fin K) : pairE (n := n) p * pairE p = 0 := by
  rw [pairE, ← mul_assoc, ι'_mul_mul_ι', zero_mul]

theorem pairE_mem_center (p : Fin K) : pairE (n := n) p ∈ Subalgebra.center ℝ ΛM :=
  Subalgebra.mem_center_iff.2 fun x => (pairE_commute p x).symm.eq

/-- `X_i = Σ_{blk p = i} θ_{2p} θ_{2p+1}`。 -/
noncomputable def Xg (i : Fin m) : ΛM := ∑ p ∈ Finset.univ.filter (blk · = i), pairE (n := n) p

/-- 中心の元としての `X_i`。 -/
noncomputable def Xc (i : Fin m) : Subalgebra.center ℝ ΛM :=
  ⟨Xg (n := n) blk i, Subalgebra.sum_mem _ fun p _ => pairE_mem_center p⟩

/-- 組の生成元の集合 `T(J) = ⋃_{p ∈ J} {2p, 2p+1}`。 -/
def pairSet (J : Finset (Fin K)) : Finset (Fin (2 * K + n)) :=
  J.biUnion fun p => {loA (n := n) p, loB (n := n) p}

/-- `x^α = ∏ X_i^{α_i}`（順序つきの積として）。 -/
noncomputable def Xpow (α : Fin m → ℕ) : ΛM := (List.ofFn fun i => Xg (n := n) blk i ^ α i).prod

theorem coe_prod_Xc (α : Fin m → ℕ) :
    ((∏ i, Xc (n := n) blk i ^ α i : Subalgebra.center ℝ ΛM) : ΛM) = Xpow blk α := by
  rw [← List.prod_ofFn]
  rw [show ((List.ofFn fun i => Xc (n := n) blk i ^ α i).prod : ΛM) =
      (Subalgebra.center ℝ ΛM).val (List.ofFn fun i => Xc (n := n) blk i ^ α i).prod from rfl,
    map_list_prod, List.map_ofFn]
  rfl

/-- 下半分の生成元 `{0, …, 2K-1}`。 -/
def lowSet : Finset (Fin (2 * K + n)) := Finset.univ.filter fun j => (j : ℕ) < 2 * K

theorem pairE_mem_Supp (p : Fin K) : pairE (n := n) p ∈ Supp (lowSet (K := K) (n := n)) :=
  mul_mem_Supp (ι'_mem_Supp (by simp [lowSet, loA]))
    (ι'_mem_Supp (by simp [lowSet, loB]; omega))

theorem Xpow_mem_Supp (α : Fin m → ℕ) : Xpow (n := n) blk α ∈ Supp (lowSet (K := K) (n := n)) := by
  apply list_prod_mem_Supp
  intro a ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
  exact pow_mem_Supp (Submodule.sum_mem _ fun p _ => pairE_mem_Supp p) _

theorem pairSet_subset_low (J : Finset (Fin K)) : pairSet (n := n) J ⊆ lowSet := by
  intro j hj
  simp only [pairSet, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hj
  obtain ⟨p, _, rfl | rfl⟩ := hj <;> simp [lowSet, loA, loB] <;> omega

/-- 中心の元としての `θ_{2p} θ_{2p+1}`。 -/
noncomputable def pc (p : Fin K) : Subalgebra.center ℝ ΛM := ⟨pairE (n := n) p, pairE_mem_center p⟩

theorem pc_sq (p : Fin K) : pc (n := n) p * pc p = 0 := Subtype.ext (pairE_sq p)

theorem Xc_eq (i : Fin m) : Xc (n := n) blk i = ∑ p ∈ Finset.univ.filter (blk · = i), pc p := by
  apply Subtype.ext
  simp [Xc, Xg, pc]

/-- `X_i^{k_i} = 0`（`k_i - 1` は `blk` の `i` の上のファイバーの大きさ）。 -/
theorem Xc_pow_eq_zero (i : Fin m) :
    Xc (n := n) blk i ^ ((Finset.univ.filter (blk · = i)).card + 1) = 0 := by
  rw [Xc_eq]
  exact (pow_finset_sum_sq_zero _ pc_sq _).2 _ (by omega)

theorem loA_mem_pairSet (J : Finset (Fin K)) (p : Fin K) : loA (n := n) p ∈ pairSet J ↔ p ∈ J := by
  simp only [pairSet, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨q, hq, h | h⟩
    · have := congrArg Fin.val h; simp [loA] at this; rwa [Fin.ext (by omega : (p : ℕ) = q)]
    · have := congrArg Fin.val h; simp [loA, loB] at this; omega
  · intro h; exact ⟨p, h, Or.inl rfl⟩

theorem loB_mem_pairSet (J : Finset (Fin K)) (p : Fin K) : loB (n := n) p ∈ pairSet J ↔ p ∈ J := by
  simp only [pairSet, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨q, hq, h | h⟩
    · have := congrArg Fin.val h; simp [loA, loB] at this; omega
    · have := congrArg Fin.val h; simp [loB] at this; rwa [Fin.ext (by omega : (p : ℕ) = q)]
  · intro h; exact ⟨p, h, Or.inr rfl⟩

theorem word_pairs (l : List (Fin K)) :
    ((l.flatMap fun p => [loA (n := n) p, loB (n := n) p]).map ι').prod = (l.map pairE).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih, pairE, mul_assoc]

theorem nodup_pairs {l : List (Fin K)} (hl : l.Nodup) :
    (l.flatMap fun p => [loA (n := n) p, loB (n := n) p]).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun p _ => ?_, hl.imp fun {p q} hpq => ?_⟩
  · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true]
    intro h; have := congrArg Fin.val h; simp [loA, loB] at this; try omega
  · simp only [Function.onFun, List.disjoint_cons_left, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false, List.disjoint_nil_left, and_true]
    have hv : (p : ℕ) ≠ q := fun h => hpq (Fin.ext h)
    refine ⟨?_, ?_⟩ <;> rintro (h | h) <;> have := congrArg Fin.val h <;> simp [loA, loB] at this <;>
      omega

theorem exists_J (α : Fin m → ℕ) (hα : ∀ i, α i ≤ (Finset.univ.filter (blk · = i)).card) :
    ∃ J : Finset (Fin K), ∀ i, (J.filter (blk · = i)).card = α i := by
  classical
  have h : ∀ i, ∃ Ji ⊆ Finset.univ.filter (blk · = i), Ji.card = α i :=
    fun i => Finset.exists_subset_card_eq (hα i)
  choose Ji hJi hcard using h
  refine ⟨Finset.univ.biUnion Ji, fun i => ?_⟩
  rw [← hcard i]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨i', hp⟩, rfl⟩
    have := (Finset.mem_filter.1 (hJi i' hp)).2
    rwa [this]
  · intro hp
    exact ⟨⟨i, hp⟩, (Finset.mem_filter.1 (hJi i hp)).2⟩

/-- **主係数** `θ_{T(J)}` の係数 `x^α` で `0` でない。 -/
theorem coeff_Xpow_ne_zero (α : Fin m → ℕ) (J : Finset (Fin K))
    (hJ : ∀ i, (J.filter (blk · = i)).card = α i) :
    coeff (pairSet (n := n) J) (Xpow blk α) ≠ 0 := by
  classical
  set U := (pairSet (n := n) J)ᶜ
  rw [← show coeff (pairSet J) (σU U (Xpow (n := n) blk α)) = coeff (pairSet J) (Xpow blk α) by
    rw [coeff_σU, if_pos disjoint_compl_right]]
  have hσp : ∀ p, σU U (pairE (n := n) p) = if p ∈ J then pairE p else 0 := by
    intro p
    rw [pairE, map_mul, σU_ι', σU_ι']
    simp only [U, Finset.mem_compl, loA_mem_pairSet, loB_mem_pairSet]
    by_cases hp : p ∈ J <;> simp [hp]
  let Yc : Fin m → Subalgebra.center ℝ ΛM := fun i => ∑ p ∈ J.filter (blk · = i), pc p
  have hσX : ∀ i, σU U (Xg (n := n) blk i) = (Yc i : ΛM) := by
    intro i
    have hJf : J.filter (blk · = i) = (Finset.univ.filter (blk · = i)).filter (· ∈ J) := by
      ext p; simp [and_comm]
    simp only [Xg, map_sum, hσp, Yc]
    rw [show ((∑ p ∈ J.filter (blk · = i), pc p : Subalgebra.center ℝ ΛM) : ΛM) =
        (Subalgebra.center ℝ ΛM).val (∑ p ∈ J.filter (blk · = i), pc p) from rfl, map_sum, hJf,
      Finset.sum_filter]
    conv_rhs => rw [Finset.sum_filter, Finset.sum_filter]
    rfl
  have hσ : σU U (Xpow (n := n) blk α) = ((∏ i, Yc i ^ α i : Subalgebra.center ℝ ΛM) : ΛM) := by
    rw [Xpow, map_list_prod, List.map_ofFn, ← List.prod_ofFn]
    rw [show ((List.ofFn fun i => Yc i ^ α i).prod : ΛM) =
        (Subalgebra.center ℝ ΛM).val (List.ofFn fun i => Yc i ^ α i).prod from rfl,
      map_list_prod, List.map_ofFn]
    congr 1; congr 1; funext i
    simp [map_pow, hσX]
  have hY : ∀ i, Yc i ^ α i = (α i).factorial • ∏ p ∈ J.filter (blk · = i), pc (n := n) p := by
    intro i
    have := (pow_finset_sum_sq_zero (pc (n := n)) pc_sq (J.filter (blk · = i))).1
    rwa [hJ i] at this
  have hprod : (∏ i, Yc i ^ α i) = (∏ i, (α i).factorial) • ∏ p ∈ J, pc (n := n) p := by
    simp only [hY]
    rw [Finset.prod_smul, Finset.prod_fiberwise_of_maps_to (fun p _ => Finset.mem_univ (blk p))]
  have hlist : ((∏ p ∈ J, pc (n := n) p : Subalgebra.center ℝ ΛM) : ΛM) =
      ((J.sort.flatMap fun p => [loA (n := n) p, loB (n := n) p]).map ι').prod := by
    have e : (J.sort.map pc).prod = ∏ p ∈ J, pc (n := n) p := by
      rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
    rw [word_pairs, ← e]
    exact (map_list_prod (Subalgebra.center ℝ ΛM).val _).trans (by rw [List.map_map]; rfl)
  have hT : (J.sort.flatMap fun p => [loA (n := n) p, loB (n := n) p]).toFinset = pairSet J := by
    ext j; simp [pairSet, List.mem_flatMap]
  rw [hσ, hprod, Subalgebra.coe_smul, hlist, ← Nat.cast_smul_eq_nsmul ℝ, map_smul, smul_eq_mul]
  refine mul_ne_zero (by positivity) ?_
  rw [← hT]
  exact coeff_prod_ne_zero (nodup_pairs (Finset.sort_nodup _ _))

theorem pairs_disjoint (J : Finset (Fin K)) :
    (J : Set (Fin K)).PairwiseDisjoint fun p => ({loA (n := n) p, loB (n := n) p} : Finset _) := by
  intro p _ q _ hpq
  have hv : (p : ℕ) ≠ q := fun h => hpq (Fin.ext h)
  simp only [Function.onFun, Finset.disjoint_insert_left, Finset.disjoint_insert_right,
    Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton, not_or]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> intro h <;> have := congrArg Fin.val h <;>
    simp [loA, loB] at this <;> omega

/-- `i` 番目のブロックの生成元を `2` 倍する。 -/
noncomputable def dScale (i : Fin m) (j : Fin (2 * K + n)) : ℝ :=
  if h : (j : ℕ) < 2 * K then (if blk ⟨j / 2, by omega⟩ = i then 2 else 1) else 1

theorem dScale_eq (i : Fin m) (j : Fin (2 * K + n)) (h : (j : ℕ) < 2 * K) :
    dScale blk i j = if blk ⟨j / 2, by omega⟩ = i then 2 else 1 := by
  unfold dScale; rw [dif_pos h]

theorem dScale_loA (i : Fin m) (p : Fin K) :
    dScale (n := n) blk i (loA p) = if blk p = i then 2 else 1 := by
  rw [dScale_eq _ _ _ (by simp [loA])]
  have e : (⟨(loA (n := n) p : ℕ) / 2, by simp [loA]⟩ : Fin K) = p := Fin.ext (by simp [loA])
  rw [e]

theorem dScale_loB (i : Fin m) (p : Fin K) :
    dScale (n := n) blk i (loB p) = if blk p = i then 2 else 1 := by
  rw [dScale_eq _ _ _ (by simp [loB]; omega)]
  have e : (⟨(loB (n := n) p : ℕ) / 2, by simp [loB]; omega⟩ : Fin K) = p :=
    Fin.ext (by simp [loB]; omega)
  rw [e]

theorem map_scale_pairE (i : Fin m) (p : Fin K) :
    ExteriorAlgebra.map (scaleL (dScale (n := n) blk i)) (pairE p) =
      (if blk p = i then (4 : ℝ) else 1) • pairE (n := n) p := by
  rw [pairE, map_mul, map_scale_ι', map_scale_ι', smul_mul_smul_comm]
  congr 1
  have h1 := dScale_loA (n := n) blk i p
  have h2 := dScale_loB (n := n) blk i p
  rw [h1, h2]; split_ifs <;> norm_num

theorem map_scale_Xg (i i' : Fin m) :
    ExteriorAlgebra.map (scaleL (dScale (n := n) blk i)) (Xg blk i') =
      (if i' = i then (4 : ℝ) else 1) • Xg (n := n) blk i' := by
  rw [Xg, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [map_scale_pairE, (Finset.mem_filter.1 hp).2]

theorem map_scale_Xpow (i : Fin m) (β : Fin m → ℕ) :
    ExteriorAlgebra.map (scaleL (dScale (n := n) blk i)) (Xpow blk β) =
      (4 : ℝ) ^ β i • Xpow (n := n) blk β := by
  rw [Xpow, map_list_prod, List.map_ofFn]
  have : (⇑(ExteriorAlgebra.map (scaleL (dScale (n := n) blk i))) ∘
      fun i' => Xg (n := n) blk i' ^ β i') =
      fun i' => ((if i' = i then (4 : ℝ) else 1) ^ β i') • Xg (n := n) blk i' ^ β i' := by
    funext i'
    simp only [Function.comp_apply, map_pow, map_scale_Xg, smul_pow]
  rw [this, List.ofFn_eq_map, list_prod_smul_map, List.ofFn_eq_map]
  congr 1
  rw [← List.ofFn_eq_map, List.prod_ofFn, Finset.prod_eq_single i]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem prod_dScale_pairSet (i : Fin m) (J : Finset (Fin K)) :
    ∏ j ∈ pairSet (n := n) J, dScale (n := n) blk i j = (4 : ℝ) ^ (J.filter (blk · = i)).card := by
  rw [pairSet, Finset.prod_biUnion (pairs_disjoint J)]
  have hne : ∀ p : Fin K, loA (n := n) p ≠ loB p := by
    intro p h; have := congrArg Fin.val h; simp [loA, loB] at this
  have : ∀ p ∈ J, ∏ j ∈ ({loA (n := n) p, loB (n := n) p} : Finset _), dScale (n := n) blk i j =
      if blk p = i then 4 else 1 := by
    intro p _
    rw [Finset.prod_pair (hne p)]
    rw [dScale_loA, dScale_loB]
    split_ifs <;> norm_num
  rw [Finset.prod_congr rfl this, Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_const]

/-- `β ≠ α` なら `x^β` の `θ_{T(J_α)}` の係数は `0`。 -/
theorem coeff_Xpow_eq_zero (α β : Fin m → ℕ) (J : Finset (Fin K))
    (hJ : ∀ i, (J.filter (blk · = i)).card = α i) (hne : β ≠ α) :
    coeff (pairSet (n := n) J) (Xpow blk β) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, β i ≠ α i := by
    by_contra h; push Not at h; exact hne (funext h)
  have h := coeff_scale (dScale (n := n) blk i) (pairSet J) (Xpow blk β)
  rw [map_scale_Xpow, map_smul, smul_eq_mul, prod_dScale_pairSet, hJ i] at h
  have h4 : (4 : ℝ) ^ β i ≠ 4 ^ α i := fun h' => hi (pow_right_injective₀ (by norm_num)
    (by norm_num) h')
  have : ((4 : ℝ) ^ β i - 4 ^ α i) * coeff (pairSet J) (Xpow (n := n) blk β) = 0 := by
    rw [sub_mul, h, sub_self]
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h4)

/-- 上半分への埋め込み `j ↦ 2K + j`。 -/
def eHi (j : Fin n) : Fin (2 * K + n) := ⟨2 * K + j, by omega⟩

theorem eHi_strictMono : StrictMono (eHi (K := K) (n := n)) := by
  intro a b h; simp only [eHi, Fin.mk_lt_mk]; have : (a : ℕ) < b := h; omega

theorem low_lt_hi : ∀ a ∈ lowSet (K := K) (n := n),
    ∀ b ∈ Finset.univ.map ⟨eHi (K := K) (n := n), eHi_strictMono.injective⟩, a < b := by
  intro a ha b hb
  simp only [lowSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at hb
  obtain ⟨j, rfl⟩ := hb
  show (a : ℕ) < 2 * K + j
  omega

/-- 実現した単項式 `x^α θ_S`。 -/
noncomputable def vΛ (α : Fin m → ℕ) (S : Finset (Fin n)) : ΛM :=
  Xpow blk α * ExteriorAlgebra.map (embL (eHi (K := K))) (Bs n S)

theorem coeff_vΛ (α β : Fin m → ℕ) (J : Finset (Fin K))
    (hJ : ∀ i, (J.filter (blk · = i)).card = α i) (S U : Finset (Fin n)) :
    coeff (pairSet (n := n) J ∪ S.map ⟨eHi (K := K), eHi_strictMono.injective⟩) (vΛ blk β U) =
      if β = α ∧ U = S then coeff (pairSet (n := n) J) (Xpow blk α) else 0 := by
  rw [vΛ, coeff_mul_supp low_lt_hi (Xpow_mem_Supp blk β) (map_embL_mem_Supp _ eHi_strictMono _)
    (pairSet_subset_low J) (Finset.map_subset_map.2 (Finset.subset_univ _)),
    coeff_map_embL _ eHi_strictMono, coeff_B]
  by_cases hβ : β = α
  · subst hβ; by_cases hU : U = S <;> simp [hU]
  · rw [coeff_Xpow_eq_zero blk α β J hJ hβ]; simp [hβ]

/-- `k_i = (ファイバーの大きさ) + 1`。 -/
def kb (i : Fin m) : ℕ := (Finset.univ.filter (blk · = i)).card + 1

/-- **単項式 `x^α θ_S`（`α_i < k_i`）の線形独立性**。 -/
theorem linIndep_vΛ :
    LinearIndependent ℝ fun q : ((i : Fin m) → Fin (kb blk i)) × Finset (Fin n) =>
      vΛ (K := K) blk (fun i => (q.1 i : ℕ)) q.2 := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc q0
  obtain ⟨α0, S0⟩ := q0
  obtain ⟨J, hJ⟩ := exists_J blk (fun i => (α0 i : ℕ)) (fun i => by
    have := (α0 i).isLt; simp only [kb] at this; omega)
  have h := congrArg (coeff (pairSet (n := n) J ∪ S0.map ⟨eHi (K := K), eHi_strictMono.injective⟩)) hc
  rw [map_sum, map_zero] at h
  simp only [map_smul, coeff_vΛ blk _ _ J hJ, smul_eq_mul, mul_ite, mul_zero] at h
  rw [Finset.sum_eq_single (α0, S0)] at h
  · rw [if_pos ⟨rfl, rfl⟩] at h
    exact (mul_eq_zero.1 h).resolve_right (coeff_Xpow_ne_zero blk _ J hJ)
  · rintro ⟨β, U⟩ _ hne
    rw [if_neg]
    rintro ⟨h1, h2⟩
    apply hne
    simp only at h1 h2
    rw [h2]
    congr 1
    funext i
    exact Fin.ext (congrFun h1 i)
  · simp

end Realize

end PositiveCones
