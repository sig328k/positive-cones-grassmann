/-
# `δ(n)` の下界（論文 Section 7, Problem 2。`open_problems/solutions.md` 定理 1 の下界）

`n ≥ 2` のとき、ある ℝ-cone `P ⊆ Λ_n` で
`dim span(P ∩ 𝔪) ≥ 2^n - n + (n mod 2)` となるものが存在する（`delta_lower`）。

構成: 特別な生成元の集合 `Σ`（`n` 偶数なら `{θ_0}`、奇数なら `{θ_0, θ_{n-1}}`）による重み付き
フィルトレーション `G_w` を使う（`WeightFilt.lean`）。`S = G_2` は
`n` 偶数なら `ℝθ_0 ⊕ 𝔪²`、奇数なら `span(θ_0, θ_{n-1}) ⊕ 𝔪²` である。
`S` の元 `x_0` の近く（`x_0` と `x_0 + ε θ_T`, `wt T ≥ 2`）を `B` に取り、`Hierarchy.lean` の
`hierCone` を適用する。`ε` は連続性によって選ぶ。
-/
import PositiveCones.Hierarchy
import PositiveCones.WeightFilt

namespace PositiveCones
open ExteriorAlgebra Module Filter Topology

variable {n : ℕ}

theorem B_mem_Gw {Sig T : Finset (Fin n)} (hT : 2 ≤ wt Sig T) : Bs n T ∈ Gw Sig 2 := by
  intro S hS
  rw [coeff_B, if_neg]
  rintro rfl; omega

theorem body_eq_zero_of_Gw {Sig : Finset (Fin n)} {x : Grassmann n} (hx : x ∈ Gw Sig 2) :
    x ∈ maxIdeal n := by
  show algebraMapInv x = 0
  rw [← coeff_empty_eq]
  exact hx ∅ (by simp [wt])

/-! ## 一般的な構成 -/

/-- **一般的な構成**: `x_0 ∈ G_2` について、`1 ≤ k ≤ r` で `x_0^k` が `G_{2k+2}` に入らず、
`G_{2r+2} = 0` なら、`wt T ≥ 2` のすべての `θ_T` が `span(P ∩ 𝔪)` に入る ℝ-cone `P` がある。 -/
theorem exists_cone_span_G2 (Sig : Finset (Fin n)) (r : ℕ) (hlong : n + Sig.card < 2 * (r + 1))
    (x0 : Grassmann n) (hx0 : x0 ∈ Gw Sig 2)
    (hpow : ∀ k, 1 ≤ k → k ≤ r → ∃ T, wt Sig T < 2 * k + 2 ∧ coeff T (x0 ^ k) ≠ 0) :
    ∃ P : RCone (Grassmann n), ∀ T, 2 ≤ wt Sig T →
      Bs n T ∈ Submodule.span ℝ {x | x ∈ P ∧ x ∈ maxIdeal n} := by
  classical
  choose! Tk hTk hck using hpow
  -- 汎関数 g_k
  let g : ℕ → Grassmann n →ₗ[ℝ] ℝ := fun k =>
    if 1 ≤ k ∧ k ≤ r then coeff (Tk k) (x0 ^ k) • coeff (Tk k) else 0
  -- 添字と B
  let ι := {T : Finset (Fin n) // 2 ≤ wt Sig T}
  let b : ℝ → Option ι → Grassmann n := fun ε o =>
    match o with
    | none => x0
    | some T => x0 + ε • Bs n T.1
  have hbG : ∀ ε o, b ε o ∈ Gw Sig 2 := by
    intro ε o
    cases o with
    | none => exact hx0
    | some T => exact Submodule.add_mem _ hx0 (Submodule.smul_mem _ _ (B_mem_Gw T.2))
  have hb0 : ∀ o, b 0 o = x0 := by
    intro o; cases o <;> simp [b]
  have hbC : ∀ o, Cts (fun ε => b ε o) := by
    intro o
    cases o with
    | none => exact Cts.const x0
    | some T => exact Cts.affine x0 (Bs n T.1)
  -- 各 k ∈ [1, r] と f : Fin k → Option ι で、ε → 0+ で g_k(積) > 0
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ k ∈ Finset.Icc 1 r, ∀ f : Fin k → Option ι,
      0 < g k ((List.ofFn fun i => b ε (f i)).prod) := by
    rw [Filter.eventually_all_finset]
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Filter.eventually_all]
    intro f
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    have hcont : Continuous fun ε => g k ((List.ofFn fun i => b ε (f i)).prod) := by
      have hc := Cts.list_prod (fun o ε => b ε o) hbC (List.ofFn f)
      have e : (fun ε => g k ((List.ofFn fun i => b ε (f i)).prod)) =
          fun ε => coeff (Tk k) (x0 ^ k) * coeff (Tk k) (((List.ofFn f).map fun o => b ε o).prod) := by
        funext ε
        simp only [g, if_pos hk, LinearMap.smul_apply, smul_eq_mul, List.map_ofFn]
        rfl
      rw [e]
      exact continuous_const.mul (hc (Tk k))
    have h0 : 0 < g k ((List.ofFn fun i => b 0 (f i)).prod) := by
      simp only [hb0, List.ofFn_const, List.prod_replicate, g, if_pos hk, LinearMap.smul_apply,
        smul_eq_mul]
      exact mul_self_pos.2 (hck k hk.1 hk.2)
    exact (hcont.tendsto 0).eventually (lt_mem_nhds h0)
  obtain ⟨ε, hε, hεpos⟩ := (hev.and self_mem_nhdsWithin).exists
  have hεpos' : 0 < ε := hεpos
  let B : Set (Grassmann n) := Set.range (b ε)
  have hBG : ∀ a ∈ B, a ∈ Gw Sig 2 := by rintro _ ⟨o, rfl⟩; exact hbG ε o
  -- 語は重みの高いフィルトレーションに入る
  have hword : ∀ l : List (Grassmann n), (∀ a ∈ l, a ∈ B) → l.prod ∈ Gw Sig (2 * l.length) :=
    fun l hl => list_prod_mem_Gw fun a ha => hBG a (hl a ha)
  have hlong' : ∀ w ∈ wordsGe B (r + 1), w = 0 := by
    rintro _ ⟨l, hl, hlB, rfl⟩
    exact Gw_eq_zero hlong (Gw_antitone (by omega) (hword l hlB))
  have hvan : ∀ k, ∀ w ∈ wordsGe B (k + 1), g k w = 0 := by
    rintro k _ ⟨l, hl, hlB, rfl⟩
    simp only [g]
    split_ifs with hk
    · rw [LinearMap.smul_apply, Gw_antitone (by omega : 2 * k + 2 ≤ 2 * l.length) (hword l hlB)
        (Tk k) (hTk k hk.1 hk.2), smul_zero]
    · rfl
  have hpos : ∀ k, 1 ≤ k → k < r + 1 → ∀ w ∈ wordsEq B k, w ≠ 0 → 0 < g k w := by
    rintro k hk1 hk2 _ ⟨l, rfl, hlB, rfl⟩ _
    have hex : ∀ i : Fin l.length, ∃ o, b ε o = l.get i := fun i => hlB _ (List.get_mem l i)
    choose f hf using hex
    have hl : l = List.ofFn fun i => b ε (f i) := by
      apply List.ext_get (by simp)
      intro i h1 h2
      simp only [List.get_eq_getElem, List.getElem_ofFn]
      exact (hf ⟨i, h1⟩).symm
    have := hε l.length (Finset.mem_Icc.2 ⟨hk1, by omega⟩) f
    rw [hl, List.length_ofFn]
    exact this
  let P := hierCone B (r + 1) (by omega) g hlong' hpos hvan
  refine ⟨P, fun T hT => ?_⟩
  have hmem : ∀ o, b ε o ∈ {x | x ∈ P ∧ x ∈ maxIdeal n} := fun o =>
    ⟨subset_hierCone B (r + 1) (by omega) g hlong' hpos hvan ⟨o, rfl⟩,
      body_eq_zero_of_Gw (hbG ε o)⟩
  have e : Bs n T = ε⁻¹ • (b ε (some ⟨T, hT⟩) - b ε none) := by
    simp only [b, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hεpos'.ne', one_smul]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span (hmem (some ⟨T, hT⟩)))
    (Submodule.subset_span (hmem none)))

/-! ## 次元の計算 -/

theorem card_wt_lt_two (Sig : Finset (Fin n)) :
    (Finset.univ.filter fun T : Finset (Fin n) => wt Sig T < 2).card = 1 + (n - Sig.card) := by
  classical
  have e : (Finset.univ.filter fun T : Finset (Fin n) => wt Sig T < 2) =
      insert ∅ ((Finset.univ \ Sig).image fun i => ({i} : Finset (Fin n))) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image,
      Finset.mem_sdiff]
    constructor
    · intro h
      unfold wt at h
      rcases Nat.lt_or_ge T.card 1 with h0 | h1
      · left; exact Finset.card_eq_zero.1 (by omega)
      · right
        obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 (by omega : T.card = 1)
        refine ⟨i, fun hi => ?_, rfl⟩
        have : ({i} ∩ Sig : Finset (Fin n)).card = 1 := by
          rw [Finset.singleton_inter_of_mem hi, Finset.card_singleton]
        rw [this, Finset.card_singleton] at h; omega
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · simp [wt]
      · simp [wt, Finset.singleton_inter_of_notMem hi]
  rw [e, Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (fun _ _ h =>
    Finset.singleton_injective h), Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin]
  · ring
  · simp

theorem finrank_le_of_G2 (Sig : Finset (Fin n)) (V : Submodule ℝ (Grassmann n))
    (hV : ∀ T, 2 ≤ wt Sig T → Bs n T ∈ V) : 2 ^ n - (1 + (n - Sig.card)) ≤ finrank ℝ V := by
  classical
  let ι := {T : Finset (Fin n) // 2 ≤ wt Sig T}
  have hli : LinearIndependent ℝ (fun T : ι => Bs n T.1) :=
    (Bs n).linearIndependent.comp _ Subtype.val_injective
  have h1 : finrank ℝ (Submodule.span ℝ (Set.range fun T : ι => Bs n T.1)) = Fintype.card ι :=
    finrank_span_eq_card hli
  have h2 : Submodule.span ℝ (Set.range fun T : ι => Bs n T.1) ≤ V :=
    Submodule.span_le.2 (by rintro _ ⟨T, rfl⟩; exact hV T.1 T.2)
  have h3 : Fintype.card ι = 2 ^ n - (1 + (n - Sig.card)) := by
    rw [Fintype.card_subtype, ← card_wt_lt_two Sig]
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun T : Finset (Fin n) => wt Sig T < 2)
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at this
    have e : (Finset.univ.filter fun T : Finset (Fin n) => ¬ wt Sig T < 2) =
        Finset.univ.filter fun T => 2 ≤ wt Sig T := by
      apply Finset.filter_congr; intro T _; omega
    rw [e] at this
    omega
  rw [← h3, ← h1]
  exact Submodule.finrank_mono h2

/-! ## 具体的な `x_0` -/

theorem bpair_eq (j : ℕ) (h : 2 * j + 1 < n) :
    bpair n j = ι' (⟨2 * j, by omega⟩ : Fin n) * ι' ⟨2 * j + 1, h⟩ := by
  simp [bpair, θv, ι', h, show 2 * j < n by omega]

theorem bpair_mem_Gw (Sig : Finset (Fin n)) (j : ℕ) : bpair n j ∈ Gw Sig 2 := by
  by_cases h : 2 * j + 1 < n
  · intro T hT
    rw [bpair_eq j h]
    by_contra hc
    have hw := coeff_word_ne_zero (L := [⟨2 * j, by omega⟩, ⟨2 * j + 1, h⟩])
      (by simpa using hc)
    have hcard : T.card = 2 := by
      rw [← hw.2, List.toFinset_card_of_nodup hw.1]; rfl
    unfold wt at hT; omega
  · have : bpair n j = 0 := by
      simp only [bpair, θv, dif_neg (show ¬ (2 * j + 1 < n) from h), map_zero, mul_zero]
    rw [this]; exact Submodule.zero_mem _

theorem ιMulti_θv_eq (k : ℕ) (hk : k ≤ n) :
    ιMulti ℝ k (fun i : Fin k => θv n i) =
      ((List.ofFn fun i : Fin k => (⟨i, by omega⟩ : Fin n)).map ι').prod := by
  rw [ιMulti_apply, List.map_ofFn]
  congr 1
  apply List.ext_get (by simp)
  intro i h1 h2
  simp [θv, ι', show i < n by simp at h1; omega]

theorem σU_bpair (U : Finset (Fin n)) (j : ℕ) (h : 2 * j + 1 < n) :
    σU U (bpair n j) = if (⟨2 * j, by omega⟩ : Fin n) ∈ U ∨ (⟨2 * j + 1, h⟩ : Fin n) ∈ U then 0
      else bpair n j := by
  rw [bpair_eq j h, map_mul, σU_ι', σU_ι']
  split_ifs <;> simp_all

/-- `n = 2r`（`r ≥ 1`）の場合の `x_0 = Σ_{j<r} θ_{2j}θ_{2j+1}`。 -/
theorem even_hpow (r : ℕ) (hn : n = 2 * r) (Sig : Finset (Fin n)) (hSig : Sig.card ≤ 1) :
    ∀ k, 1 ≤ k → k ≤ r → ∃ T, wt Sig T < 2 * k + 2 ∧
      coeff T ((∑ j ∈ Finset.range r, bpair n j) ^ k) ≠ 0 := by
  classical
  intro k hk1 hkr
  let L : List (Fin n) := List.ofFn fun i : Fin (2 * k) => (⟨i, by omega⟩ : Fin n)
  have hLnd : L.Nodup := by
    apply List.nodup_ofFn.2
    intro a b h; ext; simpa using congrArg Fin.val h
  have hLs : L.Pairwise (· ≤ ·) := by
    rw [List.pairwise_ofFn]; intro a b hab; exact Fin.mk_le_mk.2 (le_of_lt hab)
  refine ⟨L.toFinset, ?_, ?_⟩
  · have := wt_le Sig L.toFinset
    have hc : L.toFinset.card = 2 * k := by
      rw [List.toFinset_card_of_nodup hLnd]; simp [L]
    omega
  · let U : Finset (Fin n) := Finset.univ.filter fun i => 2 * k ≤ (i : ℕ)
    have hdisj : Disjoint L.toFinset U := by
      rw [Finset.disjoint_left]
      intro a ha haU
      simp only [L, List.mem_toFinset, List.mem_ofFn] at ha
      obtain ⟨i, rfl⟩ := ha
      simp [U] at haU; omega
    have hσ : σU U (∑ j ∈ Finset.range r, bpair n j) = ∑ j ∈ Finset.range k, bpair n j := by
      rw [map_sum, ← Finset.sum_range_add_sum_Ico _ hkr]
      have h1 : ∑ j ∈ Finset.range k, σU U (bpair n j) = ∑ j ∈ Finset.range k, bpair n j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [σU_bpair U j (by omega), if_neg]
        simp [U]; omega
      have h2 : ∑ j ∈ Finset.Ico k r, σU U (bpair n j) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        rw [σU_bpair U j (by omega), if_pos]
        left; simp [U]; omega
      rw [h1, h2, add_zero]
    have hcU : ∀ x, coeff L.toFinset x = coeff L.toFinset (σU U x) := fun x => by
      rw [coeff_σU, if_pos hdisj]
    rw [hcU, map_pow, hσ,
      (pow_sum_sq_zero (bpair n) (bpair_comm n) (bpair_sq n) k).1, prod_bpair,
      ιMulti_θv_eq (2 * k) (by omega), map_nsmul, coeff_prod_sorted _ hLnd hLs, if_pos rfl]
    simp [Nat.factorial_ne_zero]

/-- `n = 2r - 1`（`r ≥ 2`）の場合の `x_0 = θ_{n-1} + Σ_{j<r-1} θ_{2j}θ_{2j+1}`。 -/
theorem odd_hpow (r : ℕ) (hr : 2 ≤ r) (hn : n = 2 * r - 1) (Sig : Finset (Fin n))
    (hSig : Sig.card ≤ 2) :
    ∀ k, 1 ≤ k → k ≤ r → ∃ T, wt Sig T < 2 * k + 2 ∧
      coeff T ((ι' (⟨n - 1, by omega⟩ : Fin n) + ∑ j ∈ Finset.range (r - 1), bpair n j) ^ k) ≠ 0 := by
  classical
  intro k hk1 hkr
  set o := ι' (⟨n - 1, by omega⟩ : Fin n)
  let L : List (Fin n) := (⟨n - 1, by omega⟩ : Fin n) ::
    List.ofFn fun i : Fin (2 * (k - 1)) => (⟨i, by omega⟩ : Fin n)
  have hLnd : L.Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_ofFn, not_exists]
      intro i h; have := congrArg Fin.val h; simp at this; omega
    · apply List.nodup_ofFn.2
      intro a b h; ext; simpa using congrArg Fin.val h
  refine ⟨L.toFinset, ?_, ?_⟩
  · have := wt_le Sig L.toFinset
    have hc : L.toFinset.card = 2 * (k - 1) + 1 := by
      rw [List.toFinset_card_of_nodup hLnd]; simp [L]
    omega
  · let U : Finset (Fin n) := Finset.univ.filter fun i => 2 * (k - 1) ≤ (i : ℕ) ∧ (i : ℕ) < n - 1
    have hdisj : Disjoint L.toFinset U := by
      rw [Finset.disjoint_left]
      intro a ha haU
      simp only [L, List.mem_toFinset, List.mem_cons, List.mem_ofFn] at ha
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at haU
      rcases ha with rfl | ⟨i, rfl⟩
      · simp at haU
      · simp at haU; omega
    have hσo : σU U o = o := by
      rw [σU_ι', if_neg]; simp [U]
    have hσ : σU U (∑ j ∈ Finset.range (r - 1), bpair n j) =
        ∑ j ∈ Finset.range (k - 1), bpair n j := by
      rw [map_sum, ← Finset.sum_range_add_sum_Ico _ (show k - 1 ≤ r - 1 by omega)]
      have h1 : ∑ j ∈ Finset.range (k - 1), σU U (bpair n j) =
          ∑ j ∈ Finset.range (k - 1), bpair n j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [σU_bpair U j (by omega), if_neg]
        simp [U]; omega
      have h2 : ∑ j ∈ Finset.Ico (k - 1) (r - 1), σU U (bpair n j) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        rw [σU_bpair U j (by omega), if_pos]
        left; simp [U]; omega
      rw [h1, h2, add_zero]
    set e := ∑ j ∈ Finset.range (k - 1), bpair n j
    have hoe : o * e = e * o := by
      refine (Commute.sum_right _ _ _ fun j _ => ?_).eq
      have := homog_anticomm (ι_mem_one (Pi.single (⟨n - 1, by omega⟩ : Fin n) (1 : ℝ)))
        (bpair_mem n j)
      have h2 : ((-1 : ℤˣ) ^ (2 * 1)) = 1 := by decide
      rw [h2, one_smul] at this
      exact this
    have hpw1 : e ^ (k - 1) = (k - 1).factorial • ((List.range (k - 1)).map (bpair n)).prod :=
      (pow_sum_sq_zero (bpair n) (bpair_comm n) (bpair_sq n) (k - 1)).1
    have hpw2 : e ^ (k - 1 + 1) = 0 :=
      (pow_sum_sq_zero (bpair n) (bpair_comm n) (bpair_sq n) (k - 1)).2
    have hkey : (o + e) ^ k = k • ((k - 1).factorial • (L.map ι').prod) := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hpw1 hpw2 ⊢
      rw [pow_add_of_sq_zero hoe (ι_sq_zero _), hpw2, zero_add, hpw1, prod_bpair,
        ιMulti_θv_eq (2 * m) (by omega)]
      simp only [L, Nat.add_sub_cancel, List.map_cons, List.prod_cons, mul_smul_comm]
      rfl
    have hcU : ∀ x, coeff L.toFinset x = coeff L.toFinset (σU U x) := fun x => by
      rw [coeff_σU, if_pos hdisj]
    rw [hcU, map_pow, map_add, hσo, hσ, hkey, map_nsmul, map_nsmul]
    have hc := coeff_prod_ne_zero hLnd
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul, smul_eq_mul]
    exact mul_ne_zero (by exact_mod_cast (by omega : k ≠ 0))
      (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) hc)

/-! ## 主定理 -/

/-- **定理 1 の下界**: `n ≥ 2` なら、`dim span(P ∩ 𝔪) ≥ 2^n - n + (n mod 2)` となる ℝ-cone
`P ⊆ Λ_n` が存在する。 -/
theorem delta_lower (n : ℕ) (hn : 2 ≤ n) :
    ∃ P : RCone (Grassmann n),
      2 ^ n - n + n % 2 ≤ finrank ℝ (Submodule.span ℝ {x | x ∈ P ∧ x ∈ maxIdeal n}) := by
  classical
  rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
  · -- n = 2r
    have hn' : n = 2 * r := by omega
    obtain ⟨Sig, hSigdef⟩ : ∃ S : Finset (Fin n), S = {⟨0, by omega⟩} := ⟨_, rfl⟩
    have hSig : Sig.card = 1 := by rw [hSigdef]; exact Finset.card_singleton _
    obtain ⟨P, hP⟩ := exists_cone_span_G2 Sig r (by rw [hSig]; omega)
      (∑ j ∈ Finset.range r, bpair n j)
      (Submodule.sum_mem _ fun j _ => bpair_mem_Gw Sig j)
      (even_hpow r hn' Sig (by rw [hSig]))
    refine ⟨P, ?_⟩
    have := finrank_le_of_G2 Sig _ hP
    have h2 : n < 2 ^ n := Nat.lt_two_pow_self
    rw [hSig] at this
    have : n % 2 = 0 := by omega
    omega
  · -- n = 2r + 1 = 2(r+1) - 1
    have hn' : n = 2 * (r + 1) - 1 := by omega
    obtain ⟨Sig, hSigdef⟩ : ∃ S : Finset (Fin n), S = {⟨0, by omega⟩, ⟨n - 1, by omega⟩} :=
      ⟨_, rfl⟩
    have hSig : Sig.card = 2 := by
      rw [hSigdef]
      apply Finset.card_pair
      intro h; have := congrArg Fin.val h; simp at this; omega
    have hlast : (⟨n - 1, by omega⟩ : Fin n) ∈ Sig := by rw [hSigdef]; simp
    have hoG : ι' (⟨n - 1, by omega⟩ : Fin n) ∈ Gw Sig 2 := by
      intro T hT
      by_contra hc
      have hw := coeff_word_ne_zero (T := T) (L := [⟨n - 1, by omega⟩]) (by simpa using hc)
      have hT1 : T = {⟨n - 1, by omega⟩} := by rw [← hw.2]; simp
      rw [hT1] at hT
      unfold wt at hT
      rw [Finset.singleton_inter_of_mem hlast, Finset.card_singleton] at hT
      omega
    have hpow := odd_hpow (r + 1) (by omega) hn' Sig (by rw [hSig])
    have hx0 : ι' (⟨n - 1, by omega⟩ : Fin n) + ∑ j ∈ Finset.range (r + 1 - 1), bpair n j ∈
        Gw Sig 2 :=
      Submodule.add_mem _ hoG (Submodule.sum_mem _ fun j _ => bpair_mem_Gw Sig j)
    have hl : n + Sig.card < 2 * (r + 1 + 1) := by rw [hSig]; omega
    obtain ⟨P, hP⟩ := exists_cone_span_G2 Sig (r + 1) hl _ hx0 hpow
    refine ⟨P, ?_⟩
    have := finrank_le_of_G2 Sig _ hP
    have h2 : n < 2 ^ n := Nat.lt_two_pow_self
    rw [hSig] at this
    have : n % 2 = 1 := by omega
    omega

end PositiveCones
