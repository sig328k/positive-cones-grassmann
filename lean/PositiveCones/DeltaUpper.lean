import PositiveCones.DeltaUpperCore
import PositiveCones.DeltaLower

namespace PositiveCones
open ExteriorAlgebra Module

variable {n : ℕ}

theorem ι_mem_Gw_one (v : Fin n → ℝ) : ι ℝ v ∈ Gw (∅ : Finset (Fin n)) 1 := by
  intro T hT
  have : T = ∅ := by
    simp only [wt, Finset.inter_empty, Finset.card_empty, add_zero] at hT
    exact Finset.card_eq_zero.1 (by omega)
  subst this
  rw [coeff_empty_eq]
  simp [algebraMapInv]

theorem exteriorPower_le_Gw (k : ℕ) :
    ⋀[ℝ]^k (Fin n → ℝ) ≤ Gw (∅ : Finset (Fin n)) k := by
  rw [← ιMulti_span_fixedDegree, Submodule.span_le]
  rintro _ ⟨v, rfl⟩
  rw [ιMulti_apply]
  have := list_prod_mem_Gw (Sig := (∅ : Finset (Fin n))) (w := 1)
    (l := List.ofFn fun i => ι ℝ (v i)) (by
      intro a ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
      exact ι_mem_Gw_one _)
  simpa using this

theorem filt_le_Gw (d : ℕ) : filt (Fin n → ℝ) d ≤ Gw (∅ : Finset (Fin n)) d := by
  apply iSup_le
  intro k
  exact (exteriorPower_le_Gw k).trans fun x hx => Gw_antitone k.2 hx

theorem map_mem_exteriorPower (g : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) {k : ℕ} {x : Grassmann n}
    (hx : x ∈ ⋀[ℝ]^k (Fin n → ℝ)) : ExteriorAlgebra.map g x ∈ ⋀[ℝ]^k (Fin n → ℝ) := by
  rw [← ιMulti_span_fixedDegree] at hx ⊢
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨v, rfl⟩
    rw [map_apply_ιMulti]
    exact Submodule.subset_span ⟨_, rfl⟩
  · simp
  · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
  · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem _ c ha

theorem map_mem_filt (g : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) {d : ℕ} {x : Grassmann n}
    (hx : x ∈ filt (Fin n → ℝ) d) : ExteriorAlgebra.map g x ∈ filt (Fin n → ℝ) d := by
  refine Submodule.iSup_induction _ (motive := fun x => ExteriorAlgebra.map g x ∈ filt (Fin n → ℝ) d)
    hx ?_ (by simp) (fun a b ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
  intro k a ha
  exact mem_filt k.2 (map_mem_exteriorPower g ha)

theorem algebraMapInv_map (g : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (x : Grassmann n) :
    algebraMapInv (ExteriorAlgebra.map g x) = algebraMapInv x := by
  have : (algebraMapInv (R := ℝ) (M := Fin n → ℝ)).comp (ExteriorAlgebra.map g) = algebraMapInv := by
    ext v; simp [algebraMapInv]
  exact congrArg (fun f : Grassmann n →ₐ[ℝ] ℝ => f x) this

theorem ι'_eq_B (j : Fin n) : ι' j = Bs n {j} := by
  have := prod_sorted (L := [j]) (by simp) (by simp)
  simpa using this

theorem linCoeff_ι (v : Fin n → ℝ) : linCoeff (ι ℝ v) = v := by
  classical
  have hv : ι ℝ v = ∑ i, v i • ι' i := by
    conv_lhs => rw [show v = ∑ i, v i • Pi.single i 1 by
      funext j; simp [Finset.sum_apply, Pi.single_apply]]
    simp [map_sum, map_smul, ι']
  funext j
  simp only [linCoeff, hv, map_sum, map_smul, ι'_eq_B, coeff_B, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.singleton_inj]
  simp

theorem linCoeff_filt {x : Grassmann n} (hx : x ∈ filt (Fin n → ℝ) 2) : linCoeff x = 0 := by
  funext j
  exact filt_le_Gw 2 hx {j} (by simp [wt])

theorem linCoeff_map (g : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) {x : Grassmann n} (hx : x ∈ maxIdeal n) :
    linCoeff (ExteriorAlgebra.map g x) = g (linCoeff x) := by
  have h := sub_linCoeff_mem_of_maxIdeal hx
  obtain ⟨f, hf, hxf⟩ : ∃ f ∈ filt (Fin n → ℝ) 2, x = ι ℝ (linCoeff x) + f :=
    ⟨_, h, by abel⟩
  have hlin : ∀ y z : Grassmann n, linCoeff (y + z) = linCoeff y + linCoeff z := by
    intro y z; funext j; simp [linCoeff]
  conv_lhs => rw [hxf]
  rw [map_add, map_apply_ι, hlin, linCoeff_ι, linCoeff_filt (map_mem_filt g hf), add_zero]

/-! ## 座標変換 -/

/-- 線形同型 `g` から誘導される `Λ_n` の代数同型。 -/
noncomputable def mapEquiv (g : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) : Grassmann n ≃ₐ[ℝ] Grassmann n :=
  AlgEquiv.ofAlgHom (ExteriorAlgebra.map (g : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))
    (ExteriorAlgebra.map (g.symm : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))
    (by rw [map_comp_map]; simp)
    (by rw [map_comp_map]; simp)

theorem mapEquiv_apply (g : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (x : Grassmann n) :
    mapEquiv g x = ExteriorAlgebra.map (g : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) x := rfl

/-- 代数同型で正錐を引き戻す。 -/
def PositiveCone.comapEquiv {A B : Type*} [Ring A] [Algebra ℝ A] [Ring B] [Algebra ℝ B]
    (f : A ≃ₐ[ℝ] B) (P : PositiveCone B) : PositiveCone A where
  carrier := {x | f x ∈ P}
  zero_mem' := by show f 0 ∈ P; rw [map_zero]; exact P.zero_mem
  add_mem' := fun {a b} ha hb => by
    show f (a + b) ∈ P; rw [map_add]; exact P.add_mem ha hb
  mul_mem' := fun {a b} ha hb => by
    show f (a * b) ∈ P; rw [map_mul]; exact P.mul_mem ha hb
  pointed' := fun {a} ha hna => by
    have hna' : -f a ∈ P := by
      have : f (-a) ∈ P := hna
      rwa [map_neg] at this
    have : f a = 0 := P.pointed ha hna'
    simpa using congrArg f.symm this

/-! ## 張る空間の元の積 -/

/-- `S` の元の `N` 個の積がすべて `0` なら、`span S` の元の `N` 個の積も `0`。 -/
theorem prod_eq_zero_of_span {A : Type*} [Ring A] [Algebra ℝ A] {N : ℕ} {S : Set A}
    (h : ∀ x : Fin N → A, (∀ i, x i ∈ S) → (List.ofFn x).prod = 0) :
    ∀ x : Fin N → A, (∀ i, x i ∈ Submodule.span ℝ S) → (List.ofFn x).prod = 0 := by
  classical
  let M := MultilinearMap.mkPiAlgebraFin ℝ N A
  have hM : ∀ x, M x = (List.ofFn x).prod := fun x => MultilinearMap.mkPiAlgebraFin_apply x
  suffices key : ∀ j, ∀ x : Fin N → A, (∀ i : Fin N, (i : ℕ) < j → x i ∈ Submodule.span ℝ S) →
      (∀ i : Fin N, j ≤ (i : ℕ) → x i ∈ S) → M x = 0 by
    intro x hx
    rw [← hM]
    exact key N x (fun i _ => hx i) (fun i hi => absurd hi (not_le.2 i.2))
  intro j
  induction j with
  | zero => intro x _ hS; rw [hM]; exact h x fun i => hS i (Nat.zero_le _)
  | succ j ih =>
    intro x hspan hS
    by_cases hj : j < N
    · let jj : Fin N := ⟨j, hj⟩
      let L := M.toLinearMap x jj
      have hL : ∀ y ∈ S, L y = 0 := by
        intro y hy
        show M (Function.update x jj y) = 0
        apply ih
        · intro i hi
          rw [Function.update_of_ne (by intro h; rw [h] at hi; simp [jj] at hi)]
          exact hspan i (by omega)
        · intro i hi
          by_cases hij : i = jj
          · rw [hij, Function.update_self]; exact hy
          · rw [Function.update_of_ne hij]
            exact hS i (by
              have : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
              omega)
      have hL' : ∀ y ∈ Submodule.span ℝ S, L y = 0 := by
        intro y hy
        have : Submodule.span ℝ S ≤ LinearMap.ker L := Submodule.span_le.2 fun y hy => hL y hy
        exact this hy
      have := hL' (x jj) (hspan jj (by simp [jj]))
      simpa [L] using this
    · apply ih x (fun i hi => hspan i (by omega))
      intro i hi; exact absurd i.2 (by omega)

/-! ## `G_2 = ker Φ` -/

theorem Gw_two_eq_ker : Gw (∅ : Finset (Fin n)) 2 = LinearMap.ker (Φ (n := n)) := by
  ext x
  simp only [LinearMap.mem_ker]
  constructor
  · intro hx
    funext o
    rw [Φ_apply]
    apply hx
    rcases o with _ | j <;> simp [wt, idx]
  · intro hx T hT
    simp only [wt, Finset.inter_empty, Finset.card_empty, add_zero] at hT
    rcases (show T.card = 0 ∨ T.card = 1 by omega) with h0 | h1
    · rw [Finset.card_eq_zero.1 h0]
      have := congrFun hx none; rwa [Φ_apply] at this
    · obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 h1
      have := congrFun hx (some j); rwa [Φ_apply] at this

theorem finrank_Gw_two : finrank ℝ (Gw (∅ : Finset (Fin n)) 2) = 2 ^ n - (n + 1) := by
  rw [Gw_two_eq_ker, finrank_ker_Φ]

/-! ## ピボット（簡約行階段形） -/

/-- 部分空間 `E ⊆ ℝ^ι` には、`dim E` 個以上の座標の集合 `Piv` で、`E → ℝ^Piv` が全射となるものがある。 -/
theorem exists_pivots {ι : Type*} [Fintype ι] [DecidableEq ι] (E : Submodule ℝ (ι → ℝ)) :
    ∃ Piv : Finset ι, finrank ℝ E ≤ Piv.card ∧
      ∀ y : ι → ℝ, ∃ v ∈ E, ∀ i ∈ Piv, v i = y i := by
  classical
  let good : Finset ι → Prop := fun S => ∀ y : ι → ℝ, ∃ v ∈ E, ∀ i ∈ S, v i = y i
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image
    (Finset.univ.powerset.filter good) Finset.card ⟨∅, by simp [good]; exact ⟨0, E.zero_mem⟩⟩
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hS hmax
  refine ⟨S, ?_, hS⟩
  by_contra hlt
  push Not at hlt
  -- 制限写像 `E → ℝ^S` は単射でない
  let r : (ι → ℝ) →ₗ[ℝ] (S → ℝ) := LinearMap.pi fun i : S => LinearMap.proj (i : ι)
  have hnot : LinearMap.ker (r.domRestrict E) ≠ ⊥ := by
    intro hk
    have := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 hk)
    rw [finrank_fintype_fun_eq_card, Fintype.card_coe] at this
    omega
  obtain ⟨⟨w, hwE⟩, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnot
  have hwS : ∀ i ∈ S, w i = 0 := by
    intro i hi
    have := congrFun (LinearMap.mem_ker.1 hw) ⟨i, hi⟩
    simpa [r] using this
  have hwne : w ≠ 0 := fun h => hw0 (by simp [h])
  obtain ⟨q, hq⟩ : ∃ q, w q ≠ 0 := by
    by_contra h; push Not at h; exact hwne (funext h)
  have hqS : q ∉ S := fun h => hq (hwS q h)
  have hgood : good (insert q S) := by
    intro y
    obtain ⟨v, hvE, hv⟩ := hS y
    refine ⟨v + ((y q - v q) / w q) • w, E.add_mem hvE (E.smul_mem _ hwE), ?_⟩
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp; ring
    · simp [hv i hi, hwS i hi]
  have := hmax _ hgood
  rw [Finset.card_insert_of_notMem hqS] at this
  omega

/-! ## 次元の評価（`solutions.md` 定理 1 の上界の主張） -/

theorem card_filter_ge (m k : ℕ) (hn : n = m + 2 * k) :
    (Finset.univ.filter fun i : Fin n => m ≤ (i : ℕ)).card = 2 * k := by
  let emb : Fin (2 * k) ↪ Fin n :=
    ⟨fun j => ⟨m + (j : ℕ), by omega⟩, fun a b h => by
      have := congrArg Fin.val h
      simp only at this
      exact Fin.ext (by omega)⟩
  have hemb : ∀ j, ((emb j : Fin n) : ℕ) = m + (j : ℕ) := fun j => rfl
  have : (Finset.univ.filter fun i : Fin n => m ≤ (i : ℕ)) =
      (Finset.univ : Finset (Fin (2 * k))).map emb := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro h; exact ⟨⟨i - m, by omega⟩, Fin.ext (by rw [hemb]; simp; omega)⟩
    · rintro ⟨j, rfl⟩; rw [hemb]; omega
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- **次元の評価**: `V` の元の `m + k` 個の積がすべて `0` で、`V` が線形部分 `θ_0, …, θ_{m-1}` の
元 `t_a`（body `0`）を含むなら、`dim (V ∩ G_2) + k ≤ 2^n - (n+1)`。 -/
theorem core_dim (m k : ℕ) (hn : n = m + 2 * k) (V : Submodule ℝ (Grassmann n))
    (hprod : ∀ x : Fin (m + k) → Grassmann n, (∀ i, x i ∈ V) → (List.ofFn x).prod = 0)
    (t : Fin m → Grassmann n) (htV : ∀ a, t a ∈ V) (ht0 : ∀ a, coeff ∅ (t a) = 0)
    (ht1 : ∀ a (i : Fin n), coeff {i} (t a) = if (i : ℕ) = a then 1 else 0) :
    finrank ℝ ↥(V ⊓ Gw (∅ : Finset (Fin n)) 2) + k ≤ 2 ^ n - (n + 1) := by
  classical
  obtain ⟨R, hRdef⟩ : ∃ R : Finset (Fin n), R = Finset.univ.filter fun i : Fin n => m ≤ (i : ℕ) :=
    ⟨_, rfl⟩
  have hR : R.card = 2 * k := by rw [hRdef]; exact card_filter_ge m k hn
  have hmemR : ∀ i, i ∈ R ↔ m ≤ (i : ℕ) := by intro i; simp [hRdef]
  let ι := {p : Finset (Fin n) // p.card = 2 ∧ p ⊆ R}
  let ρ : Grassmann n →ₗ[ℝ] (ι → ℝ) := LinearMap.pi fun p => coeff p.1
  have hρ : ∀ x p, ρ x p = coeff p.1 x := fun _ _ => rfl
  set Y := Gw (∅ : Finset (Fin n)) 2 with hY
  set U := V ⊓ Y with hU
  set E := U.map ρ with hE
  -- (1) ピボットの個数の評価
  have hcard : finrank ℝ E + k ≤ Fintype.card ι := by
    obtain ⟨Piv, hPiv, hsurj⟩ := exists_pivots E
    by_contra hlt
    push Not at hlt
    let Bp : Finset (Finset (Fin n)) := (Finset.univ \ Piv).map (Function.Embedding.subtype _)
    have hmemBp : ∀ p : ι, p.1 ∈ Bp ↔ p ∉ Piv := by
      intro p
      simp only [Bp, Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Function.Embedding.coe_subtype]
      constructor
      · rintro ⟨q, hq, hqp⟩; rwa [← Subtype.ext hqp]
      · intro h; exact ⟨p, h, rfl⟩
    have hBp2 : ∀ b ∈ Bp, b.card = 2 := by
      intro b hb
      simp only [Bp, Finset.mem_map] at hb
      obtain ⟨q, _, rfl⟩ := hb
      exact q.2.1
    have hBpcard : Bp.card < k := by
      have h1 : Bp.card = (Finset.univ \ Piv).card := Finset.card_map _
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at h1
      have := Finset.card_le_univ Piv
      omega
    obtain ⟨e, he2, heR, hed, heB, heU, huniq⟩ := greedy_matching Bp hBp2 k R hR
      (Or.inr (lt_of_le_of_lt (Finset.card_filter_le _ _) hBpcard))
    let eι : Fin k → ι := fun j => ⟨e j, he2 j, heR j⟩
    have hePiv : ∀ j, eι j ∈ Piv := by
      intro j
      by_contra h
      exact heB j ((hmemBp (eι j)).2 h)
    have hu : ∀ j, ∃ u ∈ U, coeff (e j) u = 1 ∧
        ∀ p : ι, p ∈ Piv → p.1 ≠ e j → coeff p.1 u = 0 := by
      intro j
      obtain ⟨v, hvE, hv⟩ := hsurj fun p => if p = eι j then 1 else 0
      obtain ⟨u, huU, rfl⟩ := Submodule.mem_map.1 hvE
      refine ⟨u, huU, ?_, ?_⟩
      · have := hv (eι j) (hePiv j)
        rw [hρ, if_pos rfl] at this
        exact this
      · intro p hp hpe
        have := hv p hp
        rw [hρ, if_neg (fun h => hpe (by rw [h]))] at this
        exact this
    choose u huU hue hu0 using hu
    have hne := core_coeff_ne_zero m k hn Bp e he2
      (fun j i hi => (hmemR i).1 (heR j hi)) hed heB (by rw [heU, hRdef])
      (fun p h1 h2 h3 => huniq p h1 h2 (by rw [h3, hRdef])) t ht0 ht1 u
      (fun j => (huU j).2) hue (by
        intro j p hp2 hpR hpe hpB
        have hpR' : p ⊆ R := fun i hi => (hmemR i).2 (hpR i hi)
        apply hu0 j ⟨p, hp2, hpR'⟩ _ hpe
        by_contra h
        exact hpB ((hmemBp ⟨p, hp2, hpR'⟩).2 h))
    apply hne
    rw [hprod]
    · simp
    · intro i
      refine Fin.addCases (fun a => ?_) (fun j => ?_) i
      · rw [Fin.append_left]; exact htV a
      · rw [Fin.append_right]; exact (huU j).1
  -- (2) 次元公式
  let f := ρ.domRestrict U
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_domRestrict] at h1
  let fY := ρ.domRestrict Y
  have h2 := LinearMap.finrank_range_add_finrank_ker fY
  have hsurjY : LinearMap.range fY = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro v
    refine ⟨⟨∑ p : ι, v p • Bs n p.1, ?_⟩, ?_⟩
    · refine Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (B_mem_Gw ?_)
      simp [wt, p.2.1]
    · funext q
      simp only [fY, LinearMap.domRestrict_apply, hρ, map_sum, map_smul, coeff_B, smul_eq_mul,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single q]
      · simp
      · intro p _ hp; rw [if_neg (fun h => hp (Subtype.ext h))]
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsurjY, finrank_top, finrank_fintype_fun_eq_card] at h2
  have h3 : finrank ℝ (LinearMap.ker f) ≤ finrank ℝ (LinearMap.ker fY) := by
    rw [← Submodule.finrank_map_subtype_eq U (LinearMap.ker f),
      ← Submodule.finrank_map_subtype_eq Y (LinearMap.ker fY)]
    apply Submodule.finrank_mono
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨⟨y.1, y.2.2⟩, ?_, rfl⟩
    exact hy
  have h4 : finrank ℝ Y = 2 ^ n - (n + 1) := finrank_Gw_two
  have h1' : finrank ℝ E + finrank ℝ (LinearMap.ker f) = finrank ℝ U := h1
  omega

/-! ## 主定理 -/

theorem coeff_empty_of_span (P : PositiveCone (Grassmann n)) {x : Grassmann n}
    (hx : x ∈ Submodule.span ℝ {x | x ∈ P ∧ x ∈ maxIdeal n}) : coeff ∅ x = 0 := by
  have : Submodule.span ℝ {x | x ∈ P ∧ x ∈ maxIdeal n} ≤ LinearMap.ker (coeff (n := n) ∅) := by
    rw [Submodule.span_le]
    intro y hy
    show coeff ∅ y = 0
    rw [coeff_empty_eq]; exact hy.2
  exact this hx

/-- 正錐の `P ∩ 𝔪` の元の `N(n)` 個の積は `0`（`List.ofFn` の形）。 -/
theorem prod_eq_zero_of_cone (P : PositiveCone (Grassmann n)) (N : ℕ) (hN : N = nilBound n)
    (x : Fin N → Grassmann n) (hx : ∀ i, x i ∈ Submodule.span ℝ {x | x ∈ P ∧ x ∈ maxIdeal n}) :
    (List.ofFn x).prod = 0 := by
  subst hN
  refine prod_eq_zero_of_span ?_ x hx
  intro y hy
  have := grassmann_upper n P y (fun i => (hy i).1) (fun i => (hy i).2) 1
  simpa [word] using this

/-- 標準形の場合: `span(P ∩ 𝔪)` が線形部分 `θ_0, …, θ_{m-1}`（`m = 2 + n % 2`）の元を含むとき。 -/
theorem delta_upper_of_std (P : PositiveCone (Grassmann n)) (hn : 2 ≤ n)
    (t : Fin (2 + n % 2) → Grassmann n)
    (htV : ∀ a, t a ∈ Submodule.span ℝ {x | x ∈ P ∧ x ∈ maxIdeal n})
    (ht1 : ∀ a (i : Fin n), coeff {i} (t a) = if (i : ℕ) = a then 1 else 0) :
    finrank ℝ (Submodule.span ℝ {x | x ∈ P ∧ x ∈ maxIdeal n}) ≤ 2 ^ n - n + n % 2 := by
  set V := Submodule.span ℝ {x | x ∈ P ∧ x ∈ maxIdeal n} with hV
  have hn' : n = (2 + n % 2) + 2 * ((n - (2 + n % 2)) / 2) := by omega
  have hcore := core_dim (2 + n % 2) ((n - (2 + n % 2)) / 2) hn' V
    (prod_eq_zero_of_cone P _ (by unfold nilBound; omega)) t htV
    (fun a => coeff_empty_of_span P (htV a)) ht1
  let f := (Φ (n := n)).domRestrict V
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_domRestrict] at h1
  have h2 : finrank ℝ (LinearMap.ker f) ≤ finrank ℝ ↥(V ⊓ Gw (∅ : Finset (Fin n)) 2) := by
    rw [← Submodule.finrank_map_subtype_eq V (LinearMap.ker f)]
    apply Submodule.finrank_mono
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨y.2, ?_⟩
    rw [Gw_two_eq_ker]; exact hy
  have h3 : finrank ℝ (V.map Φ) ≤ (n + 1) / 2 := finrank_map_le P
  have h4 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  omega

/-- 線形独立な `m` 個のベクトルを `e_0, …, e_{m-1}` に移す線形同型。 -/
theorem exists_equiv_std {m : ℕ} (hm : m ≤ n) (ℓ : Fin m → (Fin n → ℝ)) (hℓ : LinearIndependent ℝ ℓ) :
    ∃ g : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ), ∀ a (i : Fin n),
      g (ℓ a) i = if (i : ℕ) = a then 1 else 0 := by
  classical
  let bb := Basis.sumExtend hℓ
  have hbb : ∀ a, bb (Sum.inl a) = ℓ a := by
    intro a
    simp only [bb, Basis.sumExtend, Basis.coe_reindex, Function.comp_apply, Basis.coe_extend]
    erw [Equiv.symm_symm, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl]
    erw [Equiv.Set.sumDiffSubset_apply_inl]
    simp
  have : Finite (Basis.sumExtendIndex hℓ) := by
    have := Module.Finite.finite_basis bb
    exact Finite.of_injective (Sum.inr : _ → Fin m ⊕ _) Sum.inr_injective
  let : Fintype (Basis.sumExtendIndex hℓ) := Fintype.ofFinite _
  have hcard : Fintype.card (Fin m ⊕ Basis.sumExtendIndex hℓ) = n := by
    rw [← Module.finrank_eq_card_basis bb, finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hc' : Fintype.card (Basis.sumExtendIndex hℓ) = n - m := by
    rw [Fintype.card_sum, Fintype.card_fin] at hcard; omega
  let eqv : Fin m ⊕ Basis.sumExtendIndex hℓ ≃ Fin n :=
    (Equiv.sumCongr (Equiv.refl (Fin m)) (Fintype.equivFinOfCardEq hc')).trans
      (finSumFinEquiv.trans (finCongr (by omega : m + (n - m) = n)))
  have heqv : ∀ a, ((eqv (Sum.inl a) : Fin n) : ℕ) = a := by intro a; simp [eqv]
  let b' := bb.reindex eqv
  refine ⟨b'.equiv (Pi.basisFun ℝ (Fin n)) (Equiv.refl _), fun a i => ?_⟩
  have : ℓ a = b' (eqv (Sum.inl a)) := by
    rw [Basis.reindex_apply, Equiv.symm_apply_apply, hbb]
  rw [this, Basis.equiv_apply, Equiv.refl_apply, Pi.basisFun_apply, Pi.single_apply]
  congr 1
  apply propext
  constructor
  · rintro rfl; exact heqv a
  · intro h; exact Fin.ext (by rw [h, heqv])

/-- **`δ(n) ≤ 2^n - n + n % 2`**（`open_problems/solutions.md` 定理 1 の上界）。
下界 `delta_lower` と合わせて `δ(n) = 2^n - n + (n mod 2)`（`n ≥ 2`）。 -/
theorem delta_upper_sharp (n : ℕ) (hn : 2 ≤ n) (P : PositiveCone (Grassmann n)) :
    finrank ℝ (Submodule.span ℝ {x | x ∈ P ∧ x ∈ maxIdeal n}) ≤ 2 ^ n - n + n % 2 := by
  classical
  set V := Submodule.span ℝ {x | x ∈ P ∧ x ∈ maxIdeal n} with hV
  by_cases hd : finrank ℝ (V.map Φ) < 2 + n % 2
  · -- 線形部分の次元が小さい場合は単純な次元公式
    let f := (Φ (n := n)).domRestrict V
    have h1 := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_domRestrict] at h1
    have h2 : finrank ℝ (LinearMap.ker f) ≤ 2 ^ n - (n + 1) := by
      rw [← finrank_ker_Φ, ← Submodule.finrank_map_subtype_eq V (LinearMap.ker f)]
      apply Submodule.finrank_mono
      rintro _ ⟨y, hy, rfl⟩
      exact hy
    have h4 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
    omega
  · push Not at hd
    obtain ⟨fv, hfv⟩ := exists_linearIndependent_of_le_finrank hd
    have hpre : ∀ a, ∃ y ∈ V, Φ y = (fv a : Option (Fin n) → ℝ) :=
      fun a => Submodule.mem_map.1 (fv a).2
    choose t' ht'V ht'Φ using hpre
    have ht'0 : ∀ a, coeff ∅ (t' a) = 0 := fun a => coeff_empty_of_span P (ht'V a)
    -- 線形部分は線形独立
    have hli : LinearIndependent ℝ fun a => linCoeff (t' a) := by
      have hli2 := hfv.map' (V.map Φ).subtype (Submodule.ker_subtype _)
      rw [Fintype.linearIndependent_iff] at hli2 ⊢
      intro c hc a
      apply hli2 c _ a
      funext o
      simp only [Function.comp_apply, Submodule.subtype_apply, ← ht'Φ, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Φ_apply]
      rcases o with _ | j
      · simp only [idx]
        exact Finset.sum_eq_zero fun a _ => by rw [ht'0 a, mul_zero]
      · have := congrFun hc j
        simpa [linCoeff, idx] using this
    obtain ⟨g, hg⟩ := exists_equiv_std (by omega) _ hli
    -- 座標変換した正錐
    let Ψ := mapEquiv g
    let P' := PositiveCone.comapEquiv Ψ.symm P
    set V' := Submodule.span ℝ {x | x ∈ P' ∧ x ∈ maxIdeal n} with hV'
    have hΨm : ∀ x, x ∈ maxIdeal n → Ψ x ∈ maxIdeal n := by
      intro x hx
      show algebraMapInv (Ψ x) = 0
      rw [mapEquiv_apply, algebraMapInv_map]; exact hx
    have hΨV : V ≤ V'.comap (Ψ : Grassmann n →ₐ[ℝ] Grassmann n).toLinearMap := by
      rw [hV, Submodule.span_le]
      intro x hx
      apply Submodule.subset_span
      refine ⟨?_, hΨm x hx.2⟩
      show Ψ.symm (Ψ x) ∈ P
      rw [AlgEquiv.symm_apply_apply]; exact hx.1
    have hfin : finrank ℝ V ≤ finrank ℝ V' := by
      rw [← LinearEquiv.finrank_map_eq Ψ.toLinearEquiv V]
      apply Submodule.finrank_mono
      rintro _ ⟨x, hx, rfl⟩
      exact hΨV hx
    refine hfin.trans (delta_upper_of_std P' hn (fun a => Ψ (t' a)) (fun a => hΨV (ht'V a)) ?_)
    intro a i
    have hm : t' a ∈ maxIdeal n := by
      show algebraMapInv (t' a) = 0
      rw [← coeff_empty_eq]; exact ht'0 a
    have := congrFun (linCoeff_map (g : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) hm) i
    simp only [linCoeff] at this
    rw [mapEquiv_apply, this]
    exact hg a i

/-- **`δ(n) = 2^n - n + (n mod 2)`**（`n ≥ 2`）: 上界と下界。 -/
theorem delta_eq (n : ℕ) (hn : 2 ≤ n) :
    (∃ P : RCone (Grassmann n),
      finrank ℝ (Submodule.span ℝ {x | x ∈ P ∧ x ∈ maxIdeal n}) = 2 ^ n - n + n % 2) ∧
    ∀ P : PositiveCone (Grassmann n),
      finrank ℝ (Submodule.span ℝ {x | x ∈ P ∧ x ∈ maxIdeal n}) ≤ 2 ^ n - n + n % 2 := by
  obtain ⟨P, hP⟩ := delta_lower n hn
  exact ⟨⟨P, le_antisymm (delta_upper_sharp n hn P.toPositiveCone) hP⟩, delta_upper_sharp n hn⟩

/-- **`δ(1) = 1`**: `Λ_1` では全順序の正錐が値 `1` を実現し、上界は `delta_upper`。 -/
theorem delta_one :
    (∃ P : PositiveCone (Grassmann 1),
      finrank ℝ (Submodule.span ℝ {x | x ∈ P ∧ x ∈ maxIdeal 1}) = 1) ∧
    ∀ P : PositiveCone (Grassmann 1),
      finrank ℝ (Submodule.span ℝ {x | x ∈ P ∧ x ∈ maxIdeal 1}) ≤ 1 := by
  have hup : ∀ P : PositiveCone (Grassmann 1),
      finrank ℝ (Submodule.span ℝ {x | x ∈ P ∧ x ∈ maxIdeal 1}) ≤ 1 := fun P => by
    simpa using delta_upper P
  refine ⟨?_, hup⟩
  obtain ⟨P, hP⟩ := (exists_total_iff 1).2 le_rfl
  refine ⟨P, le_antisymm (hup P) ?_⟩
  have hθ0 : (ι' 0 : Grassmann 1) ≠ 0 := by rw [ι'_eq_B]; exact (Bs 1).ne_zero _
  have hm : ∀ s : ℝ, s • (ι' 0 : Grassmann 1) ∈ maxIdeal 1 := by
    intro s
    show algebraMapInv (s • ι' (0 : Fin 1)) = 0
    rw [map_smul]; simp [ι', algebraMapInv]
  obtain ⟨w, hwV, hw0⟩ : ∃ w ∈ Submodule.span ℝ {x | x ∈ P ∧ x ∈ maxIdeal 1}, w ≠ 0 := by
    rcases hP (ι' 0) with h | h
    · exact ⟨ι' 0, Submodule.subset_span ⟨h, by simpa using hm 1⟩, hθ0⟩
    · exact ⟨-ι' 0, Submodule.subset_span ⟨h, by simpa using hm (-1)⟩, neg_ne_zero.2 hθ0⟩
  calc 1 = finrank ℝ (Submodule.span ℝ {w}) := (finrank_span_singleton hw0).symm
    _ ≤ _ := Submodule.finrank_mono (Submodule.span_le.2 (by simpa using hwV))

end PositiveCones
