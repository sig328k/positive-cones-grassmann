/-
# Grassmann 代数: 鋭さと rank（論文 Lemma 2.3 後半, Corollary 5.2, 5.3）

* `ιMulti_ne_zero` : 一次独立なベクトル `v₁, …, v_k` について `v₁ ∧ ⋯ ∧ v_k ≠ 0`。
* `prod_ne_zero_of_linearIndependent` : `z_i = ℓ_i + (2 次以上)` で `ℓ_i` が一次独立なら
  `z_1 ⋯ z_r ≠ 0`（積の `r` 次成分が `ℓ_1 ∧ ⋯ ∧ ℓ_r` だから）。
* `rank_upper` : **Corollary 5.2**。正錐の元 `z_1, …, z_r ∈ P ∩ 𝔪` の線形部分が一次独立なら
  `r ≤ ⌈n/2⌉`。
* `total_imp_le_one` : **Corollary 5.3（⇒）**。`Λ_n` に全順序となる正錐があれば `n ≤ 1`。
* `nil_index_sharp` : **Lemma 2.3 後半**。`x^{⌈n/2⌉} ≠ 0` となる `x ∈ 𝔪` がある。
* `exists_total_iff` : **Corollary 5.3**。全順序となる正錐がある ⟺ `n ≤ 1`。
  （`n = 1` は `Λ_1 ≅ ℝ[ε]` と双対数の分類から、`n = 0` は `Λ_0 ≅ ℝ` から。）
-/
import PositiveCones.Grassmann
import PositiveCones.DualNumbers
import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs
import Mathlib.LinearAlgebra.ExteriorPower.Basis

namespace PositiveCones

open ExteriorAlgebra

section Tools

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

local notation "Λ" => ExteriorAlgebra ℝ M

/-- 一次独立なベクトルの外積は 0 でない。 -/
theorem ιMulti_ne_zero {k : ℕ} {v : Fin k → M} (hv : LinearIndependent ℝ v) :
    ιMulti ℝ k v ≠ 0 := by
  have hli := exteriorPower.ιMulti_family_linearIndependent_field (n := k) hv
  let s : Set.powersetCard (Fin k) k :=
    Set.powersetCard.ofFinEmbEquiv (OrderIso.refl (Fin k)).toOrderEmbedding
  have hs : (Set.powersetCard.ofFinEmbEquiv.symm s) = (OrderIso.refl (Fin k)).toOrderEmbedding :=
    Equiv.symm_apply_apply _ _
  have h1 := hli.ne_zero s
  intro h
  apply h1
  apply Subtype.ext
  simp only [exteriorPower.ιMulti_family, hs, exteriorPower.ιMulti_apply_coe,
    ZeroMemClass.coe_zero]
  have hv' : v ∘ ⇑(OrderIso.refl (Fin k)).toOrderEmbedding = v := rfl
  rw [hv']
  exact h

/-- `F_d` の元の `j` 次成分は `j < d` なら 0。 -/
theorem filt_component_zero {d j : ℕ} (hj : j < d) {x : Λ} (hx : x ∈ filt M d) :
    (DirectSum.decompose (fun i : ℕ => ⋀[ℝ]^i M) x j : Λ) = 0 := by
  refine Submodule.iSup_induction _
    (motive := fun x => (DirectSum.decompose (fun i : ℕ => ⋀[ℝ]^i M) x j : Λ) = 0) hx ?_ ?_ ?_
  · intro k a ha
    exact DirectSum.decompose_of_mem_ne _ ha (by have := k.2; omega)
  · simp
  · intro a b ha hb
    simp [DirectSum.decompose_add, ha, hb]

/-- `Λ^r ∩ F_{r+1} = 0`。 -/
theorem homog_filt_eq_zero {r : ℕ} {x : Λ} (hx : x ∈ ⋀[ℝ]^r M) (hf : x ∈ filt M (r + 1)) :
    x = 0 := by
  rw [← DirectSum.decompose_of_mem_same (fun i : ℕ => ⋀[ℝ]^i M) hx]
  exact filt_component_zero (Nat.lt_succ_self r) hf

/-- `F_d`（`d ≥ 1`）の元の body は 0。 -/
theorem algebraMapInv_filt {d : ℕ} (hd : 1 ≤ d) {x : Λ} (hx : x ∈ filt M d) :
    algebraMapInv x = 0 := by
  refine Submodule.iSup_induction _ (motive := fun x => algebraMapInv x = 0) hx ?_ ?_ ?_
  · intro k a ha; exact algebraMapInv_homog (le_trans hd k.2) ha
  · simp
  · intro a b ha hb; rw [map_add, ha, hb, add_zero]

theorem ι_mem_one (v : M) : ι ℝ v ∈ ⋀[ℝ]^1 M := by
  rw [exteriorPower, pow_one]; exact LinearMap.mem_range_self _ v

/-- 積の展開: `a_i ∈ Λ^1`, `h_i ∈ F_2` なら `∏(a_i + h_i) - ∏ a_i ∈ F_{r+1}` かつ `∏ a_i ∈ Λ^r`。 -/
theorem prod_add_filt {r : ℕ} (a h : Fin r → Λ) (ha : ∀ i, a i ∈ ⋀[ℝ]^1 M)
    (hh : ∀ i, h i ∈ filt M 2) :
    (List.ofFn a).prod ∈ ⋀[ℝ]^r M ∧
      (List.ofFn fun i => a i + h i).prod - (List.ofFn a).prod ∈ filt M (r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun i => a i.succ) (fun i => h i.succ) (fun i => ha _) (fun i => hh _)
    simp only [List.ofFn_succ, List.prod_cons]
    set A' := (List.ofFn fun i : Fin r => a i.succ).prod
    set B' := (List.ofFn fun i : Fin r => a i.succ + h i.succ).prod
    refine ⟨?_, ?_⟩
    · have := Submodule.mul_mem_mul (ha 0) ih1
      rw [exteriorPower, ← pow_add, add_comm] at this
      exact this
    · have e : (a 0 + h 0) * B' - a 0 * A' =
          a 0 * (B' - A') + h 0 * A' + h 0 * (B' - A') := by noncomm_ring
      rw [e]
      have hA' : A' ∈ filt M r := mem_filt le_rfl ih1
      have ha0 : a 0 ∈ filt M 1 := mem_filt le_rfl (ha 0)
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · have := filt_mul ha0 ih2
        rwa [show 1 + (r + 1) = r + 1 + 1 by ring] at this
      · exact filt_antitone (by omega) (filt_mul (hh 0) hA')
      · exact filt_antitone (by omega) (filt_mul (hh 0) ih2)

/-- `z_i - ι(ℓ_i) ∈ F_2` で `ℓ` が一次独立なら `z_1 ⋯ z_r ≠ 0`。 -/
theorem prod_ne_zero_of_linearIndependent {r : ℕ} {ℓ : Fin r → M} (hℓ : LinearIndependent ℝ ℓ)
    (z : Fin r → Λ) (hz : ∀ i, z i - ι ℝ (ℓ i) ∈ filt M 2) : (List.ofFn z).prod ≠ 0 := by
  obtain ⟨h1, h2⟩ := prod_add_filt (fun i => ι ℝ (ℓ i)) (fun i => z i - ι ℝ (ℓ i))
    (fun i => ι_mem_one _) hz
  simp only [add_sub_cancel] at h2
  intro hzero
  rw [hzero, zero_sub] at h2
  have h3 : (List.ofFn fun i => ι ℝ (ℓ i)).prod ∈ filt M (r + 1) := by
    simpa using Submodule.neg_mem _ h2
  have := homog_filt_eq_zero h1 h3
  rw [← ιMulti_apply] at this
  exact ιMulti_ne_zero hℓ this

end Tools

/-- **論文 Corollary 5.2**: `z_1, …, z_r ∈ P` で、線形部分 `ℓ_i`（`z_i - ℓ_i` が 2 次以上）が
一次独立なら `r ≤ ⌈n/2⌉`。（`z_i ∈ 𝔪` は仮定から従う。） -/
theorem rank_upper (n : ℕ) (P : PositiveCone (Grassmann n)) {r : ℕ} {ℓ : Fin r → (Fin n → ℝ)}
    (hℓ : LinearIndependent ℝ ℓ) (z : Fin r → Grassmann n) (hP : ∀ i, z i ∈ P)
    (hz : ∀ i, z i - ι ℝ (ℓ i) ∈ filt (Fin n → ℝ) 2) : r ≤ (n + 1) / 2 := by
  by_contra hr
  push Not at hr
  have hN : nilBound n ≤ r := by unfold nilBound; omega
  let z' : Fin (nilBound n) → Grassmann n := fun i => z (Fin.castLE hN i)
  have hm : ∀ i, z' i ∈ maxIdeal n := by
    intro i
    show ExteriorAlgebra.algebraMapInv (z' i) = 0
    have h1 := algebraMapInv_filt (by norm_num) (hz (Fin.castLE hN i))
    rw [map_sub] at h1
    have hι : ExteriorAlgebra.algebraMapInv (ι ℝ (ℓ (Fin.castLE hN i))) = 0 := by
      simp [ExteriorAlgebra.algebraMapInv]
    rw [hι, sub_zero] at h1
    exact h1
  have h0 := grassmann_upper n P z' (fun i => hP _) hm 1
  simp only [word, Equiv.Perm.coe_one, id] at h0
  exact prod_ne_zero_of_linearIndependent (hℓ.comp _ (Fin.castLE_injective hN)) z'
    (fun i => hz _) h0

/-- **論文 Corollary 5.3（⇒）**: 全順序となる正錐（`P ∪ (-P) = Λ_n`）があれば `n ≤ 1`。 -/
theorem total_imp_le_one (n : ℕ) (P : PositiveCone (Grassmann n))
    (htot : ∀ x : Grassmann n, x ∈ P ∨ -x ∈ P) : n ≤ 1 := by
  classical
  -- 各 θ_i の符号を選ぶ
  let sgn : Fin n → ℝ := fun i => if ι ℝ (Pi.single i (1 : ℝ)) ∈ P then 1 else -1
  let ℓ : Fin n → (Fin n → ℝ) := fun i => sgn i • Pi.single i 1
  have hℓ : LinearIndependent ℝ ℓ := by
    have h := (Pi.basisFun ℝ (Fin n)).linearIndependent.units_smul
      (fun i => if ι ℝ (Pi.single i (1 : ℝ)) ∈ P then (1 : ℝˣ) else -1)
    convert h using 1
    ext i : 1
    by_cases hi : ι ℝ (Pi.single i (1 : ℝ)) ∈ P <;> simp [ℓ, sgn, hi]
  have hP : ∀ i, ι ℝ (ℓ i) ∈ P := by
    intro i
    simp only [ℓ, sgn, map_smul]
    split_ifs with h
    · simpa using h
    · rcases htot (ι ℝ (Pi.single i 1)) with h' | h'
      · exact absurd h' h
      · simpa using h'
  have := rank_upper n P hℓ (fun i => ι ℝ (ℓ i)) hP (fun i => by simp)
  omega

/-! ## Lemma 2.3 の後半（鋭さ） -/

section Sharp

variable {A : Type*} [Ring A]

/-- 互いに可換で平方が 0 の元 `b_0, …, b_{k-1}` について
`(∑ b_j)^k = k! · b_0 ⋯ b_{k-1}` かつ `(∑ b_j)^{k+1} = 0`。 -/
theorem pow_sum_sq_zero (b : ℕ → A) (hc : ∀ i j, Commute (b i) (b j)) (hsq : ∀ i, b i * b i = 0)
    (k : ℕ) :
    (∑ j ∈ Finset.range k, b j) ^ k = k.factorial • ((List.range k).map b).prod ∧
      (∑ j ∈ Finset.range k, b j) ^ (k + 1) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    set E := ∑ j ∈ Finset.range k, b j
    have hcomm : b k * E = E * b k := (Commute.sum_right _ _ _ fun j _ => hc k j).eq
    rw [Finset.sum_range_succ, add_comm E (b k)]
    have hp : ((List.range (k + 1)).map b).prod = b k * ((List.range k).map b).prod := by
      rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton]
      exact (Commute.list_prod_left _ _ fun x hx => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx; exact hc j k).eq
    refine ⟨?_, ?_⟩
    · rw [pow_add_of_sq_zero hcomm (hsq k), ih2, ih1, zero_add, mul_smul_comm, smul_smul, hp,
        Nat.factorial_succ]
    · rw [pow_add_of_sq_zero hcomm (hsq k), pow_succ, ih2, zero_mul]
      simp

end Sharp

/-- 標準基底ベクトル `θ_m`（`m ≥ n` なら 0）。 -/
noncomputable def θv (n m : ℕ) : Fin n → ℝ := if h : m < n then Pi.single ⟨m, h⟩ 1 else 0

/-- `b_j = θ_{2j} θ_{2j+1}` -/
noncomputable def bpair (n j : ℕ) : Grassmann n := ι ℝ (θv n (2 * j)) * ι ℝ (θv n (2 * j + 1))

theorem bpair_mem (n j : ℕ) : bpair n j ∈ ⋀[ℝ]^2 (Fin n → ℝ) := by
  have := Submodule.mul_mem_mul (ι_mem_one (θv n (2 * j))) (ι_mem_one (θv n (2 * j + 1)))
  rw [exteriorPower, ← pow_add] at this
  exact this

theorem bpair_comm (n i j : ℕ) : Commute (bpair n i) (bpair n j) := by
  have := homog_anticomm (bpair_mem n i) (bpair_mem n j)
  have h4 : ((-1 : ℤˣ) ^ (2 * 2)) = 1 := by decide
  rw [h4, one_smul] at this
  exact this

theorem bpair_sq (n j : ℕ) : bpair n j * bpair n j = 0 := by
  unfold bpair
  set a := ι ℝ (θv n (2 * j))
  set c := ι ℝ (θv n (2 * j + 1))
  have h : c * a = -(a * c) := eq_neg_of_add_eq_zero_left (ι_add_mul_swap _ _)
  have ha : a * a = 0 := ι_sq_zero _
  calc a * c * (a * c) = a * (c * a) * c := by noncomm_ring
    _ = -(a * a * c * c) := by rw [h]; noncomm_ring
    _ = 0 := by rw [ha]; simp

theorem bpair_body (n j : ℕ) : ExteriorAlgebra.algebraMapInv (bpair n j) = 0 := by
  simp [bpair, ExteriorAlgebra.algebraMapInv]

/-- `b_0 ⋯ b_{s-1} = θ_0 ∧ θ_1 ∧ ⋯ ∧ θ_{2s-1}`。 -/
theorem prod_bpair (n s : ℕ) :
    ((List.range s).map (bpair n)).prod = ιMulti ℝ (2 * s) (fun i => θv n i) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, List.map_singleton,
      List.prod_singleton]
    rw [ιMulti_apply, ιMulti_apply]
    show _ = (List.ofFn fun i : Fin (2 * s + 1 + 1) => ι ℝ (θv n i)).prod
    rw [List.ofFn_succ', List.ofFn_succ', List.concat_eq_append, List.concat_eq_append,
      List.prod_append, List.prod_append]
    simp only [Fin.val_castSucc, Fin.val_last, List.prod_singleton, mul_assoc, bpair]

theorem θv_linearIndependent (n k : ℕ) (hk : k ≤ n) :
    LinearIndependent ℝ (fun i : Fin k => θv n i) := by
  have h := (Pi.basisFun ℝ (Fin n)).linearIndependent.comp (Fin.castLE hk) (Fin.castLE_injective hk)
  convert h using 1
  ext i : 1
  simp [θv, show (i : ℕ) < n by omega, Fin.castLE]

theorem nsmul_ne_zero' {n : ℕ} {x : Grassmann n} (hx : x ≠ 0) (k : ℕ) (hk : k ≠ 0) :
    k • x ≠ 0 := by
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  exact smul_ne_zero (by exact_mod_cast hk) hx

/-- **論文 Lemma 2.3 後半**: `x^{⌈n/2⌉} ≠ 0` となる `x ∈ 𝔪` が存在する
（`N(n) - 1 = ⌈n/2⌉` なので Lemma 2.3 前半の指数は最良）。 -/
theorem nil_index_sharp (n : ℕ) : ∃ x ∈ maxIdeal n, x ^ ((n + 1) / 2) ≠ 0 := by
  obtain ⟨s, hs | hs⟩ : ∃ s, n = 2 * s ∨ n = 2 * s + 1 := by
    rcases Nat.even_or_odd n with ⟨s, h⟩ | ⟨s, h⟩
    · exact ⟨s, Or.inl (by omega)⟩
    · exact ⟨s, Or.inr h⟩
  all_goals
    have hpow := pow_sum_sq_zero (bpair n) (bpair_comm n) (bpair_sq n) s
    have hp0 : ((List.range s).map (bpair n)).prod ≠ 0 := by
      rw [prod_bpair]; exact ιMulti_ne_zero (θv_linearIndependent n (2 * s) (by omega))
    have hebody : ∑ j ∈ Finset.range s, bpair n j ∈ maxIdeal n := by
      show ExteriorAlgebra.algebraMapInv _ = 0
      rw [map_sum]; exact Finset.sum_eq_zero fun j _ => bpair_body n j
  · -- n = 2s: x = ∑ b_j
    refine ⟨_, hebody, ?_⟩
    rw [show (n + 1) / 2 = s by omega, hpow.1]
    exact nsmul_ne_zero' hp0 _ (Nat.factorial_ne_zero s)
  · -- n = 2s+1: x = θ_{2s} + ∑ b_j
    set o := ι ℝ (θv n (2 * s))
    set e := ∑ j ∈ Finset.range s, bpair n j
    have hoe : o * e = e * o := by
      refine (Commute.sum_right _ _ _ fun j _ => ?_).eq
      have := homog_anticomm (ι_mem_one (θv n (2 * s))) (bpair_mem n j)
      have h2 : ((-1 : ℤˣ) ^ (2 * 1)) = 1 := by decide
      rw [h2, one_smul] at this
      exact this
    refine ⟨o + e, ?_, ?_⟩
    · show ExteriorAlgebra.algebraMapInv (o + e) = 0
      rw [map_add, show ExteriorAlgebra.algebraMapInv e = 0 from hebody]
      simp [o, ExteriorAlgebra.algebraMapInv]
    · rw [show (n + 1) / 2 = s + 1 by omega, pow_add_of_sq_zero hoe (ι_sq_zero _), hpow.2,
        zero_add, hpow.1, mul_smul_comm, smul_smul]
      refine nsmul_ne_zero' ?_ _ (by positivity)
      -- θ_{2s} ∧ θ_0 ∧ ⋯ ∧ θ_{2s-1} ≠ 0
      rw [prod_bpair]
      have : o * ιMulti ℝ (2 * s) (fun i => θv n i) =
          ιMulti ℝ (2 * s + 1) (Fin.cons (θv n (2 * s)) (fun i : Fin (2 * s) => θv n i)) := by
        rw [ιMulti_succ_apply]; rfl
      rw [this]
      apply ιMulti_ne_zero
      have hg : Function.Injective
          (Fin.cons (⟨2 * s, by omega⟩ : Fin n) (fun i : Fin (2 * s) => Fin.castLE (by omega) i) :
            Fin (2 * s + 1) → Fin n) := by
        rw [Fin.cons_injective_iff]
        refine ⟨?_, Fin.castLE_injective _⟩
        rintro ⟨i, hi⟩
        have := congrArg Fin.val hi
        simp at this; omega
      have h := (Pi.basisFun ℝ (Fin n)).linearIndependent.comp _ hg
      convert h using 1
      ext i : 1
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [θv, show 2 * s < n by omega]
      · simp [θv, show (j : ℕ) < n by omega, Fin.castLE]

/-! ## Corollary 5.3（⇐）: `n ≤ 1` なら全順序がある -/

/-- 代数同型で ℝ-cone を引き戻す。 -/
def RCone.comapEquiv {A B : Type*} [Ring A] [Algebra ℝ A] [Ring B] [Algebra ℝ B]
    (f : A ≃ₐ[ℝ] B) (P : RCone B) : RCone A where
  carrier := {x | f x ∈ P}
  zero_mem' := by show f 0 ∈ P; rw [map_zero]; exact P.toPositiveCone.zero_mem
  add_mem' := fun {a b} ha hb => by
    show f (a + b) ∈ P; rw [map_add]; exact P.toPositiveCone.add_mem ha hb
  mul_mem' := fun {a b} ha hb => by
    show f (a * b) ∈ P; rw [map_mul]; exact P.toPositiveCone.mul_mem ha hb
  pointed' := fun {a} ha hna => by
    have hna' : -f a ∈ P := by
      have : f (-a) ∈ P := hna
      rwa [map_neg] at this
    have : f a = 0 := P.toPositiveCone.pointed ha hna'
    simpa using congrArg f.symm this
  smul_mem' := fun {c} hc {a} ha => by
    show f (c • a) ∈ P; rw [map_smul]; exact P.smul_mem hc ha

theorem RCone.comapEquiv_total {A B : Type*} [Ring A] [Algebra ℝ A] [Ring B] [Algebra ℝ B]
    (f : A ≃ₐ[ℝ] B) (P : RCone B) (htot : ∀ y : B, y ∈ P ∨ -y ∈ P) :
    ∀ x : A, x ∈ (RCone.comapEquiv f P).toPositiveCone ∨ -x ∈ (RCone.comapEquiv f P).toPositiveCone := by
  intro x
  rcases htot (f x) with h | h
  · exact Or.inl h
  · right; show f (-x) ∈ P; rw [map_neg]; exact h

/-- `Λ_1 ≅ ℝ[ε]` -/
noncomputable def grassmann1Equiv : Grassmann 1 ≃ₐ[ℝ] DualNumber ℝ :=
  (CliffordAlgebra.equivOfIsometry
    (Q₁ := (0 : QuadraticForm ℝ (Fin 1 → ℝ))) (Q₂ := (0 : QuadraticForm ℝ ℝ))
    { toLinearEquiv := LinearEquiv.funUnique (Fin 1) ℝ ℝ
      map_app' := fun _ => rfl }).trans CliffordAlgebraDualNumber.equiv

/-- `Λ_0 ≅ ℝ` -/
noncomputable def grassmann0Equiv : Grassmann 0 ≃ₐ[ℝ] ℝ :=
  (CliffordAlgebra.equivOfIsometry
    (Q₁ := (0 : QuadraticForm ℝ (Fin 0 → ℝ))) (Q₂ := (0 : QuadraticForm ℝ Unit))
    { toLinearEquiv := LinearEquiv.ofSubsingleton _ _
      map_app' := fun _ => rfl }).trans CliffordAlgebraRing.equiv

/-- `ℝ` の通常の順序（`ℝ≥0`）。 -/
def realCone : RCone ℝ where
  carrier := {x | 0 ≤ x}
  zero_mem' := show (0 : ℝ) ≤ 0 from le_refl 0
  add_mem' := fun {a b} ha hb => show 0 ≤ a + b from add_nonneg ha hb
  mul_mem' := fun {a b} ha hb => show 0 ≤ a * b from mul_nonneg ha hb
  pointed' := fun {a} ha hna => le_antisymm (by have : (0:ℝ) ≤ -a := hna; linarith) ha
  smul_mem' := fun {c} hc {a} ha => show 0 ≤ c • a from mul_nonneg hc ha

theorem mem_realCone {x : ℝ} : x ∈ realCone ↔ 0 ≤ x := Iff.rfl

/-- **論文 Corollary 5.3**: `Λ_n` に全順序となる正錐がある ⟺ `n ≤ 1`。 -/
theorem exists_total_iff (n : ℕ) :
    (∃ P : PositiveCone (Grassmann n), ∀ x, x ∈ P ∨ -x ∈ P) ↔ n ≤ 1 := by
  constructor
  · rintro ⟨P, hP⟩; exact total_imp_le_one n P hP
  · intro hn
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · refine ⟨(RCone.comapEquiv grassmann0Equiv realCone).toPositiveCone,
        RCone.comapEquiv_total _ _ fun y => ?_⟩
      rcases le_total 0 y with h | h
      · exact Or.inl (mem_realCone.2 h)
      · exact Or.inr (mem_realCone.2 (by linarith))
    · obtain ⟨P, hI, hS⟩ := dual_converse Set.univ (Set.Ici 0)
        (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)) (fun _ _ _ _ => trivial)
      have htot := (dual_total_iff P).2 ⟨hI, by
        rw [hS]; intro h
        have : (1 : ℝ) ∈ Set.Ici (0 : ℝ) := by simp
        rw [h] at this; simp at this⟩
      exact ⟨(RCone.comapEquiv grassmann1Equiv P).toPositiveCone,
        RCone.comapEquiv_total _ _ htot⟩

end PositiveCones
