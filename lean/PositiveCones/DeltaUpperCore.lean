/-
# `δ(n)` の上界の核心部分（`open_problems/solutions.md` 補題 1.2 と定理 1 の上界の主張）

* `coeff_list_prod` : `k` 個の積の係数の展開公式。
* `core_coeff_ne_zero` : 線形部分が `θ_0, …, θ_{m-1}` の元 `t_a` と、
  貪欲マッチング `e` に合わせた `u_j`（`2` 次以上、`R` の辺 `p` での係数は `p = e_j` で `1`、
  `p` が `e_j` でも禁止辺でもなければ `0`）について、積 `t_0 ⋯ t_{m-1} u_0 ⋯ u_{k-1}` の
  最高次の係数は `0` でない。
-/
import PositiveCones.WeightFilt
import PositiveCones.Matching

namespace PositiveCones
open ExteriorAlgebra Module

variable {n : ℕ}

/-! ## 積の係数の展開公式 -/

theorem coeff_B_mul (T S : Finset (Fin n)) (y : Grassmann n) :
    coeff T (Bs n S * y) = ∑ S', coeff S' y * coeff T (Bs n S * Bs n S') := by
  rw [coeff_mul_expand, Finset.sum_eq_single S]
  · simp [coeff_B]
  · intro A _ hA
    refine Finset.sum_eq_zero fun S' _ => ?_
    rw [coeff_B, if_neg (Ne.symm hA)]; ring
  · simp

theorem coeff_list_prod (T : Finset (Fin n)) :
    ∀ (k : ℕ) (x : Fin k → Grassmann n), coeff T (List.ofFn x).prod =
      ∑ S : Fin k → Finset (Fin n),
        (∏ j, coeff (S j) (x j)) * coeff T (List.ofFn fun j => Bs n (S j)).prod
  | 0, x => by simp
  | k + 1, x => by
    rw [List.ofFn_succ, List.prod_cons, coeff_mul_expand]
    have hrest : ∀ S', coeff S' (List.ofFn fun j => x j.succ).prod =
        ∑ S : Fin k → Finset (Fin n),
          (∏ j, coeff (S j) (x j.succ)) * coeff S' (List.ofFn fun j => Bs n (S j)).prod :=
      fun S' => coeff_list_prod S' k (fun j => x j.succ)
    simp only [hrest]
    rw [← (Fin.consEquiv fun _ => Finset (Fin n)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun S0 _ => ?_
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      List.ofFn_succ, List.prod_cons]
    conv_rhs => arg 2; ext S; rw [coeff_B_mul]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun S' _ => ?_
    ring

/-! ## 語の係数 -/

theorem list_prod_B_eq (k : ℕ) (S : Fin k → Finset (Fin n)) :
    (List.ofFn fun j => Bs n (S j)).prod = ((List.ofFn fun j => (S j).sort).flatten.map ι').prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, ih fun j => S j.succ, List.ofFn_succ, List.flatten_cons,
      List.map_append, List.prod_append, B_eq_sort]

/-- 語の係数が `0` でなければ、`S_j` は互いに素で和集合は `T`、`Σ |S_j| = |T|`。 -/
theorem coeff_list_B_ne_zero {T : Finset (Fin n)} {k : ℕ} {S : Fin k → Finset (Fin n)}
    (h : coeff T (List.ofFn fun j => Bs n (S j)).prod ≠ 0) :
    (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧ Finset.univ.biUnion S = T ∧
      ∑ j, (S j).card = T.card := by
  rw [list_prod_B_eq] at h
  obtain ⟨hnd, hT⟩ := coeff_word_ne_zero h
  have hpw := (List.nodup_flatten.1 hnd).2
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have := (List.pairwise_ofFn.1 hpw) hlt
      rw [Finset.disjoint_left]
      intro a hai haj
      exact this (by simpa using hai) (by simpa using haj)
    · have := (List.pairwise_ofFn.1 hpw) hlt
      rw [Finset.disjoint_left]
      intro a hai haj
      exact this (by simpa using haj) (by simpa using hai)
  · rw [← hT]
    ext a
    simp [List.mem_flatten, List.mem_ofFn]
  · rw [← hT, List.toFinset_card_of_nodup hnd, List.length_flatten, List.map_ofFn]
    rw [List.sum_ofFn]
    simp

theorem coeff_list_B_of_partition {k : ℕ} {S : Fin k → Finset (Fin n)}
    (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j)) :
    coeff (Finset.univ.biUnion S) (List.ofFn fun j => Bs n (S j)).prod ≠ 0 := by
  rw [list_prod_B_eq]
  have hnd : (List.ofFn fun j => (S j).sort).flatten.Nodup := by
    rw [List.nodup_flatten]
    refine ⟨?_, ?_⟩
    · intro l hl
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hl
      exact Finset.sort_nodup _ _
    · apply List.pairwise_ofFn.2
      intro i j hij a hai haj
      exact Finset.disjoint_left.1 (hd i j (ne_of_lt hij)) (by simpa using hai) (by simpa using haj)
  have := coeff_prod_ne_zero hnd
  have hfs : (List.ofFn fun j => (S j).sort).flatten.toFinset = Finset.univ.biUnion S := by
    ext a
    simp [List.mem_flatten, List.mem_ofFn]
  rw [hfs] at this
  exact this

/-! ## 核心の補題 -/

/-- **核心の補題**。`n = m + 2k`、`M = {0, …, m-1}`、`R = {m, …, n-1}`。 -/
theorem core_coeff_ne_zero (m k : ℕ) (hn : n = m + 2 * k)
    (Bp : Finset (Finset (Fin n))) (e : Fin k → Finset (Fin n))
    (he2 : ∀ j, (e j).card = 2) (heR : ∀ j, ∀ i ∈ e j, m ≤ (i : ℕ))
    (hed : ∀ i j, i ≠ j → Disjoint (e i) (e j)) (heB : ∀ j, e j ∉ Bp)
    (heU : Finset.univ.biUnion e = Finset.univ.filter fun i : Fin n => m ≤ (i : ℕ))
    (huniq : ∀ p : Fin k → Finset (Fin n), (∀ j, p j = e j ∨ p j ∈ Bp) →
      (∀ i j, i ≠ j → Disjoint (p i) (p j)) →
      Finset.univ.biUnion p = (Finset.univ.filter fun i : Fin n => m ≤ (i : ℕ)) → p = e)
    (t : Fin m → Grassmann n) (ht0 : ∀ a, coeff ∅ (t a) = 0)
    (ht1 : ∀ a (i : Fin n), coeff {i} (t a) = if (i : ℕ) = a then 1 else 0)
    (u : Fin k → Grassmann n) (hu : ∀ j, u j ∈ Gw (∅ : Finset (Fin n)) 2)
    (hue : ∀ j, coeff (e j) (u j) = 1)
    (hu0 : ∀ j (p : Finset (Fin n)), p.card = 2 → (∀ i ∈ p, m ≤ (i : ℕ)) → p ≠ e j → p ∉ Bp →
      coeff p (u j) = 0) :
    coeff Finset.univ (List.ofFn (Fin.append t u)).prod ≠ 0 := by
  classical
  -- 特別な分割 S*
  let sing : Fin m → Finset (Fin n) := fun a => {⟨a, by omega⟩}
  let Sst : Fin (m + k) → Finset (Fin n) := Fin.append sing e
  rw [coeff_list_prod, Finset.sum_eq_single Sst]
  · -- 主要項
    apply mul_ne_zero
    · rw [Finset.prod_ne_zero_iff]
      intro j _
      refine Fin.addCases (fun a => ?_) (fun j => ?_) j
      · simp only [Sst, Fin.append_left, sing]
        rw [ht1]; simp
      · simp only [Sst, Fin.append_right]
        rw [hue]; exact one_ne_zero
    · have hd : ∀ i j, i ≠ j → Disjoint (Sst i) (Sst j) := by
        intro i j hij
        refine Fin.addCases (fun a => Fin.addCases (fun b => ?_) (fun j' => ?_) j)
          (fun i' => Fin.addCases (fun b => ?_) (fun j' => ?_) j) i hij
        · intro h
          simp only [Sst, Fin.append_left, sing, Finset.disjoint_singleton]
          intro h'; apply h; congr 1; ext; simpa using congrArg Fin.val h'
        · intro _
          simp only [Sst, Fin.append_left, Fin.append_right, sing, Finset.disjoint_singleton_left]
          intro h'; have := heR j' _ h'; simp at this; omega
        · intro _
          simp only [Sst, Fin.append_left, Fin.append_right, sing, Finset.disjoint_singleton_right]
          intro h'; have := heR i' _ h'; simp at this; omega
        · intro h
          simp only [Sst, Fin.append_right]
          exact hed i' j' (fun h' => h (by rw [h']))
      have hU : Finset.univ.biUnion Sst = Finset.univ := by
        ext z
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
        by_cases hz : (z : ℕ) < m
        · refine ⟨Fin.castAdd k ⟨z, hz⟩, ?_⟩
          simp only [Sst, Fin.append_left, sing, Finset.mem_singleton]
        · have : z ∈ Finset.univ.biUnion e := by rw [heU]; simp; omega
          obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.1 this
          exact ⟨Fin.natAdd m j, by simpa [Sst] using hj⟩
      have := coeff_list_B_of_partition hd
      rw [hU] at this
      convert this using 3
  · -- 他の項は 0
    intro S _ hS
    by_contra hne
    obtain ⟨hcoef, hword⟩ := mul_ne_zero_iff.1 hne
    obtain ⟨hdisj, hunion, hcard⟩ := coeff_list_B_ne_zero hword
    rw [Finset.prod_ne_zero_iff] at hcoef
    -- 各 S_j の大きさの下限
    have hlow : ∀ j : Fin (m + k), (if (j : ℕ) < m then 1 else 2) ≤ (S j).card := by
      intro j
      have hc := hcoef j (Finset.mem_univ _)
      refine Fin.addCases (fun a => ?_) (fun j' => ?_) j
      · have hc' := hcoef (Fin.castAdd k a) (Finset.mem_univ _)
        simp only [Fin.append_left] at hc'
        simp only [Fin.coe_castAdd, a.2, if_true]
        rcases Nat.eq_zero_or_pos (S (Fin.castAdd k a)).card with h0 | hpos
        · rw [Finset.card_eq_zero.1 h0, ht0] at hc'; exact absurd rfl hc'
        · exact hpos
      · have hc' := hcoef (Fin.natAdd m j') (Finset.mem_univ _)
        simp only [Fin.append_right] at hc'
        simp only [Fin.coe_natAdd, show ¬ (m + (j' : ℕ) < m) by omega, if_false]
        by_contra hlt
        exact hc' (hu j' _ (by simp [wt]; omega))
    have hsum : ∑ j : Fin (m + k), (S j).card = n := by
      rw [hcard, Finset.card_univ, Fintype.card_fin]
    -- 下限の和は n なので、すべて等号
    have hsumlow : ∑ j : Fin (m + k), (if (j : ℕ) < m then 1 else 2) = n := by
      rw [Fin.sum_univ_add]
      simp only [Fin.coe_castAdd, Fin.is_lt, if_true, Fin.coe_natAdd,
        show ∀ j : Fin k, ¬ (m + (j : ℕ) < m) from fun j => by omega, if_false]
      simp [hn]; ring
    have heq : ∀ j : Fin (m + k), (S j).card = if (j : ℕ) < m then 1 else 2 := by
      intro j
      by_contra hne'
      have hlt : (if (j : ℕ) < m then 1 else 2) < (S j).card := lt_of_le_of_ne (hlow j) (Ne.symm hne')
      have := Finset.sum_lt_sum (fun i _ => hlow i) ⟨j, Finset.mem_univ _, hlt⟩
      omega
    -- t の部分は {a}
    have hsing : ∀ a : Fin m, S (Fin.castAdd k a) = sing a := by
      intro a
      have hc1 : (S (Fin.castAdd k a)).card = 1 := by rw [heq]; simp
      obtain ⟨i, hi⟩ := Finset.card_eq_one.1 hc1
      have hc' := hcoef (Fin.castAdd k a) (Finset.mem_univ _)
      simp only [Fin.append_left, hi, ht1] at hc'
      split_ifs at hc' with hia
      · rw [hi]; simp only [sing]; congr 1; ext; simpa using hia
      · exact absurd rfl hc'
    -- u の部分は R の辺
    have hpR : ∀ j : Fin k, ∀ i ∈ S (Fin.natAdd m j), m ≤ (i : ℕ) := by
      intro j i hi
      by_contra hlt
      push Not at hlt
      have hd := hdisj (Fin.castAdd k ⟨i, hlt⟩) (Fin.natAdd m j) (by
        intro h; have := congrArg Fin.val h; simp at this; omega)
      rw [hsing] at hd
      exact Finset.disjoint_left.1 hd (by simp [sing]) hi
    let p : Fin k → Finset (Fin n) := fun j => S (Fin.natAdd m j)
    have hp : p = e := by
      apply huniq p
      · intro j
        by_cases hpe : p j = e j
        · left; exact hpe
        · right
          by_contra hpB
          have hc' := hcoef (Fin.natAdd m j) (Finset.mem_univ _)
          simp only [Fin.append_right] at hc'
          exact hc' (hu0 j _ (by rw [heq]; simp) (hpR j) hpe hpB)
      · intro i j hij
        exact hdisj _ _ (fun h => hij ((Fin.natAdd_inj m).1 h))
      · ext z
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨j, hj⟩; exact hpR j z hj
        · intro hz
          have : z ∈ Finset.univ.biUnion S := by rw [hunion]; simp
          obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.1 this
          revert hj
          refine Fin.addCases (fun a h => ?_) (fun j h => ⟨j, h⟩) j
          rw [hsing] at h
          simp only [sing, Finset.mem_singleton] at h
          subst h; simp at hz; omega
    apply hS
    funext j
    refine Fin.addCases (fun a => ?_) (fun j => ?_) j
    · rw [hsing]; simp [Sst]
    · simp only [Sst, Fin.append_right]; exact congrFun hp j
  · intro h; exact absurd (Finset.mem_univ _) h

end PositiveCones
