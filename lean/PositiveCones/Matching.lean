/-
# 貪欲法によるマッチング（`open_problems/solutions.md` 補題 1.2 の組合せ論的な部分）

頂点集合 `R`（`|R| = 2k`）と、`R` の中の「禁止辺」の集合 `Bp`（`k - 1` 本以下）について、
`R` の完全マッチング `e_0, …, e_{k-1}`（禁止辺を使わない）で、次の一意性 (★) をもつものがある:

> 各 `p_j` が `e_j` か禁止辺で、`p_0, …, p_{k-1}` が `R` を分割するなら、`p = e`。

証明は貪欲法: 禁止辺に触れない頂点 `x` を、禁止辺に触れる頂点 `y`（なければ任意）と組にする。
-/
import PositiveCones.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace PositiveCones

variable {α : Type*} [DecidableEq α]

theorem biUnion_cons {k : ℕ} (a : Finset α) (f : Fin k → Finset α) :
    Finset.univ.biUnion (Fin.cons a f : Fin (k + 1) → Finset α) = a ∪ Finset.univ.biUnion f := by
  ext z
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, Fin.exists_fin_succ,
    Fin.cons_zero, Fin.cons_succ]

/-- **貪欲法による一意なマッチング**。 -/
theorem greedy_matching (Bp : Finset (Finset α)) (hBp : ∀ b ∈ Bp, b.card = 2) :
    ∀ (k : ℕ) (R : Finset α), R.card = 2 * k → (k = 0 ∨ (Bp.filter (· ⊆ R)).card < k) →
      ∃ e : Fin k → Finset α, (∀ j, (e j).card = 2) ∧ (∀ j, e j ⊆ R) ∧
        (∀ i j, i ≠ j → Disjoint (e i) (e j)) ∧ (∀ j, e j ∉ Bp) ∧
        Finset.univ.biUnion e = R ∧
        (∀ p : Fin k → Finset α, (∀ j, p j = e j ∨ p j ∈ Bp) →
          (∀ i j, i ≠ j → Disjoint (p i) (p j)) → Finset.univ.biUnion p = R → p = e) := by
  intro k
  induction k with
  | zero =>
    intro R hR _
    have hR0 : R = ∅ := Finset.card_eq_zero.1 (by omega)
    subst hR0
    refine ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun i => i.elim0, fun j => j.elim0,
      by ext z; simp, fun p _ _ _ => funext fun j => j.elim0⟩
  | succ k ih =>
    intro R hR hB
    have hB' : (Bp.filter (· ⊆ R)).card ≤ k := by omega
    set BR := Bp.filter (· ⊆ R) with hBR
    -- 禁止辺に触れない頂点 x
    have hcov : (BR.biUnion id).card < R.card := by
      calc (BR.biUnion id).card ≤ ∑ b ∈ BR, (id b).card := Finset.card_biUnion_le
        _ = ∑ b ∈ BR, 2 := Finset.sum_congr rfl fun b hb => hBp b (Finset.mem_filter.1 hb).1
        _ = 2 * BR.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ < R.card := by omega
    obtain ⟨x, hxR, hxc⟩ : ∃ x ∈ R, x ∉ BR.biUnion id := by
      by_contra h
      push Not at h
      exact absurd (Finset.card_le_card h) (by omega)
    have hxb : ∀ b ∈ Bp, b ⊆ R → x ∉ b := fun b hb hbR hxb =>
      hxc (Finset.mem_biUnion.2 ⟨b, Finset.mem_filter.2 ⟨hb, hbR⟩, hxb⟩)
    -- 相手 y
    obtain ⟨y, hyR, hyx, hyB⟩ : ∃ y ∈ R, y ≠ x ∧
        (BR.Nonempty → ∃ b ∈ BR, y ∈ b) := by
      by_cases hne : BR.Nonempty
      · obtain ⟨b, hb⟩ := hne
        obtain ⟨hbB, hbR⟩ := Finset.mem_filter.1 hb
        obtain ⟨y, hy⟩ : b.Nonempty := Finset.card_pos.1 (by rw [hBp b hbB]; norm_num)
        exact ⟨y, hbR hy, fun h => hxb b hbB hbR (h ▸ hy), fun _ => ⟨b, hb, hy⟩⟩
      · obtain ⟨y, hyR, hyx⟩ : ∃ y ∈ R, y ≠ x := by
          by_contra h
          push Not at h
          have : R ⊆ {x} := fun z hz => Finset.mem_singleton.2 (h z hz)
          have := Finset.card_le_card this
          simp at this; omega
        exact ⟨y, hyR, hyx, fun h => absurd h hne⟩
    set R' := R \ {x, y} with hR'
    have hxy : ({x, y} : Finset α) ⊆ R := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hcardxy : ({x, y} : Finset α).card = 2 := Finset.card_pair hyx.symm
    have hR'card : R'.card = 2 * k := by
      rw [hR', Finset.card_sdiff_of_subset hxy, hcardxy]; omega
    have hR'sub : R' ⊆ R := Finset.sdiff_subset
    have hhyp : k = 0 ∨ (Bp.filter (· ⊆ R')).card < k := by
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · left; exact h0
      · right
        by_cases hne : BR.Nonempty
        · obtain ⟨b, hb, hyb⟩ := hyB hne
          have hsub : Bp.filter (· ⊆ R') ⊆ BR.erase b := by
            intro c hc
            obtain ⟨hcB, hcR'⟩ := Finset.mem_filter.1 hc
            refine Finset.mem_erase.2 ⟨?_, Finset.mem_filter.2 ⟨hcB, hcR'.trans hR'sub⟩⟩
            rintro rfl
            have := hcR' hyb
            simp [hR'] at this
          have := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hb] at this
          omega
        · have hsub : Bp.filter (· ⊆ R') ⊆ BR := fun c hc =>
            Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hc).1, (Finset.mem_filter.1 hc).2.trans hR'sub⟩
          rw [Finset.not_nonempty_iff_eq_empty] at hne
          rw [hne, Finset.subset_empty] at hsub
          rw [hsub, Finset.card_empty]; exact hpos
    obtain ⟨e', he'2, he'R, he'd, he'B, he'U, he'uniq⟩ := ih R' hR'card hhyp
    have hdisj_xy : ∀ j, Disjoint ({x, y} : Finset α) (e' j) := by
      intro j
      rw [Finset.disjoint_left]
      intro z hz hze
      have := he'R j hze
      simp only [hR', Finset.mem_sdiff] at this
      exact this.2 hz
    have hxe' : ∀ j, x ∉ e' j := fun j hx =>
      Finset.disjoint_left.1 (hdisj_xy j) (by simp) hx
    refine ⟨Fin.cons {x, y} e', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j; refine Fin.cases ?_ (fun j => ?_) j
      · simpa using hcardxy
      · simpa using he'2 j
    · intro j; refine Fin.cases ?_ (fun j => ?_) j
      · simpa using hxy
      · simpa using (he'R j).trans hR'sub
    · intro i j hij
      refine Fin.cases (Fin.cases (fun h => absurd rfl h) (fun j _ => ?_) j)
        (fun i => Fin.cases (fun _ => ?_) (fun j h => ?_) j) i hij
      · simpa using hdisj_xy j
      · simpa using (hdisj_xy i).symm
      · simpa using he'd i j (fun h' => h (by rw [h']))
    · intro j; refine Fin.cases ?_ (fun j => ?_) j
      · simp only [Fin.cons_zero]
        intro hmem
        exact hxb _ hmem hxy (by simp)
      · simpa using he'B j
    · rw [biUnion_cons, he'U, hR', Finset.union_sdiff_of_subset hxy]
    · intro p hp hpd hpU
      -- x を含む p_j は p_0 = {x, y}
      have hx' : x ∈ Finset.univ.biUnion p := hpU ▸ hxR
      obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.1 hx'
      have hpjR : p j ⊆ R := fun z hz => hpU ▸ Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hz⟩
      have hp0 : p 0 = {x, y} := by
        rcases hp j with h | h
        · revert h hxj
          refine Fin.cases (fun _ h => by simpa using h) (fun j' hxj h => ?_) j
          rw [h, Fin.cons_succ] at hxj
          exact absurd hxj (hxe' j')
        · exact absurd hxj (hxb _ h hpjR)
      -- 残りは R' の分割
      set p' : Fin k → Finset α := fun j => p j.succ
      have hp'U : Finset.univ.biUnion p' = R' := by
        ext z
        constructor
        · intro hz
          obtain ⟨j, _, hzj⟩ := Finset.mem_biUnion.1 hz
          have hzR : z ∈ R := hpU ▸ Finset.mem_biUnion.2 ⟨j.succ, Finset.mem_univ _, hzj⟩
          have hz0 : z ∉ p 0 := fun h0 =>
            Finset.disjoint_left.1 (hpd 0 j.succ (Fin.succ_ne_zero j).symm) h0 hzj
          rw [hp0] at hz0
          exact Finset.mem_sdiff.2 ⟨hzR, hz0⟩
        · intro hz
          obtain ⟨hzR, hz0⟩ := Finset.mem_sdiff.1 hz
          obtain ⟨j, _, hzj⟩ := Finset.mem_biUnion.1 (hpU ▸ hzR : z ∈ Finset.univ.biUnion p)
          revert hzj
          refine Fin.cases (fun h => ?_) (fun j h => ?_) j
          · rw [hp0] at h; exact absurd h hz0
          · exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, h⟩
      have hp'e : p' = e' := by
        apply he'uniq p'
        · intro j; simpa using hp j.succ
        · intro i j hij; exact hpd i.succ j.succ (fun h => hij (Fin.succ_injective _ h))
        · exact hp'U
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · rw [hp0, Fin.cons_zero]
      · rw [Fin.cons_succ]; exact congrFun hp'e j

end PositiveCones
