/-
# 双対数 `ℝ[ε]/(ε²)` の ℝ-cone の分類（論文 Theorem 4.4）

Mathlib の `DualNumber ℝ`（記号 `ℝ[ε]`）を使う。元 `x` は `x = a + sε`（`a = fst x`, `s = snd x`）。
ℝ-cone `P` に対し

* `Iset P = {k ∈ ℝ | 1 + kε ∈ P}`（論文の `I`）
* `Sset P = {t ∈ ℝ | tε ∈ P}`（論文の `P₀ = Sset P · ε`）

とおく。

* `dual_forward` : 任意の ℝ-cone について
  1. `P = {0} ∪ {a(1 + kε) | a > 0, k ∈ I} ∪ {tε | t ∈ S}`
  2. `S` は `{0}`, `[0, ∞)`, `(-∞, 0]` のどれか
  3. `I` は `∅, {0}, ℝ, [c,∞), (c,∞), (-∞,-c], (-∞,-c)`（`c ≥ 0`）のどれか
  4. `k ∈ I, t ∈ S ⇒ k + t ∈ I`（論文の条件 `I + ℝ_{≥0} ⊆ I` 等をまとめた形）
* `dual_converse` : 逆に、2〜4 を満たす `(I, S)` からは ℝ-cone が作れ、その `I`, `S` は元のもの。
* `dual_total_iff` : `P` が全順序 (`P ∪ (-P) = ℝ[ε]`) ⟺ `I = ℝ` かつ `S ≠ {0}`
  （つまり全順序は `ε` を正の無限小とするものと負の無限小とするものの 2 つだけ）。
-/
import PositiveCones.Body
import Mathlib.Algebra.DualNumber
import Mathlib.Analysis.Convex.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

namespace PositiveCones

open Set DualNumber TrivSqZeroExt
open scoped Pointwise

/-! ## 実数直線の部分集合の分類 -/

/-- 論文に列挙された `I` の 7 つの形。 -/
def IntervalForm (I : Set ℝ) : Prop :=
  I = ∅ ∨ I = {0} ∨ I = univ ∨
    ∃ c : ℝ, 0 ≤ c ∧ (I = Ici c ∨ I = Ioi c ∨ I = Iic (-c) ∨ I = Iio (-c))

section Line

variable {I : Set ℝ}

theorem succ_mul_mem (hadd : ∀ x ∈ I, ∀ y ∈ I, x + y ∈ I) {x : ℝ} (hx : x ∈ I) (n : ℕ) :
    ((n : ℝ) + 1) * x ∈ I := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have := hadd _ ih _ hx
    convert this using 1; push_cast; ring

theorem exists_succ_mul_gt {x : ℝ} (hx : 0 < x) (z : ℝ) : ∃ n : ℕ, z < ((n : ℝ) + 1) * x := by
  obtain ⟨n, hn⟩ := exists_nat_gt (z / x)
  refine ⟨n, ?_⟩
  rw [div_lt_iff₀ hx] at hn
  nlinarith

theorem exists_succ_mul_lt {y : ℝ} (hy : y < 0) (z : ℝ) : ∃ n : ℕ, ((n : ℝ) + 1) * y < z := by
  obtain ⟨n, hn⟩ := exists_succ_mul_gt (neg_pos.2 hy) (-z)
  exact ⟨n, by nlinarith⟩

/-- 正の元と負の元を両方含むなら全体。 -/
theorem eq_univ_of_pos_neg (hconv : Convex ℝ I) (hadd : ∀ x ∈ I, ∀ y ∈ I, x + y ∈ I)
    {x y : ℝ} (hx : x ∈ I) (hxp : 0 < x) (hy : y ∈ I) (hyn : y < 0) : I = univ := by
  refine eq_univ_of_forall fun z => ?_
  obtain ⟨n, hn⟩ := exists_succ_mul_gt hxp z
  obtain ⟨m, hm⟩ := exists_succ_mul_lt hyn z
  exact (convex_iff_ordConnected.1 hconv).out (succ_mul_mem hadd hy m) (succ_mul_mem hadd hx n)
    ⟨hm.le, hn.le⟩

/-- 非負の元だけからなり、正の元を含むなら `[c,∞)` か `(c,∞)`。 -/
theorem nonneg_form (hconv : Convex ℝ I) (hadd : ∀ x ∈ I, ∀ y ∈ I, x + y ∈ I)
    (hnn : ∀ x ∈ I, 0 ≤ x) {x₀ : ℝ} (hx₀ : x₀ ∈ I) (hx₀p : 0 < x₀) :
    ∃ c : ℝ, 0 ≤ c ∧ (I = Ici c ∨ I = Ioi c) := by
  have hne : I.Nonempty := ⟨x₀, hx₀⟩
  have hbdd : BddBelow I := ⟨0, hnn⟩
  set c := sInf I
  have hc0 : 0 ≤ c := le_csInf hne hnn
  have hge : ∀ z ∈ I, c ≤ z := fun z hz => csInf_le hbdd hz
  have hgt : ∀ z, c < z → z ∈ I := by
    intro z hz
    obtain ⟨w, hw, hwz⟩ := exists_lt_of_csInf_lt hne hz
    obtain ⟨n, hn⟩ := exists_succ_mul_gt hx₀p z
    exact (convex_iff_ordConnected.1 hconv).out hw (succ_mul_mem hadd hx₀ n) ⟨hwz.le, hn.le⟩
  refine ⟨c, hc0, ?_⟩
  by_cases hcI : c ∈ I
  · left; ext z
    exact ⟨hge z, fun hz => (eq_or_lt_of_le hz).elim (fun h => by rw [← h]; exact hcI) (hgt z)⟩
  · right; ext z
    exact ⟨fun hz => lt_of_le_of_ne (hge z hz) (fun h => hcI (h ▸ hz)), hgt z⟩

/-- **1 次元の分類**: 凸で `I + I ⊆ I` を満たす `I ⊆ ℝ` は論文の 7 つの形のどれか。 -/
theorem intervalForm_of_convex_add (hconv : Convex ℝ I)
    (hadd : ∀ x ∈ I, ∀ y ∈ I, x + y ∈ I) : IntervalForm I := by
  by_cases hP : ∃ x ∈ I, 0 < x
  · obtain ⟨x, hx, hxp⟩ := hP
    by_cases hN : ∃ y ∈ I, y < 0
    · obtain ⟨y, hy, hyn⟩ := hN
      exact Or.inr (Or.inr (Or.inl (eq_univ_of_pos_neg hconv hadd hx hxp hy hyn)))
    · push Not at hN
      obtain ⟨c, hc, h⟩ := nonneg_form hconv hadd hN hx hxp
      exact Or.inr (Or.inr (Or.inr ⟨c, hc, h.elim Or.inl (fun h => Or.inr (Or.inl h))⟩))
  · push Not at hP
    by_cases hN : ∃ y ∈ I, y < 0
    · -- -I に帰着
      obtain ⟨y, hy, hyn⟩ := hN
      have hconv' : Convex ℝ (-I) := hconv.neg
      have hadd' : ∀ x ∈ -I, ∀ y ∈ -I, x + y ∈ -I := by
        intro a ha b hb
        simp only [Set.mem_neg, neg_add] at ha hb ⊢
        exact hadd _ ha _ hb
      have hnn' : ∀ x ∈ -I, 0 ≤ x := fun a ha => by
        have := hP _ (Set.mem_neg.1 ha); linarith
      obtain ⟨c, hc, h⟩ := nonneg_form hconv' hadd' hnn' (x₀ := -y)
        (by simpa using hy) (by linarith)
      refine Or.inr (Or.inr (Or.inr ⟨c, hc, Or.inr (Or.inr ?_)⟩))
      rcases h with h | h
      · left; ext z
        have := Set.ext_iff.1 h (-z)
        simp only [Set.mem_neg, neg_neg, Set.mem_Ici, Set.mem_Iic] at this ⊢
        constructor <;> intro hz
        · linarith [this.1 hz]
        · exact this.2 (by linarith)
      · right; ext z
        have := Set.ext_iff.1 h (-z)
        simp only [Set.mem_neg, neg_neg, Set.mem_Ioi, Set.mem_Iio] at this ⊢
        constructor <;> intro hz
        · linarith [this.1 hz]
        · exact this.2 (by linarith)
    · push Not at hN
      have hsub : I ⊆ {0} := fun z hz => le_antisymm (hP z hz) (hN z hz)
      rcases (Set.subset_singleton_iff_eq.1 hsub) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)

/-- 逆に 7 つの形はどれも凸で `I + I ⊆ I`。 -/
theorem convex_add_of_intervalForm (h : IntervalForm I) :
    Convex ℝ I ∧ ∀ x ∈ I, ∀ y ∈ I, x + y ∈ I := by
  rcases h with rfl | rfl | rfl | ⟨c, hc, rfl | rfl | rfl | rfl⟩
  · exact ⟨convex_empty, by simp⟩
  · exact ⟨convex_singleton 0, by simp⟩
  · exact ⟨convex_univ, by simp⟩
  · exact ⟨convex_Ici c, fun x hx y hy => by simp only [mem_Ici] at *; linarith⟩
  · exact ⟨convex_Ioi c, fun x hx y hy => by simp only [mem_Ioi] at *; linarith⟩
  · exact ⟨convex_Iic _, fun x hx y hy => by simp only [mem_Iic] at *; linarith⟩
  · exact ⟨convex_Iio _, fun x hx y hy => by simp only [mem_Iio] at *; linarith⟩

/-- 直線の中の尖った凸錐は `{0}`, `[0,∞)`, `(-∞,0]` のどれか。 -/
theorem cone_line_form {S : Set ℝ} (h0 : (0 : ℝ) ∈ S)
    (hsmul : ∀ c : ℝ, 0 ≤ c → ∀ t ∈ S, c * t ∈ S)
    (hpt : ∀ t, t ∈ S → -t ∈ S → t = 0) : S = {0} ∨ S = Ici 0 ∨ S = Iic 0 := by
  by_cases hP : ∃ t ∈ S, 0 < t
  · obtain ⟨t, ht, htp⟩ := hP
    right; left; ext z
    constructor
    · intro hz
      rw [mem_Ici]; by_contra hneg; push Not at hneg
      have : -t ∈ S := by
        have := hsmul (t / -z) (div_nonneg htp.le (by linarith)) z hz
        have hz0 : z ≠ 0 := hneg.ne
        convert this using 1; field_simp
      exact htp.ne' (hpt t ht this)
    · intro hz
      have := hsmul (z / t) (div_nonneg hz htp.le) t ht
      convert this using 1; rw [div_mul_cancel₀ z htp.ne']
  · push Not at hP
    by_cases hN : ∃ t ∈ S, t < 0
    · obtain ⟨t, ht, htn⟩ := hN
      right; right; ext z
      constructor
      · intro hz; exact hP z hz
      · intro hz
        have := hsmul (z / t) (div_nonneg_of_nonpos hz htn.le) t ht
        convert this using 1; rw [div_mul_cancel₀ z htn.ne]
    · push Not at hN
      left; ext z
      exact ⟨fun hz => le_antisymm (hP z hz) (hN z hz), fun hz => (mem_singleton_iff.1 hz) ▸ h0⟩

end Line

/-! ## 双対数 -/

/-- body（実数部分）。 -/
noncomputable def dualBody : ℝ[ε] →ₐ[ℝ] ℝ := TrivSqZeroExt.fstHom ℝ ℝ ℝ

@[simp] theorem dualBody_apply (x : ℝ[ε]) : dualBody x = x.fst := rfl

theorem dualBody_nil (x : ℝ[ε]) (hx : dualBody x = 0) : IsNilpotent x := by
  refine ⟨2, ?_⟩
  simp only [dualBody_apply] at hx
  ext <;> simp [pow_two, hx]

/-- `I = {k | 1 + kε ∈ P}` -/
def Iset (P : RCone ℝ[ε]) : Set ℝ := {k | 1 + k • ε ∈ P}

/-- `S = {t | tε ∈ P}` -/
def Sset (P : RCone ℝ[ε]) : Set ℝ := {t | t • (ε : ℝ[ε]) ∈ P}

@[simp] theorem fst_one_add_smul_eps (k : ℝ) : (1 + k • ε : ℝ[ε]).fst = 1 := by simp
@[simp] theorem snd_one_add_smul_eps (k : ℝ) : (1 + k • ε : ℝ[ε]).snd = k := by simp

/-- 分類定理の前半（任意の ℝ-cone はこの形）。 -/
theorem dual_forward (P : RCone ℝ[ε]) :
    (∀ x : ℝ[ε], x ∈ P ↔ x = 0 ∨ (∃ a : ℝ, 0 < a ∧ ∃ k ∈ Iset P, x = a • (1 + k • ε)) ∨
        ∃ t ∈ Sset P, x = t • ε) ∧
    (Sset P = {0} ∨ Sset P = Ici 0 ∨ Sset P = Iic 0) ∧
    IntervalForm (Iset P) ∧
    (∀ k ∈ Iset P, ∀ t ∈ Sset P, k + t ∈ Iset P) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      have hb := body_nonneg P dualBody dualBody_nil hx
      simp only [dualBody_apply] at hb
      rcases (eq_or_lt_of_le hb) with h | h
      · refine Or.inr (Or.inr ⟨x.snd, ?_, ?_⟩)
        · have : x.snd • (ε : ℝ[ε]) = x := by ext <;> simp [← h]
          simpa [Sset, this] using hx
        · ext <;> simp [← h]
      · refine Or.inr (Or.inl ⟨x.fst, h, x.snd / x.fst, ?_, ?_⟩)
        · have : (1 + (x.snd / x.fst) • ε : ℝ[ε]) = (x.fst)⁻¹ • x := by
            ext <;> simp <;> field_simp
          show (1 + (x.snd / x.fst) • ε : ℝ[ε]) ∈ P
          rw [this]; exact P.smul_mem (inv_nonneg.2 h.le) hx
        · ext <;> simp <;> field_simp
    · rintro (rfl | ⟨a, ha, k, hk, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact P.toPositiveCone.zero_mem
      · exact P.smul_mem ha.le hk
      · exact ht
  · apply cone_line_form
    · show (0 : ℝ) • (ε : ℝ[ε]) ∈ P; rw [zero_smul]; exact P.toPositiveCone.zero_mem
    · intro c hc t ht
      show (c * t) • (ε : ℝ[ε]) ∈ P
      rw [mul_smul]; exact P.smul_mem hc ht
    · intro t ht hnt
      have h := P.toPositiveCone.pointed (a := t • (ε : ℝ[ε])) ht (by rw [← neg_smul]; exact hnt)
      have := congrArg TrivSqZeroExt.snd h
      simpa using this
  · apply intervalForm_of_convex_add
    · intro x hx y hy a b ha hb hab
      show (1 + (a • x + b • y) • ε : ℝ[ε]) ∈ P
      have : (1 + (a • x + b • y) • ε : ℝ[ε]) = a • (1 + x • ε) + b • (1 + y • ε) := by
        ext <;> simp [smul_eq_mul]; linarith
      rw [this]
      exact P.toPositiveCone.add_mem (P.smul_mem ha hx) (P.smul_mem hb hy)
    · intro x hx y hy
      show (1 + (x + y) • ε : ℝ[ε]) ∈ P
      have : (1 + (x + y) • ε : ℝ[ε]) = (1 + x • ε) * (1 + y • ε) := by
        ext <;> simp [DualNumber.snd_mul]; ring
      rw [this]; exact P.toPositiveCone.mul_mem hx hy
  · intro k hk t ht
    show (1 + (k + t) • ε : ℝ[ε]) ∈ P
    rw [add_smul, ← add_assoc]
    exact P.toPositiveCone.add_mem hk ht

/-- 分類定理の後半: 条件を満たす `(I, S)` から ℝ-cone が作れる。 -/
theorem dual_converse (I S : Set ℝ) (hI : IntervalForm I)
    (hS : S = {0} ∨ S = Ici 0 ∨ S = Iic 0) (hc : ∀ k ∈ I, ∀ t ∈ S, k + t ∈ I) :
    ∃ P : RCone ℝ[ε], Iset P = I ∧ Sset P = S := by
  obtain ⟨hconv, hadd⟩ := convex_add_of_intervalForm hI
  -- S の性質
  have hS0 : (0 : ℝ) ∈ S := by rcases hS with rfl | rfl | rfl <;> simp
  have hSadd : ∀ s ∈ S, ∀ t ∈ S, s + t ∈ S := by
    rcases hS with rfl | rfl | rfl <;> intro s hs t ht <;> simp_all <;> linarith
  have hSsmul : ∀ c : ℝ, 0 ≤ c → ∀ t ∈ S, c * t ∈ S := by
    rcases hS with rfl | rfl | rfl <;> intro c hc t ht <;> simp_all
    · exact mul_nonneg hc ht
    · exact mul_nonpos_of_nonneg_of_nonpos hc ht
  have hSpt : ∀ t, t ∈ S → -t ∈ S → t = 0 := by
    rcases hS with rfl | rfl | rfl <;> intro t h1 h2 <;> simp_all <;> linarith
  -- 座標で定義した集合
  let C : Set ℝ[ε] := {x | x = 0 ∨ (0 < x.fst ∧ x.snd / x.fst ∈ I) ∨ (x.fst = 0 ∧ x.snd ∈ S)}
  have fst_nonneg : ∀ x ∈ C, 0 ≤ x.fst := by
    rintro x (rfl | ⟨h, _⟩ | ⟨h, _⟩)
    · simp
    · exact h.le
    · exact h.ge
  let P : RCone ℝ[ε] :=
    { carrier := C
      zero_mem' := Or.inl rfl
      add_mem' := by
        rintro x y (rfl | ⟨hx, hxI⟩ | ⟨hx, hxS⟩) (rfl | ⟨hy, hyI⟩ | ⟨hy, hyS⟩)
        · left; simp
        · rw [zero_add]; exact Or.inr (Or.inl ⟨hy, hyI⟩)
        · rw [zero_add]; exact Or.inr (Or.inr ⟨hy, hyS⟩)
        · rw [add_zero]; exact Or.inr (Or.inl ⟨hx, hxI⟩)
        · -- 両方 fst > 0: 凸結合
          refine Or.inr (Or.inl ⟨by simp; linarith, ?_⟩)
          have := hconv hxI hyI (a := x.fst / (x.fst + y.fst)) (b := y.fst / (x.fst + y.fst))
            (by positivity) (by positivity) (by field_simp)
          convert this using 1
          simp only [fst_add, snd_add, smul_eq_mul]
          field_simp
        · -- fst x > 0, y ∈ Sε
          refine Or.inr (Or.inl ⟨by simp [hy]; exact hx, ?_⟩)
          have := hc _ hxI _ (hSsmul (x.fst)⁻¹ (inv_nonneg.2 hx.le) _ hyS)
          convert this using 1
          simp only [fst_add, snd_add, hy, add_zero]
          field_simp
        · rw [add_zero]; exact Or.inr (Or.inr ⟨hx, hxS⟩)
        · refine Or.inr (Or.inl ⟨by simp [hx]; exact hy, ?_⟩)
          have := hc _ hyI _ (hSsmul (y.fst)⁻¹ (inv_nonneg.2 hy.le) _ hxS)
          convert this using 1
          simp only [fst_add, snd_add, hx, zero_add]
          field_simp; ring
        · exact Or.inr (Or.inr ⟨by simp [hx, hy], by simpa using hSadd _ hxS _ hyS⟩)
      mul_mem' := by
        rintro x y (rfl | ⟨hx, hxI⟩ | ⟨hx, hxS⟩) (rfl | ⟨hy, hyI⟩ | ⟨hy, hyS⟩)
        all_goals try (simp only [zero_mul, mul_zero]; exact Or.inl rfl)
        · refine Or.inr (Or.inl ⟨by simp; positivity, ?_⟩)
          have := hadd _ hxI _ hyI
          convert this using 1
          simp only [fst_mul, DualNumber.snd_mul, smul_eq_mul]
          field_simp; ring
        · refine Or.inr (Or.inr ⟨by simp [hy], ?_⟩)
          simpa [DualNumber.snd_mul, hy] using hSsmul _ hx.le _ hyS
        · refine Or.inr (Or.inr ⟨by simp [hx], ?_⟩)
          have := hSsmul _ hy.le _ hxS
          simpa [DualNumber.snd_mul, hx, mul_comm] using this
        · refine Or.inr (Or.inr ⟨by simp [hx], ?_⟩)
          simpa [DualNumber.snd_mul, hx, hy] using hS0
      pointed' := by
        intro x hx hnx
        have h1 := fst_nonneg x hx
        have h2 := fst_nonneg _ hnx
        simp only [fst_neg] at h2
        have hf : x.fst = 0 := by linarith
        have hxS : x.snd ∈ S := by
          rcases hx with rfl | ⟨h, _⟩ | ⟨_, h⟩
          · simpa using hS0
          · linarith
          · exact h
        have hnxS : -x.snd ∈ S := by
          rcases hnx with h | ⟨h, _⟩ | ⟨_, h⟩
          · have := congrArg TrivSqZeroExt.snd h; simp at this; simpa [this] using hS0
          · simp at h; linarith
          · simpa using h
        have hs := hSpt _ hxS hnxS
        ext <;> simp [hf, hs]
      smul_mem' := by
        rintro c hc x (rfl | ⟨hx, hxI⟩ | ⟨hx, hxS⟩)
        · left; simp
        · rcases (eq_or_lt_of_le hc) with rfl | hc'
          · left; simp
          · refine Or.inr (Or.inl ⟨by simp; positivity, ?_⟩)
            convert hxI using 1
            simp only [fst_smul, snd_smul, smul_eq_mul]
            field_simp
        · refine Or.inr (Or.inr ⟨by simp [hx], ?_⟩)
          simpa using hSsmul c hc _ hxS }
  refine ⟨P, ?_, ?_⟩
  · ext k
    show (1 + k • ε : ℝ[ε]) ∈ C ↔ k ∈ I
    constructor
    · rintro (h | ⟨_, h⟩ | ⟨h, _⟩)
      · have := congrArg TrivSqZeroExt.fst h; simp at this
      · simpa using h
      · simp at h
    · intro hk; exact Or.inr (Or.inl ⟨by simp, by simpa using hk⟩)
  · ext t
    show t • (ε : ℝ[ε]) ∈ C ↔ t ∈ S
    constructor
    · rintro (h | ⟨h, _⟩ | ⟨_, h⟩)
      · have := congrArg TrivSqZeroExt.snd h; simp at this; simpa [this] using hS0
      · simp at h
      · simpa using h
    · intro ht; exact Or.inr (Or.inr ⟨by simp, by simpa using ht⟩)

/-- 全順序の特徴づけ: `P ∪ (-P) = ℝ[ε]` ⟺ `I = ℝ` かつ `S ≠ {0}`。 -/
theorem dual_total_iff (P : RCone ℝ[ε]) :
    (∀ x : ℝ[ε], x ∈ P ∨ -x ∈ P) ↔ Iset P = univ ∧ Sset P ≠ {0} := by
  obtain ⟨hmem, hS, -, -⟩ := dual_forward P
  have hbody : ∀ x ∈ P, 0 ≤ x.fst := fun x hx => body_nonneg P dualBody dualBody_nil hx
  constructor
  · intro htot
    refine ⟨eq_univ_of_forall fun k => ?_, fun h => ?_⟩
    · rcases htot (1 + k • ε) with h | h
      · exact h
      · have := hbody _ h; simp at this; linarith
    · have hε : (1 : ℝ) ∈ Sset P ∨ (-1 : ℝ) ∈ Sset P := by
        rcases htot ε with h' | h'
        · left; simpa [Sset] using h'
        · right; simpa [Sset, neg_smul] using h'
      rw [h] at hε; simp at hε
  · rintro ⟨hI, hS0⟩ x
    rcases lt_trichotomy x.fst 0 with h | h | h
    · right
      rw [hmem]
      refine Or.inr (Or.inl ⟨-x.fst, by linarith, -x.snd / -x.fst, by simp [hI], ?_⟩)
      have h0 : x.fst ≠ 0 := h.ne
      ext <;> simp <;> field_simp
    · rcases hS with h' | h' | h'
      · exact absurd h' hS0
      · rcases le_total 0 x.snd with hs | hs
        · left; rw [hmem]
          refine Or.inr (Or.inr ⟨x.snd, by rw [h']; exact hs, ?_⟩)
          ext <;> simp [h]
        · right; rw [hmem]
          refine Or.inr (Or.inr ⟨-x.snd, by rw [h']; simp; exact hs, ?_⟩)
          ext <;> simp [h]
      · rcases le_total x.snd 0 with hs | hs
        · left; rw [hmem]
          refine Or.inr (Or.inr ⟨x.snd, by rw [h']; exact hs, ?_⟩)
          ext <;> simp [h]
        · right; rw [hmem]
          refine Or.inr (Or.inr ⟨-x.snd, by rw [h']; simp; exact hs, ?_⟩)
          ext <;> simp [h]
    · left
      rw [hmem]
      refine Or.inr (Or.inl ⟨x.fst, h, x.snd / x.fst, by simp [hI], ?_⟩)
      have h0 : x.fst ≠ 0 := h.ne'
      ext <;> simp <;> field_simp

end PositiveCones
