/-
# 「階層的な汎関数」による ℝ-cone の構成（Problem 2 = `δ(n)` の下界の抽象部分）

`δ(n)` の下界の証明は次の二段階からなる。

1. 抽象的な議論（このファイル）: 集合 `B` と線形汎関数の列 `g_1, g_2, …` があって
   * 長さ `N` 以上の `B` の語（積）はすべて `0`、
   * 長さ `k`（`1 ≤ k < N`）の語 `w` では `g_k(w) > 0`、
   * 長さ `k` より長い語 `w` では `g_k(w) = 0`
   ならば、`B` の語が生成する凸錐は ℝ-cone になる（`hierCone`）。
   `Construction.lean` の `coneOf`（汎関数 1 本の場合）の一般化である。
2. 具体的な部分（論文ノート参照、未形式化）: `Λ_n` の部分空間 `S`（`n` 偶数なら `ℝθ_1 ⊕ 𝔪²`,
   奇数なら `span(θ_1, θ_2) ⊕ 𝔪²`）の中の、ある元 `x_0` の小さな近傍を `B` に取ると
   上の仮定が満たされる（連続性による）。
-/
import PositiveCones.Construction

namespace PositiveCones

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- 長さ `k` 以上の `B` の語全体（`k ≥ 1` で使う）。 -/
def wordsGe (B : Set A) (k : ℕ) : Set A :=
  {x | ∃ l : List A, k ≤ l.length ∧ (∀ a ∈ l, a ∈ B) ∧ x = l.prod}

/-- 長さちょうど `k` の `B` の語全体。 -/
def wordsEq (B : Set A) (k : ℕ) : Set A :=
  {x | ∃ l : List A, l.length = k ∧ (∀ a ∈ l, a ∈ B) ∧ x = l.prod}

variable {B : Set A}

omit [Algebra ℝ A] in
theorem wordsGe_mul {k : ℕ} (_hk : 1 ≤ k) :
    ∀ g ∈ wordsGe B k, ∀ h ∈ wordsGe B k, g * h ∈ wordsGe B k ∨ g * h = 0 := by
  rintro _ ⟨l, hl, hlB, rfl⟩ _ ⟨m, hm, hmB, rfl⟩
  left
  refine ⟨l ++ m, ?_, ?_, List.prod_append.symm⟩
  · rw [List.length_append]; omega
  · intro a ha
    rcases List.mem_append.1 ha with h | h
    · exact hlB a h
    · exact hmB a h

/-- `wordsGe B k` の錐の元は、長さちょうど `k` の部分と長さ `k+1` 以上の部分に分かれる。 -/
theorem InCone.split {k : ℕ} {x : A} (hx : InCone (wordsGe B k) x) :
    ∃ y z, InCone (wordsEq B k) y ∧ InCone (wordsGe B (k + 1)) z ∧ x = y + z := by
  induction hx with
  | zero => exact ⟨0, 0, InCone.zero, InCone.zero, by simp⟩
  | @gen g hg =>
    obtain ⟨l, hl, hlB, rfl⟩ := hg
    rcases Nat.eq_or_lt_of_le hl with h | h
    · exact ⟨l.prod, 0, InCone.gen ⟨l, h.symm, hlB, rfl⟩, InCone.zero, by simp⟩
    · exact ⟨0, l.prod, InCone.zero, InCone.gen ⟨l, h, hlB, rfl⟩, by simp⟩
  | add _ _ iha ihb =>
    obtain ⟨y1, z1, hy1, hz1, rfl⟩ := iha
    obtain ⟨y2, z2, hy2, hz2, rfl⟩ := ihb
    exact ⟨y1 + y2, z1 + z2, InCone.add hy1 hy2, InCone.add hz1 hz2, by abel⟩
  | smul hc _ ih =>
    obtain ⟨y, z, hy, hz, rfl⟩ := ih
    exact ⟨_, _, InCone.smul hc hy, InCone.smul hc hz, smul_add _ _ _⟩

/-- 汎関数 `g` が長さ `k` より長い語で `0` なら、`wordsGe B (k+1)` の錐全体で `0`。 -/
theorem InCone.vanish (g : A →ₗ[ℝ] ℝ) {k : ℕ}
    (hg : ∀ w ∈ wordsGe B (k + 1), g w = 0) {x : A} (hx : InCone (wordsGe B (k + 1)) x) :
    g x = 0 := by
  induction hx with
  | zero => simp
  | gen h => exact hg _ h
  | add _ _ iha ihb => rw [map_add, iha, ihb, add_zero]
  | smul _ _ ih => rw [map_smul, ih, smul_zero]

/-- 長さ `N` 以上の語がすべて `0` なら、`wordsGe B N` の錐は `{0}`。 -/
theorem InCone.eq_zero_of_long {N : ℕ} (hN : ∀ w ∈ wordsGe B N, w = 0) {x : A}
    (hx : InCone (wordsGe B N) x) : x = 0 := by
  induction hx with
  | zero => rfl
  | gen h => exact hN _ h
  | add _ _ iha ihb => rw [iha, ihb, add_zero]
  | smul _ _ ih => rw [ih, smul_zero]

/-- **階層的な sum-zero**: 仮定のもとで、`wordsGe B k` の錐の 2 元の和が `0` なら両方 `0`。 -/
theorem hier_sum_zero (N : ℕ) (g : ℕ → A →ₗ[ℝ] ℝ)
    (hlong : ∀ w ∈ wordsGe B N, w = 0)
    (hpos : ∀ k, 1 ≤ k → k < N → ∀ w ∈ wordsEq B k, w ≠ 0 → 0 < g k w)
    (hvan : ∀ k, ∀ w ∈ wordsGe B (k + 1), g k w = 0) :
    ∀ m k, N = k + m → 1 ≤ k → ∀ a b, InCone (wordsGe B k) a → InCone (wordsGe B k) b →
      a + b = 0 → a = 0 ∧ b = 0 := by
  intro m
  induction m with
  | zero =>
    intro k hk _ a b ha hb _
    subst hk
    exact ⟨InCone.eq_zero_of_long hlong ha, InCone.eq_zero_of_long hlong hb⟩
  | succ m ih =>
    intro k hk hk1 a b ha hb hab
    obtain ⟨ya, za, hya, hza, rfl⟩ := InCone.split ha
    obtain ⟨yb, zb, hyb, hzb, rfl⟩ := InCone.split hb
    -- `g_k` は長さ `k` の語で正（`0` の語は除く）
    have hposk : ∀ w ∈ (wordsEq B k \ {0}), 0 < g k w := fun w hw =>
      hpos k hk1 (by omega) w hw.1 hw.2
    -- `0` の語を取り除いても錐は変わらない
    have hrm : ∀ {x}, InCone (wordsEq B k) x → InCone (wordsEq B k \ {0}) x := by
      intro x hx
      induction hx with
      | zero => exact InCone.zero
      | @gen w hw =>
        by_cases h0 : w = 0
        · rw [h0]; exact InCone.zero
        · exact InCone.gen ⟨hw, h0⟩
      | add _ _ iha ihb => exact InCone.add iha ihb
      | smul hc _ ih => exact InCone.smul hc ih
    have pa := InCone.pos (g k) hposk (hrm hya)
    have pb := InCone.pos (g k) hposk (hrm hyb)
    have hza0 := InCone.vanish (g k) (hvan k) hza
    have hzb0 := InCone.vanish (g k) (hvan k) hzb
    have hsum : g k (ya + za + (yb + zb)) = 0 := by rw [hab, map_zero]
    rw [map_add, map_add, map_add, hza0, hzb0] at hsum
    have h1 : g k ya = 0 := by linarith [pa.1, pb.1]
    have h2 : g k yb = 0 := by linarith [pa.1, pb.1]
    have hya0 := pa.2 h1
    have hyb0 := pb.2 h2
    subst hya0; subst hyb0
    simp only [zero_add] at hab ⊢
    exact ih (k + 1) (by omega) (by omega) za zb hza hzb hab

/-- **抽象的な構成定理（階層版）**: 上の仮定のもとで、`B` の語が生成する凸錐は ℝ-cone。 -/
def hierCone (B : Set A) (N : ℕ) (hN : 1 ≤ N) (g : ℕ → A →ₗ[ℝ] ℝ)
    (hlong : ∀ w ∈ wordsGe B N, w = 0)
    (hpos : ∀ k, 1 ≤ k → k < N → ∀ w ∈ wordsEq B k, w ≠ 0 → 0 < g k w)
    (hvan : ∀ k, ∀ w ∈ wordsGe B (k + 1), g k w = 0) : RCone A where
  carrier := {x | InCone (wordsGe B 1) x}
  zero_mem' := InCone.zero
  add_mem' ha hb := InCone.add ha hb
  mul_mem' ha hb := InCone.mul (wordsGe_mul le_rfl) ha hb
  pointed' {a} ha hna :=
    (hier_sum_zero N g hlong hpos hvan (N - 1) 1 (by omega) le_rfl a (-a) ha hna
      (add_neg_cancel a)).1
  smul_mem' hc _ ha := InCone.smul hc ha

theorem subset_hierCone (B : Set A) (N : ℕ) (hN : 1 ≤ N) (g : ℕ → A →ₗ[ℝ] ℝ)
    (hlong : ∀ w ∈ wordsGe B N, w = 0)
    (hpos : ∀ k, 1 ≤ k → k < N → ∀ w ∈ wordsEq B k, w ≠ 0 → 0 < g k w)
    (hvan : ∀ k, ∀ w ∈ wordsGe B (k + 1), g k w = 0) {b : A} (hb : b ∈ B) :
    b ∈ hierCone B N hN g hlong hpos hvan :=
  InCone.gen ⟨[b], by simp, by simpa using hb, by simp⟩

end PositiveCones
