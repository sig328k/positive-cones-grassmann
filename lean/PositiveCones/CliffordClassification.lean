/-
# 実 Clifford 代数 `Cl_{p,q}` の非自明な ℝ-cone（論文 Theorem 6.2 の前半 = 定理 D）

**定理**: `p + q ≥ 1` のとき、`Cl_{p,q}` が `ℝ≥0·1` に含まれない ℝ-cone をもつ
⟺ `(p,q) ∉ {(0,1),(0,2)}`。

論文の証明は実 Clifford 代数の行列環への分類定理を使うが、それは Mathlib にない。
ここでは分類定理を使わない別証明をする。

* 存在: `u² = 1` で `u` がスカラーでなければ、`e = (1+u)/2` は `0, 1` 以外の冪等元で、
  `ℝ≥0·e` が非自明な ℝ-cone になる（`cone_of_involutive`）。
  - `p ≥ 1` なら `u = e₁`（`e₁² = 1`）。
  - `p = 0, q ≥ 3` なら `u = e₁e₂e₃`（反可換性から `u² = 1`）。
  どちらの `u` も奇数次なので、偶数次であるスカラーとは異なる。
* 非存在: Mathlib にある同型 `Cl_{0,1} ≅ ℂ`, `Cl_{0,2} ≅ ℍ` で `DivisionAlgebras.lean` の結果を移す。
-/
import PositiveCones.DivisionAlgebras
import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs
import Mathlib.LinearAlgebra.CliffordAlgebra.Grading
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

namespace PositiveCones

open CliffordAlgebra

/-- 「`ℝ≥0·1` に含まれない元をもつ」= 非自明な ℝ-cone。 -/
def _root_.RCone.IsNontrivial {A : Type*} [Ring A] [Algebra ℝ A] (P : RCone A) : Prop :=
  ∃ x ∈ P, ∀ r : ℝ, 0 ≤ r → x ≠ algebraMap ℝ A r

section General

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- `u² = 1` でスカラーでない `u` があれば、非自明な ℝ-cone `ℝ≥0·(1+u)/2` がある。 -/
theorem cone_of_involutive {u : A} (hu : u * u = 1) (hns : ∀ r : ℝ, u ≠ algebraMap ℝ A r) :
    ∃ P : RCone A, P.IsNontrivial := by
  set e : A := (1 / 2 : ℝ) • (1 + u) with he
  have hee : e * e = e := by
    rw [he, smul_mul_smul_comm, add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, hu]
    have : (1 : A) + u + (u + 1) = (2 : ℝ) • (1 + u) := by rw [two_smul]; abel
    rw [this, smul_smul]; norm_num
  have he0 : e ≠ 0 := by
    intro h
    rw [he, smul_eq_zero] at h
    rcases h with h | h
    · norm_num at h
    · exact hns (-1) (by rw [map_neg, map_one]; exact eq_neg_of_add_eq_zero_right h)
  refine ⟨{ carrier := {x | ∃ c : ℝ, 0 ≤ c ∧ x = c • e}
            zero_mem' := ⟨0, le_rfl, by simp⟩
            add_mem' := by
              rintro _ _ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
              exact ⟨c + d, by positivity, by rw [add_smul]⟩
            mul_mem' := by
              rintro _ _ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
              exact ⟨c * d, by positivity, by rw [smul_mul_smul_comm, hee]⟩
            pointed' := by
              rintro _ ⟨c, hc, rfl⟩ ⟨d, hd, hcd⟩
              have : (c + d) • e = 0 := by rw [add_smul, ← hcd, add_neg_cancel]
              rcases smul_eq_zero.1 this with h | h
              · have : c = 0 := by linarith
                rw [this, zero_smul]
              · exact absurd h he0
            smul_mem' := by
              rintro c hc _ ⟨d, hd, rfl⟩
              exact ⟨c * d, by positivity, by rw [smul_smul]⟩ }, e, ⟨1, zero_le_one, by simp⟩, ?_⟩
  intro r _ hr
  apply hns (2 * r - 1)
  have : u = (2 : ℝ) • e - 1 := by
    rw [he, smul_smul]; norm_num
  rw [this, hr, map_sub, map_mul, map_one, Algebra.smul_def, map_ofNat]

/-- 同型で移すと、すべての ℝ-cone が自明という性質は保たれる。 -/
theorem trivial_of_algEquiv {B : Type*} [Ring B] [Algebra ℝ B] (f : A ≃ₐ[ℝ] B)
    (hB : ∀ P : RCone B, ∀ y ∈ P, ∃ r : ℝ, 0 ≤ r ∧ y = algebraMap ℝ B r)
    (P : RCone A) : ¬ P.IsNontrivial := by
  let P' : RCone B :=
    { carrier := {y | f.symm y ∈ P}
      zero_mem' := by
        show f.symm 0 ∈ P; rw [map_zero]; exact P.toPositiveCone.zero_mem
      add_mem' := fun {a b} ha hb => by
        show f.symm (a + b) ∈ P; rw [map_add]; exact P.toPositiveCone.add_mem ha hb
      mul_mem' := fun {a b} ha hb => by
        show f.symm (a * b) ∈ P; rw [map_mul]; exact P.toPositiveCone.mul_mem ha hb
      pointed' := fun {a} ha hna => by
        have hna' : -f.symm a ∈ P := by
          have : f.symm (-a) ∈ P := hna
          rwa [map_neg] at this
        have : f.symm a = 0 := P.toPositiveCone.pointed ha hna'
        simpa using congrArg f this
      smul_mem' := fun {c} hc {a} ha => by
        show f.symm (c • a) ∈ P; rw [map_smul]; exact P.smul_mem hc ha }
  rintro ⟨x, hx, hnt⟩
  obtain ⟨r, hr, hfx⟩ := hB P' (f x) (show f.symm (f x) ∈ P by simpa using hx)
  apply hnt r hr
  have := congrArg f.symm hfx
  simpa using this

end General

/-! ## `Cl_{p,q}` -/

/-- `Cl_{p,q}` の二次形式 `x₁² + ⋯ + x_p² - x_{p+1}² - ⋯ - x_{p+q}²`。 -/
noncomputable def Qpq (p q : ℕ) : QuadraticForm ℝ (Fin (p + q) → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ (fun i : Fin (p + q) => if (i : ℕ) < p then (1 : ℝ) else -1)

/-- 実 Clifford 代数 `Cl_{p,q}`。 -/
abbrev Cl (p q : ℕ) := CliffordAlgebra (Qpq p q)

theorem Qpq_single (p q : ℕ) (i : Fin (p + q)) :
    Qpq p q (Pi.single i 1) = if (i : ℕ) < p then 1 else -1 := by
  rw [Qpq, QuadraticMap.weightedSumSquares_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_apply, hj]
  · simp

theorem Qpq_isOrtho (p q : ℕ) {i j : Fin (p + q)} (hij : i ≠ j) :
    (Qpq p q).IsOrtho (Pi.single i 1) (Pi.single j 1) := by
  rw [QuadraticMap.IsOrtho]
  simp only [Qpq, QuadraticMap.weightedSumSquares_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hki : k = i
  · subst hki; simp [Pi.single_apply, hij]
  · by_cases hkj : k = j
    · subst hkj; simp [Pi.single_apply, hki]
    · simp [Pi.single_apply, hki, hkj]

noncomputable instance : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero

/-- 奇数次で `u² = 1` の元はスカラーではない。 -/
theorem not_scalar_of_odd {p q : ℕ} {u : Cl p q} (hodd : u ∈ evenOdd (Qpq p q) 1)
    (hu : u * u = 1) (r : ℝ) : u ≠ algebraMap ℝ _ r := by
  intro h
  have heven : u ∈ evenOdd (Qpq p q) 0 := by
    rw [h]; exact one_le_evenOdd_zero _ (Submodule.algebraMap_mem r)
  have h0 : u = 0 := by
    have := (evenOdd_isCompl (Qpq p q)).disjoint
    exact (Submodule.disjoint_def.1 this) u heven hodd
  rw [h0, zero_mul] at hu
  exact zero_ne_one hu

/-- 存在（`p ≥ 1` の場合）。 -/
theorem exists_cone_of_pos {p q : ℕ} (hp : 1 ≤ p) : ∃ P : RCone (Cl p q), P.IsNontrivial := by
  let i : Fin (p + q) := ⟨0, by omega⟩
  let u : Cl p q := ι (Qpq p q) (Pi.single i 1)
  have hu : u * u = 1 := by
    simp only [u, ι_sq_scalar, Qpq_single, i]
    simp [show (0 : ℕ) < p by omega]
  exact cone_of_involutive hu (not_scalar_of_odd (ι_mem_evenOdd_one _ _) hu)

/-- 存在（`p = 0, q ≥ 3` の場合）: `u = e₁e₂e₃` は `u² = 1`。 -/
theorem exists_cone_of_q_ge_three {q : ℕ} (hq : 3 ≤ q) : ∃ P : RCone (Cl 0 q), P.IsNontrivial := by
  let v : Fin 3 → Fin (0 + q) → ℝ := fun k => Pi.single ⟨k, by omega⟩ 1
  let a := ι (Qpq 0 q) (v 0)
  let b := ι (Qpq 0 q) (v 1)
  let c := ι (Qpq 0 q) (v 2)
  have hsq : ∀ k, ι (Qpq 0 q) (v k) * ι (Qpq 0 q) (v k) = -1 := by
    intro k
    rw [ι_sq_scalar, Qpq_single]
    simp
  have hanti : ∀ k l, k ≠ l →
      ι (Qpq 0 q) (v k) * ι (Qpq 0 q) (v l) = -(ι (Qpq 0 q) (v l) * ι (Qpq 0 q) (v k)) := by
    intro k l hkl
    apply ι_mul_ι_comm_of_isOrtho
    apply Qpq_isOrtho
    intro h
    apply hkl
    have := congrArg Fin.val h
    exact Fin.ext (by simpa using this)
  have ha : a * a = -1 := hsq 0
  have hb : b * b = -1 := hsq 1
  have hc : c * c = -1 := hsq 2
  have hab : b * a = -(a * b) := hanti 1 0 (by decide)
  have hac : c * a = -(a * c) := hanti 2 0 (by decide)
  have hbc : c * b = -(b * c) := hanti 2 1 (by decide)
  set u := a * b * c with hu_def
  have hu : u * u = 1 := by
    calc u * u = a * b * (c * a) * b * c := by simp only [hu_def, mul_assoc]
      _ = -(a * (b * a) * c * b * c) := by rw [hac]; noncomm_ring
      _ = a * a * b * (c * b) * c := by rw [hab]; noncomm_ring
      _ = -(a * a * (b * b) * (c * c)) := by rw [hbc]; noncomm_ring
      _ = 1 := by rw [ha, hb, hc]; noncomm_ring
  have hodd : u ∈ evenOdd (Qpq 0 q) 1 := by
    have h1 := evenOdd_mul_le (Qpq 0 q) 1 1
      (Submodule.mul_mem_mul (ι_mem_evenOdd_one _ (v 0)) (ι_mem_evenOdd_one _ (v 1)))
    have h2 := evenOdd_mul_le (Qpq 0 q) _ 1 (Submodule.mul_mem_mul h1 (ι_mem_evenOdd_one _ (v 2)))
    exact h2
  exact cone_of_involutive hu (not_scalar_of_odd hodd hu)

/-- `Cl_{0,1} ≅ ℂ` -/
noncomputable def cl01Equiv : Cl 0 1 ≃ₐ[ℝ] ℂ :=
  haveI : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
  (CliffordAlgebra.equivOfIsometry
    { toLinearEquiv := LinearEquiv.funUnique (Fin (0 + 1)) ℝ ℝ
      map_app' := fun m => by
        simp [Qpq, QuadraticMap.weightedSumSquares_apply, CliffordAlgebraComplex.Q_apply] }).trans
    CliffordAlgebraComplex.equiv

/-- `Cl_{0,2} ≅ ℍ` -/
noncomputable def cl02Equiv : Cl 0 2 ≃ₐ[ℝ] Quaternion ℝ :=
  (CliffordAlgebra.equivOfIsometry
    { toLinearEquiv := LinearEquiv.finTwoArrow ℝ ℝ
      map_app' := fun m => by
        simp [Qpq, QuadraticMap.weightedSumSquares_apply, CliffordAlgebraQuaternion.Q_apply,
          Fin.sum_univ_two]; ring }).trans
    (CliffordAlgebraQuaternion.equiv (c₁ := (-1 : ℝ)) (c₂ := -1))

/-- **論文 Theorem 6.2 の前半（定理 D）**。 -/
theorem clifford_nontrivial_iff (p q : ℕ) (hpq : 1 ≤ p + q) :
    (∃ P : RCone (Cl p q), P.IsNontrivial) ↔ ¬ ((p = 0 ∧ q = 1) ∨ (p = 0 ∧ q = 2)) := by
  constructor
  · rintro ⟨P, hP⟩ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact trivial_of_algEquiv cl01Equiv (fun P y hy => by
        obtain ⟨r, hr, h⟩ := complex_rcone_trivial P hy
        exact ⟨r, hr, by rw [h]; rfl⟩) P hP
    · exact trivial_of_algEquiv cl02Equiv (fun P y hy => by
        obtain ⟨r, hr, h⟩ := quaternion_rcone_trivial P hy
        exact ⟨r, hr, by rw [h]; rfl⟩) P hP
  · intro h
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · have hq : 3 ≤ q := by omega
      exact exists_cone_of_q_ge_three hq
    · exact exists_cone_of_pos hp

end PositiveCones
