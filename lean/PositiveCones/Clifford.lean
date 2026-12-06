/-
# Clifford 代数（論文 Theorem 6.2 の後半）

論文 Theorem 6.2 の最後の主張: 「`Cl_{p,q}` の任意の ℝ-cone において、`±e_i, ±e_j`（`i ≠ j`）の
うち正になれるのは高々一つ」。

* `PositiveCone.false_of_anticomm_unit` : 一般の環で、反可換で積が可逆な二元は同時に正になれない。
* `clifford_at_most_one` : Mathlib の `CliffordAlgebra Q` で、直交し `Q(v), Q(w) ≠ 0` な
  `v, w` について、`±ι(v)` と `±ι(w)` は同時に正になれない。
  （`e_i = ι(v)`, `Q(v) = ±1` の場合が論文の主張。）

Theorem 6.2 の前半（どの `(p,q)` で非自明な ℝ-cone があるか）は、実 Clifford 代数の
行列環への分類定理を使うが、これは Mathlib にまだないので形式化していない。
ただし、そのうち「`ℂ = Cl_{0,1}` と `ℍ = Cl_{0,2}` には非自明な ℝ-cone がない」という部分
（Lemma 6.1）は `DivisionAlgebras.lean` で証明した。
-/
import PositiveCones.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic

namespace PositiveCones

/-- 反可換で積が可逆な二元は同時に正になれない（自明でない環において）。 -/
theorem _root_.PositiveCone.false_of_anticomm_unit {A : Type*} [Ring A] [Nontrivial A]
    (P : PositiveCone A) {x y : A} (hx : x ∈ P) (hy : y ∈ P) (hanti : x * y = -(y * x))
    (hu : IsUnit (x * y)) : False := by
  have := (P.mul_eq_zero_of_anticomm hx hy hanti).1
  rw [this] at hu
  exact not_isUnit_zero hu

variable {M : Type*} [AddCommGroup M] [Module ℝ M] {Q : QuadraticForm ℝ M}

open CliffordAlgebra

/-- `Q(v) ≠ 0` なら `ι(v)` は可逆（`ι(v)² = Q(v)` だから）。 -/
theorem isUnit_ι {v : M} (hv : Q v ≠ 0) : IsUnit (ι Q v) := by
  have h1 : ι Q v * ((Q v)⁻¹ • ι Q v) = 1 := by
    rw [mul_smul_comm, ι_sq_scalar, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hv, map_one]
  have h2 : ((Q v)⁻¹ • ι Q v) * ι Q v = 1 := by
    rw [smul_mul_assoc, ι_sq_scalar, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hv, map_one]
  exact ⟨⟨ι Q v, (Q v)⁻¹ • ι Q v, h1, h2⟩, rfl⟩

/-- **論文 Theorem 6.2 の後半**: 直交する `v, w`（`Q(v), Q(w) ≠ 0`）について、
`x ∈ {ι v, -ι v}` と `y ∈ {ι w, -ι w}` が同時に正錐に入ることはない。 -/
theorem clifford_at_most_one [Nontrivial (CliffordAlgebra Q)]
    (P : PositiveCone (CliffordAlgebra Q)) {v w : M} (horth : Q.IsOrtho v w)
    (hv : Q v ≠ 0) (hw : Q w ≠ 0) {x y : CliffordAlgebra Q}
    (hxv : x = ι Q v ∨ x = -ι Q v) (hyw : y = ι Q w ∨ y = -ι Q w)
    (hx : x ∈ P) (hy : y ∈ P) : False := by
  have hanti0 := ι_mul_ι_comm_of_isOrtho horth
  have hunit0 : IsUnit (ι Q v * ι Q w) := (isUnit_ι hv).mul (isUnit_ι hw)
  refine P.false_of_anticomm_unit hx hy ?_ ?_
  · rcases hxv with rfl | rfl <;> rcases hyw with rfl | rfl <;> simp [hanti0]
  · rcases hxv with rfl | rfl <;> rcases hyw with rfl | rfl <;> simp [hunit0]

end PositiveCones
