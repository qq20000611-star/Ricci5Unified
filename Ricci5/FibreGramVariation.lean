import Ricci5.FibreVolumeTrace

/-! Trace of the parameter variation seen in any fixed numbering
of the fibre chart. Equality of metric families gives equality of
their rates by differentiation along the actual coordinate line. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g G T U : CoordinateSpace d → CoordinateMatrix d} {q : CoordinateSpace d}

variable {m : ℕ} {M : MetricFamily d m} {V : GaugeFamily d m}
  {P : CoordinateSpace 2 → CoordinateSpace m} {u : CoordinateSpace 2}

theorem inverse_relabel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Fin d ≃ ι) (B : Matrix ι ι ℝ) (h : (B.submatrix e e).PosDef) :
    (B.submatrix e e)⁻¹ = (B⁻¹).submatrix e e := by
  have b := h.det_pos
  rw [det_submatrix_equiv_self] at b
  apply Matrix.inv_eq_left_inv
  rw [Matrix.submatrix_mul_equiv,Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr b.ne'),Matrix.submatrix_one_equiv]

theorem trace_gram {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : CoordinateSpace m} (e : Fin d ≃ ι) (B : ℝ → Matrix ι ι ℝ)
    (A : Fin m) (h : (M p q).PosDef)
    (r : ∀ i j, DifferentiableAt ℝ (fun y => M y q i j) p)
    (a : ∀ᶠ t in 𝓝 (p A), M (coordLine p A t) q=(B t).submatrix e e) :
    fibreTrace (M p) (variation M A p) q =
      trace ((B (p A))⁻¹ * Matrix.of (fun i j => deriv (fun t => B t i j) (p A))) := by
  let v := Matrix.of (fun i j => deriv (fun t => B t i j) (p A))
  have y : coordLine p A (p A)=p := by simp [coordLine]
  have c := a.self_of_nhds
  rw [y] at c
  have b : variation M A p q=v.submatrix e e := by
    ext i j
    have w : (fun t => B t (e i) (e j)) =ᶠ[𝓝 (p A)] (fun t => M (coordLine p A t) q i j) :=
      a.mono fun t z => congrArg (fun g => g i j) z.symm
    exact ((line_derivative (r i j) A).congr_of_eventuallyEq w).deriv.symm
  rw [fibreTrace,b,c,inverse_relabel e _ (c ▸ h),Matrix.submatrix_mul_equiv]
  exact e.sum_comp (fun i => ((B (p A))⁻¹ * v) i i)

end Ricci5.LocalMetric.ShiftedSlice
