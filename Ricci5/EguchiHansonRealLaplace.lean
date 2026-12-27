import Ricci5.EguchiHansonHarmonicChart

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Equality between the ordinary scalar Laplace-Beltrami operator in
real coordinates and the affine two-line expression in the global
Eguchi-Hanson maximum principle. Only C² is required. -/
noncomputable section
open Matrix Set Filter Topology
namespace Ricci5.Kummer.EHMaximum.RealChart
open CanonicalForm CapMetric LocalMetric
local notation "D" => LocalMetric.partialDeriv
local notation "Γ" => LocalMetric.christoffel
variable {a : ℝ}

open LocalMetric.ShiftedSlice LocalMetric.ShiftedSlice.Bochner

def partials (f : R → ℝ) (x : R) (i j : Fin 4) := D (D f j) i x

theorem coord_second {f : R → ℝ} (h : ContDiff ℝ 2 f) (x v : R) :
    deriv (deriv (fun t : ℝ => f (x+t • v))) 0 = quad v (partials f x) := by
  let L (t : ℝ) := x+t • v
  have d (t : ℝ) : HasDerivAt L v t := by
    simpa only [L,id_eq,one_smul] using! ((hasDerivAt_id t).smul_const v).const_add x
  have e : deriv (fun t => f (L t))=fun t => ∑ j, v j*D f j (L t) := by
    funext t
    exact (((h.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
      (d t)).deriv).trans (rate_expand f (L t) v)
  have rate (j : Fin 4) : HasDerivAt (fun t => v j*D f j (L t))
      (v j * fderiv ℝ (D f j) x v) 0 :=
    ((jet_diff h.contDiffAt j).hasFDerivAt.comp_hasDerivAt_of_eq _ (d 0)
      (by simp [L])).const_mul (v j)
  change deriv (deriv (fun t => f (L t))) 0=_
  rw [e,(HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ => rate j)).deriv]
  simp only [rate_expand,Finset.mul_sum,quad,partials]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem complex_second {f : R → ℝ} (h : ContDiff ℝ 2 f) (p v : C2) :
    4*lineLevi (fun y => f (coord y)) p v=inPlane v (partials f (coord p)) := by
  simp only [lineLevi,map_add,map_smul,coord_second h,inPlane]
  ring

theorem lap_equiv (ha : 0<a) {f : R → ℝ} (h : ContDiff ℝ 2 f) (p : C2) :
    lap a (fun y => f (coord y)) p=scalarLap (gram a) f (coord p) := by
  rw [lap_reduction ha]
  refine Eq.trans ?_ (trace_planes ha p (partials f (coord p))).symm
  rw [← complex_second h,← complex_second h,lap,horWeight,vertWeight]
  ring

end Ricci5.Kummer.EHMaximum.RealChart
