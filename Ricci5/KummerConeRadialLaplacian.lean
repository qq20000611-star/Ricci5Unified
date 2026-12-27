import Ricci5.KummerConeMaximum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! In the flat coordinates lifted from the punctured Kummer cone, the
Euclidean squared radius is the same Hopf mass used for the ALE end. -/
noncomputable section
open Filter Topology
namespace Ricci5.Kummer.FlatCone
open Hopf
local notation "D" => LocalMetric.partialDeriv

theorem mass_smooth : ContDiff ℝ (⊤ : ℕ∞) mass := by unfold mass; fun_prop

theorem mass_pos {x : Source} (hx : x≠0) : 0<mass x :=
  (mass_nonneg x).lt_of_ne' (mt (mass_eq_zero_iff x).mp hx)

theorem mass_axis (x : Source) (i : Fin 4) (t : ℝ) :
    mass (axis x i t)=mass x+2*x i*t+t^2 := by
  fin_cases i <;> simp [axis,mass] <;> ring

theorem partial_mass (x : Source) (i : Fin 4) : D mass i x=2*x i := by
  have he : mass ∘ axis x i = (fun t : ℝ => mass x+2*x i*t+t^2) := funext (mass_axis x i)
  have ha := (axis_deriv x i 0 (mass_smooth.differentiable (by simp) _)).deriv
  have hd := (((hasDerivAt_id (0:ℝ)).const_mul (2*x i)).const_add (mass x)).add
    ((hasDerivAt_id (0:ℝ)).pow 2)
  rw [he] at ha
  simpa using ha.symm.trans hd.deriv

theorem radial_smooth (s : ℝ) {x : Source} (hx : x≠0) :
    ContDiffAt ℝ 2 (fun y => mass y^s) x :=
  (show ContDiffAt ℝ 2 mass x by unfold mass; fun_prop).rpow_const_of_ne (mass_pos hx).ne'

theorem partial_radial (s : ℝ) {x : Source} (hx : x≠0) (i : Fin 4) :
    D (fun y => mass y^s) i x=s*mass x^(s-1)*(2*x i) := by
  have hd := (mass_smooth.differentiable (by simp) x).hasFDerivAt.rpow_const
    (p:=s) (Or.inl (mass_pos hx).ne')
  rw [LocalMetric.partialDeriv,hd.fderiv]
  change s*mass x^(s-1)*D mass i x=_
  rw [partial_mass]

private theorem partial_coordinate (x : Source) (i : Fin 4) :
    D (fun z : Source => z i) i x=1 := by
  simp [LocalMetric.partialDeriv,(hasFDerivAt_apply (𝕜:=ℝ) i x).fderiv]

private theorem second_radial (s : ℝ) {x : Source} (hx : x≠0) (i : Fin 4) :
    D (D (fun y => mass y^s) i) i x =
      4*s*(s-1)*mass x^(s-2)*x i^2+2*s*mass x^(s-1) := by
  have he : D (fun y => mass y^s) i =ᶠ[𝓝 x] fun y => s*mass y^(s-1)*(2*y i) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact partial_radial s hy i
  rw [LocalMetric.partial_germ_eq he,
    LocalMetric.partial_mul_at (((radial_smooth (s-1) hx).differentiableAt (by norm_num)).const_mul s)
      ((hasFDerivAt_apply (𝕜:=ℝ) i x).differentiableAt.const_mul 2),
    LocalMetric.partial_scale,LocalMetric.partial_scale,partial_radial (s-1) hx,partial_coordinate]
  rw [show s-1-1=s-2 by ring]
  ring

/-- With m=|x|², the four-dimensional radial power has Laplacian
4s(s+1)m^(s−1) at each nonzero point. -/
theorem lap_radial (s : ℝ) {x : Source} (hx : x≠0) :
    lap (fun y => mass y^s) x=4*s*(s+1)*mass x^(s-1) := by
  have hm : mass x^(s-2)*mass x=mass x^(s-1) := by
    rw [← Real.rpow_add_one (mass_pos hx).ne',show s-2+1=s-1 by ring]
  unfold lap
  simp_rw [second_radial s hx]
  rw [Fin.sum_univ_four]
  calc
    _ = 4*s*(s-1)*(mass x^(s-2)*mass x)+8*s*mass x^(s-1) := by
      unfold mass; ring
    _ = _ := by rw [hm]; ring

end Ricci5.Kummer.FlatCone
