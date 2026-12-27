import Ricci5.KummerConeRadialLaplacian

/-! First spherical harmonics times powers of squared radius on the
normal cover. The linear factor is an arbitrary hyperplane normal. -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.FlatCone.Exterior
open Hopf
local notation "D" => LocalMetric.partialDeriv

def dipole (l : Source →L[ℝ] ℝ) (p : ℝ) (x : Source) := l x*mass x^p

theorem dipole_smooth (l : Source →L[ℝ] ℝ) (p : ℝ) {x : Source} (hx : x≠0) :
    ContDiffAt ℝ 2 (dipole l p) x := l.contDiff.contDiffAt.mul (radial_smooth _ hx)

theorem second_linear_mul (l : Source →L[ℝ] ℝ) {f : Source → ℝ} {x : Source}
    (hf : ContDiffAt ℝ 2 f x) (i : Fin 4) :
    D (D (fun y => l y*f y) i) i x=2*l (Pi.single i 1)*D f i x+l x*D (D f i) i x := by
  let a := l (Pi.single i 1)
  have dl (y : Source) : D l i y=a := by rw [LocalMetric.partialDeriv,l.hasFDerivAt.fderiv]
  have eq : D (fun y => l y*f y) i =ᶠ[𝓝 x] (fun y => a*f y+l y*D f i y) := by
    filter_upwards [hf.eventually (by norm_num)] with y hy
    rw [LocalMetric.partial_mul_at l.differentiableAt (hy.differentiableAt (by norm_num)),dl]
  have hp := SpatialJet.partial_differentiable hf i
  have add : D (fun y => a*f y+l y*D f i y) i x=
      D (fun y => a*f y) i x+D (fun y => l y*D f i y) i x := by
    have h₁ := (hf.differentiableAt (by norm_num)).const_mul a
    have h₂ : DifferentiableAt ℝ (fun y => l y*D f i y) x := l.differentiableAt.mul hp
    simp only [LocalMetric.partialDeriv] at h₂ ⊢
    rw [fderiv_fun_add h₁ h₂,ContinuousLinearMap.add_apply]
  rw [LocalMetric.partial_germ_eq eq,add,LocalMetric.partial_scale,
    LocalMetric.partial_mul_at l.differentiableAt hp,dl]
  dsimp [a]
  ring

theorem dipole_lap (l : Source →L[ℝ] ℝ) (p : ℝ) {x : Source} (hx : x≠0) :
    lap (dipole l p) x=4*p*(p+2)*l x*mass x^(p-1) := by
  have expansion : ∑ i, x i • (Pi.single i (1:ℝ) : Source) = x := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  have linear : ∑ i, x i*l (Pi.single i 1)=l x := by
    simpa [map_sum] using congrArg l expansion
  let f := fun y => mass y^p
  have part (i : Fin 4) :
      2*l (Pi.single i 1)*D f i x=(4*p*mass x^(p-1))*(x i*l (Pi.single i 1)) := by
    unfold f
    rw [partial_radial p hx]
    ring
  have h : lap (dipole l p) x=
      (∑ i, 2*l (Pi.single i 1)*D f i x)+l x*lap f x := by
    unfold lap
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => second_linear_mul l (radial_smooth p hx) i
  rw [h]
  simp_rw [part]
  rw [←Finset.mul_sum,linear,show lap f x=_ from lap_radial p hx]
  ring

end Ricci5.Kummer.FlatCone.Exterior
