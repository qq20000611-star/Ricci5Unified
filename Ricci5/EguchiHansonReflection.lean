import Ricci5.KummerConeRadialLaplacian

/-! Reflections in arbitrary hyperplanes on the Euclidean normal cover.
The Laplacian calculation uses the same coordinate partials as the
comparison principle, although the standard Lean norm on Source is sup. -/
noncomputable section
open Filter Topology
namespace Ricci5.Kummer.FlatCone.Exterior
open Hopf
local notation "D" => LocalMetric.partialDeriv

def normal (n : Source) : Source →L[ℝ] ℝ :=
  ∑ i, (n i) • ContinuousLinearMap.proj i
def mirror (n : Source) : Source →L[ℝ] Source :=
  ContinuousLinearMap.id ℝ Source-(2:ℝ) • (normal n).smulRight n

theorem normal_apply (n x : Source) : normal n x=∑ i, n i*x i := by
  simp [normal,ContinuousLinearMap.sum_apply]

@[simp] theorem normal_self (n : Source) : normal n n=mass n := by
  simp [normal_apply,Fin.sum_univ_four,mass,pow_two]

@[simp] theorem normal_axis (n : Source) (i : Fin 4) : normal n (Pi.single i 1)=n i := by
  simp [normal_apply,Pi.single_apply]

theorem mirror_apply (n x : Source) : mirror n x=x-(2*normal n x) • n := by
  simp [mirror,smul_smul]

theorem mass_step (n x : Source) (r : ℝ) :
    mass (x-r • n)=mass x-2*r*normal n x+r^2*mass n := by
  simp only [mass,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,normal_apply,Fin.sum_univ_four]
  ring

theorem mirror_mass {n : Source} (hn : mass n=1) (x : Source) :
    mass (mirror n x)=mass x := by rw [mirror_apply,mass_step,hn]; ring

theorem mirror_fixed {n x : Source} (h : normal n x=0) : mirror n x=x := by
  simp [mirror_apply,h]

theorem mirror_normal {n : Source} (hn : mass n=1) : mirror n n= -n := by
  rw [mirror_apply,normal_self,hn,mul_one,two_smul]; abel

private theorem diag_comp (R : Source →L[ℝ] Source) {f : Source → ℝ} {x : Source}
    (hf : ContDiffAt ℝ 2 f (R x)) (i : Fin 4) :
    D (D (f ∘ R) i) i x=fderiv ℝ (fderiv ℝ f) (R x) (R (Pi.single i 1)) (R (Pi.single i 1)) := by
  let u := R (Pi.single i 1)
  have germ : D (f ∘ R) i =ᶠ[𝓝 x] fun y => fderiv ℝ f (R y) u := by
    filter_upwards [R.continuous.continuousAt.eventually (hf.eventually (by norm_num))] with y hy
    rw [LocalMetric.partialDeriv,fderiv_comp y (hy.differentiableAt (by norm_num)) R.differentiableAt,
      R.hasFDerivAt.fderiv]
    rfl
  rw [LocalMetric.partial_germ_eq germ,LocalMetric.partialDeriv]
  have hd := (hf.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have dd : DifferentiableAt ℝ (fun y => fderiv ℝ f (R y)) x := hd.comp x R.differentiableAt
  rw [fderiv_clm_apply dd (differentiableAt_const _)]
  have v : fderiv ℝ (fun y => fderiv ℝ f (R y)) x=(fderiv ℝ (fderiv ℝ f) (R x)).comp R :=
    (hd.hasFDerivAt.comp x R.hasFDerivAt).fderiv
  simp [v,u]

theorem lap_mirror {n : Source} (hn : mass n=1) {f : Source → ℝ} {x : Source}
    (hf : ContDiffAt ℝ 2 f (mirror n x)) : lap (f ∘ mirror n) x=lap f (mirror n x) := by
  let H := fderiv ℝ (fderiv ℝ f) (mirror n x)
  let e := fun i : Fin 4 => (Pi.single i 1 : Source)
  have coord : ∑ i, n i • e i=n := by
    ext i
    simp [e,Finset.sum_apply,Pi.single_apply]
  have col : (∑ i, n i*H (e i) n)=H n n := by
    simpa only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
      using congrArg (fun y => H y n) coord
  have row : (∑ i, n i*H n (e i))=H n n := by
    simpa only [map_sum,map_smul,smul_eq_mul] using congrArg (H n) coord
  have squares : (∑ i, n i^2)=1 := by simpa only [Fin.sum_univ_four,mass] using hn
  have diag (i) : D (D (f ∘ mirror n) i) i x=
      H (e i) (e i) - 2*(n i*H (e i) n) - 2*(n i*H n (e i)) + 4*(n i^2)*H n n := by
    rw [diag_comp _ hf]
    change H (mirror n (e i)) (mirror n (e i))=_
    simp only [e,mirror_apply,normal_axis,map_sub,map_smul,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  have direct (i) : D (D f i) i (mirror n x)=H (e i) (e i) := by
    have hd := (hf.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
    unfold LocalMetric.partialDeriv
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp [e,H]
  unfold lap
  simp_rw [diag,direct]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    ←Finset.mul_sum,←Finset.mul_sum,←Finset.sum_mul,←Finset.mul_sum,col,row,squares]
  ring

end Ricci5.Kummer.FlatCone.Exterior
