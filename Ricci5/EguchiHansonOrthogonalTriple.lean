import Ricci5.EguchiHansonAngularForms

/-! The three exact two-forms in an orthonormal Euler frame of the metric.
The first two rotate with the fibre angle of the Hopf fibration. -/
noncomputable section
open Set Function Matrix Filter Topology
namespace Ricci5.EguchiHanson.AngularForms
open PeriodForm

private def lengths (a : ℝ) (x : Space4) : Space4 :=
  let r := x 0
  let d := Real.sqrt (r^4-a^4)
  ![r^2/d,r/2,r*Real.sin (x 1)/2,d/(2*r)]

private def directions (x : Space4) (k : Fin 4) : Space4 :=
  ![dx 0,dx 1,dx 2,link x 2] k

theorem orthCoframe_explicit {a : ℝ} {x : Space4} (ha : 0<a) (hx : x∈chart a) (k i : Fin 4) :
    orthCoframe a x k i=lengths a x k*directions x k i := by
  let r := x 0
  let d := Real.sqrt (r^4-a^4)
  have hr : 0<r := ha.trans hx.1
  have disc : 0<r^4-a^4 := sub_pos.mpr (pow_lt_pow_left₀ hx.1 ha.le (by decide))
  have hd : 0<d := Real.sqrt_pos.mpr disc
  have hs := Real.sin_pos_of_mem_Ioo hx.2
  have hF : profile a r=d^2/r^4 := by
    rw [show d^2=r^4-a^4 from Real.sq_sqrt disc.le]
    change 1-a^4/r^4=_; field_simp [hr.ne']
  have sq : weights a x k=(lengths a x k)^2 := by
    fin_cases k <;> simp [weights,angular,lengths,hF,←show r=x 0 from rfl,←show d=Real.sqrt (r^4-a^4) from rfl] <;>
      field_simp [hd.ne',hr.ne'] <;> ring
  have pos : 0≤lengths a x k := by
    fin_cases k <;> simp [lengths,←show r=x 0 from rfl,←show d=Real.sqrt (r^4-a^4) from rfl] <;> positivity
  have cf : coframe k i (x 1)=directions x k i := by
    fin_cases k <;> fin_cases i <;> simp (config := {decide:=true}) [coframe,transvection,Matrix.single,directions,link,dx]
  rw [orthCoframe,sq,Real.sqrt_sq pos,cf]

/-- Cyclic orthonormal pairs, before the Hopf-angle rotation. -/
def frameTwo (a : ℝ) (x : Space4) (n : Fin 3) (i j : Fin 4) :=
  wedge (orthCoframe a x 0) (orthCoframe a x n.succ) i j-
    wedge (orthCoframe a x (next n).succ) (orthCoframe a x (next (next n)).succ) i j

def rotated (ψ : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![Real.cos ψ*v 0+Real.sin ψ*v 1,-Real.sin ψ*v 0+Real.cos ψ*v 1,v 2]

theorem orthogonal_triple {a : ℝ} {x : Space4} (ha : 0<a) (hx : x∈chart a) (n : Fin 3) (i j : Fin 4) :
    exterior (primitive a n) x i j=rotated (x 3) (fun b => frameTwo a x b i j) n := by
  let r := x 0
  let d := Real.sqrt (r^4-a^4)
  have hr : 0<r := ha.trans hx.1
  have hd : 0<d := Real.sqrt_pos.mpr (sub_pos.mpr (pow_lt_pow_left₀ hx.1 ha.le (by decide)))
  rw [triple_formula ha x hx.1]
  unfold rotated frameTwo wedge
  simp_rw [orthCoframe_explicit ha hx]
  fin_cases n <;> simp (config := {decide:=true}) [next,radialFactor,radialSlope,directions,lengths,link,
    ←show r=x 0 from rfl,←show d=Real.sqrt (r^4-a^4) from rfl] <;>
    field_simp [hr.ne',hd.ne'] <;> ring_nf <;>
    simp only [show Real.cos (x 3)^2=1-Real.sin (x 3)^2 by linarith [Real.sin_sq_add_cos_sq (x 3)]] <;> ring

private theorem raw_components {a : ℝ} {x : Space4} (ha : 0<a) (hx : x∈chart a) :
    frameTwo a x 0 2 3= -Real.sqrt ((x 0)^4-a^4)/4*Real.sin (x 1) ∧
    frameTwo a x 0 3 1=0 ∧ frameTwo a x 0 1 2=0 := by
  have hr : x 0≠0 := (ha.trans hx.1).ne'
  unfold frameTwo wedge
  simp_rw [orthCoframe_explicit ha hx]
  simp (config := {decide:=true}) [next,directions,lengths,link,dx]
  field_simp [hr] <;> ring

def exteriorTwo (A : Space4 → Fin 4 → Fin 4 → ℝ) (x : Space4) (i j k : Fin 4) :=
  LocalMetric.partialDeriv (fun p => A p j k) i x+
    LocalMetric.partialDeriv (fun p => A p k i) j x+
    LocalMetric.partialDeriv (fun p => A p i j) k x

/-- On the angular coordinate directions one can see directly why the
first unrotated candidate is not closed. -/
theorem unrotated_angular_derivative {a : ℝ} {x : Space4} (ha : 0<a) (hx : x∈chart a) :
    exteriorTwo (fun y => frameTwo a y 0) x 1 2 3=
      -(Real.sqrt ((x 0)^4-a^4)/4)*Real.cos (x 1) := by
  have region : ∀ᶠ y in 𝓝 x, y∈chart a := (isOpen_chart a).mem_nhds hx
  have a23 : (fun y => frameTwo a y 0 2 3)=ᶠ[𝓝 x]
      fun y => -(radialFactor a (y 0) 0)*Real.sin (y 1) := by
    filter_upwards [region] with y hy
    simpa [radialFactor,neg_div] using (raw_components ha hy).1
  have a31 : (fun y => frameTwo a y 0 3 1)=ᶠ[𝓝 x] (fun _ => (0:ℝ)) :=
    region.mono fun y hy => (raw_components ha hy).2.1
  have a12 : (fun y => frameTwo a y 0 1 2)=ᶠ[𝓝 x] (fun _ => (0:ℝ)) :=
    region.mono fun y hy => (raw_components ha hy).2.2
  have d := ((radialFactor_derivative ha hx.1 0).comp_hasFDerivAt x
    (hasFDerivAt_apply (𝕜:=ℝ) 0 x)).neg.mul ((Real.hasDerivAt_sin (x 1)).comp_hasFDerivAt x
      (hasFDerivAt_apply (𝕜:=ℝ) 1 x))
  unfold exteriorTwo LocalMetric.partialDeriv
  rw [a23.fderiv_eq,show fderiv ℝ (fun y => -(radialFactor a (y 0) 0)*Real.sin (y 1)) x=_ from d.fderiv,a31.fderiv_eq,a12.fderiv_eq]
  simp (config := {decide:=true}) [radialFactor,Pi.single_apply,mul_comm]

theorem unrotated_not_closed {a r : ℝ} (ha : 0<a) (hr : a<r) (φ ψ : ℝ) :
    exteriorTwo (fun y => frameTwo a y 0) ![r,Real.pi/3,φ,ψ] 1 2 3≠0 := by
  have hx : ![r,Real.pi/3,φ,ψ]∈chart a := ⟨hr,by
    change Real.pi/3∈Ioo 0 Real.pi; constructor <;> linarith [Real.pi_pos]⟩
  rw [unrotated_angular_derivative ha hx]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Real.cos_pi_div_three]
  have h : 0<r^4-a^4 := sub_pos.mpr (pow_lt_pow_left₀ hr ha.le (by decide))
  exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (Real.sqrt_pos.mpr h).ne' (by norm_num))) (by norm_num)

end Ricci5.EguchiHanson.AngularForms
