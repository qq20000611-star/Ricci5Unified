import Ricci5.FlatHeatMaximum
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Explicit past-time and puncture barriers for scalar heat on the flat
four-dimensional normal cover times an unbounded axial line. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.FlatHeat
open Hopf FlatCone

structure RegularAt (f : Field) (t z : ℝ) (x : Source) : Prop where
  time : DifferentiableAt ℝ (fun q => f (q,z,x)) t
  axial : ContDiffAt ℝ 2 (fun q => f (t,q,x)) z
  normal : ContDiffAt ℝ 2 (fun q => f (t,z,q)) x

theorem RegularAt.add {f g : Field} {t z : ℝ} {x : Source}
    (hf : RegularAt f t z x) (hg : RegularAt g t z x) : RegularAt (f+g) t z x :=
  ⟨hf.time.add hg.time,hf.axial.add hg.axial,hf.normal.add hg.normal⟩

theorem RegularAt.scale {f : Field} {t z : ℝ} {x : Source}
    (hf : RegularAt f t z x) (v : ℝ) : RegularAt (fun p => v*f p) t z x :=
  ⟨hf.time.const_mul _,contDiffAt_const.mul hf.axial,contDiffAt_const.mul hf.normal⟩

theorem operator_add {f g : Field} {t z : ℝ} {x : Source} (c : ℝ)
    (hf : RegularAt f t z x) (hg : RegularAt g t z x) :
    operator c (f+g) t z x=operator c f t z x+operator c g t z x := by
  have h := iteratedDeriv_add (n:=2) hf.axial hg.axial
  simp only [iteratedDeriv_succ,iteratedDeriv_zero] at h
  unfold operator
  simp only [Pi.add_apply]
  have dt := deriv_add hf.time hg.time
  change deriv (fun q => f (q,z,x)+g (q,z,x)) t=_ at dt
  change deriv (deriv (fun q => f (t,q,x)+g (t,q,x))) z=_ at h
  have dx := lap_add hf.normal hg.normal
  change lap (fun q => f (t,z,q)+g (t,z,q)) x=_ at dx
  rw [dt,h,dx]; ring

theorem operator_scale {f : Field} {t z : ℝ} {x : Source} (c v : ℝ)
    (hf : RegularAt f t z x) : operator c (fun p => v*f p) t z x=v*operator c f t z x := by
  have h := iteratedDeriv_const_mul (n:=2) v hf.axial
  simp only [iteratedDeriv_succ,iteratedDeriv_zero] at h
  unfold operator
  rw [deriv_const_mul v hf.time,h,lap_scale]; ring

def decay (s k d : ℝ) : Field := fun p => Real.exp (-k*(p.1-s))*(mass p.2.2)^d

def puncture : Field := fun p => (mass p.2.2)^(-1:ℝ)

def penalty (s c : ℝ) : Field := fun p => 1+p.2.1^2+(2*c+1)*(p.1-s)

theorem decay_regular (s k d t z : ℝ) {x : Source} (hx : x≠0) : RegularAt (decay s k d) t z x := by
  constructor
  · dsimp [decay]; fun_prop
  · exact contDiffAt_const (c:=Real.exp (-k*(t-s))*mass x^d)
  · exact (contDiffAt_const (c:=Real.exp (-k*(t-s)))).mul (radial_smooth d hx)

theorem decay_operator (s k d t z c : ℝ) {x : Source} (hx : x≠0) :
    operator c (decay s k d) t z x =
      Real.exp (-k*(t-s))*mass x^(d-1)*(-k*mass x-4*d*(d+1)) := by
  have hd := (((hasDerivAt_id t).sub_const s).const_mul (-k)).exp.mul_const (mass x^d)
  have eqn : mass x^d=mass x^(d-1)*mass x := by
    rw [←Real.rpow_add_one (mass_pos hx).ne',sub_add_cancel]
  dsimp only [operator,decay]
  simp only [id_eq] at hd
  rw [hd.deriv,lap_scale,lap_radial d hx]
  simp only [deriv_const',deriv_const,mul_zero,sub_zero,mul_one]
  rw [eqn]; ring

theorem puncture_regular (t z : ℝ) {x : Source} (hx : x≠0) : RegularAt puncture t z x :=
  ⟨differentiableAt_const (mass x^(-1:ℝ)),contDiffAt_const (c:=mass x^(-1:ℝ)),radial_smooth _ hx⟩

theorem puncture_operator (t z c : ℝ) {x : Source} (hx : x≠0) : operator c puncture t z x=0 := by
  unfold operator puncture
  rw [lap_radial _ hx]
  simp

theorem penalty_regular (s c t z : ℝ) (x : Source) : RegularAt (penalty s c) t z x := by
  constructor <;> dsimp [penalty] <;> fun_prop

theorem penalty_operator (s c t z : ℝ) (x : Source) : operator c (penalty s c) t z x=1 := by
  have dt := (((hasDerivAt_id t).sub_const s).const_mul (2*c+1)).const_add (1+z^2)
  have eqn : deriv (fun a : ℝ => 1+a^2+(2*c+1)*(t-s)) = fun a => 2*a := by
    funext a
    simpa using! ((((hasDerivAt_id a).pow 2).const_add 1).add_const ((2*c+1)*(t-s))).deriv
  dsimp only [operator,penalty]
  simp only [id_eq] at dt
  have dz : deriv (fun a : ℝ => 2*a) z=2 := by simpa using! ((hasDerivAt_id z).const_mul 2).deriv
  rw [dt.deriv,eqn,dz,lap_const]; ring

/-- Exponential decay at fixed outer squared radius B. The fundamental
solution handles the missing vertex and the axial penalty supplies strictness. -/
def outerBarrier (s B d C K ε c : ℝ) : Field :=
  (fun _ => K)+(fun p => C*decay s (-(4*d*(d+1))/B) d p)+
    (fun p => ε*puncture p)+(fun p => ε*penalty s c p)

theorem outerBarrier_regular (s B d C K ε c t z : ℝ) {x : Source} (hx : x≠0) :
    RegularAt (outerBarrier s B d C K ε c) t z x :=
by
  have reg : RegularAt (fun _ => K) t z x := ⟨differentiableAt_const _,contDiffAt_const,contDiffAt_const⟩
  exact (((reg.add ((decay_regular _ _ _ _ _ hx).scale C)).add ((puncture_regular _ _ hx).scale ε)).add
    ((penalty_regular _ _ _ _ _).scale ε))

theorem outerBarrier_gain (s d K c t z : ℝ) {B C ε : ℝ} (hB : 0<B) (hC : 0≤C)
    (_hε : 0<ε) (h₁ : -1<d) (h₂ : d<0) {x : Source} (hx : x≠0) (hb : mass x≤B) :
    ε≤operator c (outerBarrier s B d C K ε c) t z x := by
  have reg : RegularAt (fun _ => K) t z x := ⟨differentiableAt_const _,contDiffAt_const,contDiffAt_const⟩
  let k := -(4*d*(d+1))/B
  have hk : 0≤k := div_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))) hB.le
  have prod : 0≤ -k*mass x-4*d*(d+1) := by
    have h := mul_le_mul_of_nonneg_left hb hk
    have id : k*B= -(4*d*(d+1)) := div_mul_cancel₀ _ hB.ne'
    linarith
  have pos : 0≤operator c (decay s k d) t z x := by
    rw [decay_operator _ _ _ _ _ _ hx]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos (mass_pos hx) _).le) prod
  have zero : operator c (fun _ => K) t z x=0 := by simp [operator,lap_const]
  have a := (decay_regular s k d t z hx).scale C
  have b := (puncture_regular t z hx).scale ε
  have e := (penalty_regular s c t z x).scale ε
  change ε≤operator c (((fun _ => K)+(fun p => C*decay s k d p))+(fun p => ε*puncture p)+(fun p => ε*penalty s c p)) t z x
  rw [operator_add c ((reg.add a).add b) e,operator_add c (reg.add a) b,operator_add c reg a,
    zero,operator_scale c C (decay_regular _ _ _ _ _ hx),operator_scale c ε (puncture_regular _ _ hx),
    operator_scale c ε (penalty_regular _ _ _ _ _),puncture_operator _ _ _ hx,penalty_operator]
  linarith [mul_nonneg hC pos]

theorem outerBarrier_strict (s d K c t z : ℝ) {B C ε : ℝ} (hB : 0<B) (hC : 0≤C)
    (hε : 0<ε) (h₁ : -1<d) (h₂ : d<0) {x : Source} (hx : x≠0) (hb : mass x≤B) :
    0<operator c (outerBarrier s B d C K ε c) t z x := by
  exact hε.trans_le (outerBarrier_gain s d K c t z hB hC hε h₁ h₂ hx hb)

end Ricci5.Kummer.FlatHeat
