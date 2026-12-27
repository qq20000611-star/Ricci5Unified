import Ricci5.EguchiHansonParallelForms
import Ricci5.SelfDualConnection

/-! The curvature of the regular Eguchi--Hanson cap in its adapted coframe.
The three curvature coefficients are λ, λ, -2λ. -/
noncomputable section
open Filter Matrix Set Function Topology
namespace Ricci5.EguchiHanson.AngularForms
open LocalMetric PeriodForm

def radialEigenvalue (a r : ℝ) := 2*a^4/r^6

def rate (a : ℝ) (n : Fin 3) (r : ℝ) :=
  if n=2 then longRate a r else radialRate a r

def eigenvalue (a : ℝ) (n : Fin 3) (r : ℝ) :=
  if n=2 then -2*radialEigenvalue a r else radialEigenvalue a r

theorem rate_derivative {a r : ℝ} (ha : 0<a) (hr : a<r) (n : Fin 3) :
    HasDerivAt (rate a n) ((eigenvalue a n r-(rate a n r)^2)*radialLength a r) r := by
  have nz := (ha.trans hr).ne'
  have dp := disc_deriv ha hr
  have dn := (disc_pos ha hr).ne'
  have ds : (discRoot a r)^2=r^4-a^4 :=
    Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ ha.le hr.le 4))
  have ap : a^4=r^4-(discRoot a r)^2 := by linarith only [ds]
  have c := dp.div ((hasDerivAt_id r).pow 3) (pow_ne_zero _ nz)
  have b := ((hasDerivAt_id r).const_mul 2).div dp dn
  by_cases en : n=2
  · rw [show rate a n=(fun t => middleRate a t-radialRate a t) by funext t; simp [rate,en,longRate]]
    simp only [eigenvalue,en,if_true]
    convert b.sub c using 1
    · rfl
    simp only [Pi.pow_apply,id_eq]
    dsimp [middleRate,radialRate,radialEigenvalue,radialLength]
    rw [ap]
    field_simp [nz,dn] <;> ring
  · rw [show rate a n=radialRate a by funext t; simp [rate,en]]
    simp only [eigenvalue,en,if_false]
    convert c using 1
    · rfl
    simp only [Pi.pow_apply,id_eq]
    dsimp [radialRate,radialEigenvalue,radialLength]
    rw [ap]
    field_simp [nz,dn] <;> ring

private theorem angular_rate_relation {a r : ℝ} (ha : 0<a) (hr : a<r) (n : Fin 3) :
    -rate a n r*(if n=2 then 2*radialRate a r else middleRate a r)+
      2*rate a (next n) r*rate a (next (next n)) r=eigenvalue a n r := by
  have nz := (ha.trans hr).ne'
  have dn := (disc_pos ha hr).ne'
  have ds : (discRoot a r)^2=r^4-a^4 := Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ ha.le hr.le 4))
  have ap : a^4=r^4-(discRoot a r)^2 := by linarith only [ds]
  fin_cases n <;> simp [next,rate,eigenvalue,longRate,radialRate,middleRate,radialEigenvalue,ap] <;>
    field_simp [nz,dn] <;> ring

def rateForm (a : ℝ) : ConnectionTriple := fun n x j => rate a n (x 0)*adaptedForm a x n.succ j

def positiveTwo (a : ℝ) (x : Space4) (n : Fin 3) (i j : Fin 4) :=
  wedge (adaptedForm a x 0) (adaptedForm a x n.succ) i j+
    wedge (adaptedForm a x (next n).succ) (adaptedForm a x (next (next n)).succ) i j

theorem rate_curvature {a : ℝ} {x : Space4} (ha : 0<a) (hx : a<x 0) (n : Fin 3) (i j : Fin 4) :
    exterior (rateForm a n) x i j+2*crossProduct3 (fun l => rateForm a l x i) (fun l => rateForm a l x j) n=
      eigenvalue a n (x 0)*positiveTwo a x n i j := by
  let r := x 0
  let C := fun l => rate a l r
  let V := eigenvalue a n r
  let B := if n=2 then 2*radialRate a r else middleRate a r
  let E := adaptedForm a x
  have ds := (rate_derivative ha hx n).comp_hasFDerivAt x (hasFDerivAt_apply (𝕜:=ℝ) 0 x)
  have d (p q : Fin 4) : partialDeriv (fun y => rateForm a n y q) p x=
      (V-(C n)^2)*E 0 p*E n.succ q+C n*partialDeriv (fun y => adaptedForm a y n.succ q) p x := by
    unfold rateForm
    rw [partial_mul_at (f:=fun y : Space4 => rate a n (y 0)) ds.differentiableAt (adapted_differentiable ha hx n.succ q)]
    have dr : partialDeriv (fun y : Space4 => rate a n (y 0)) p x=(V-(C n)^2)*radialLength a r*dx 0 p := by
      unfold partialDeriv
      rw [show fderiv ℝ (fun y : Space4 => rate a n (y 0)) x=_ from ds.fderiv]
      simp [V,C,r,dx,mul_comm]
    rw [dr]
    change _=(V-(C n)^2)*(radialLength a r*dx 0 p)*_+_
    ring
  have curl := angular_exterior ha hx n i j
  change exterior (fun y => adaptedForm a y n.succ) x i j=
    C n*wedge (E 0) (E n.succ) i j-B*wedge (E (next n).succ) (E (next (next n)).succ) i j at curl
  have cr : crossProduct3 (fun l => rateForm a l x i) (fun l => rateForm a l x j) n=
      C (next n)*C (next (next n))*wedge (E (next n).succ) (E (next (next n)).succ) i j := by
    fin_cases n <;> simp [crossProduct3,rateForm,C,r,E,next,wedge] <;> ring
  have ang := angular_rate_relation ha hx n
  change -(C n)*B+2*C (next n)*C (next (next n))=V at ang
  rw [cr]
  unfold exterior at curl ⊢
  simp only [d]
  change _=V*(wedge (E 0) (E n.succ) i j+wedge (E (next n).succ) (E (next (next n)).succ) i j)
  unfold wedge at curl ⊢
  linear_combination (norm := ring_nf) C n*curl+
    (E (next n).succ i*E (next (next n)).succ j-E (next n).succ j*E (next (next n)).succ i)*ang

theorem curvature_form_matrix {a : ℝ} {x : Space4} (ha : 0<a) (hr : a<x 0) (i j : Fin 4) :
    connectionCurvatureMatrix (quaternionConnection (rateForm a)) x i j=
      quaternionMatrix (fun n => eigenvalue a n (x 0)*positiveTwo a x n i j) := by
  rw [quaternion_curvature]
  exact congrArg quaternionMatrix (funext fun n => rate_curvature ha hr n i j)

end Ricci5.EguchiHanson.AngularForms
