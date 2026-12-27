import Ricci5.EguchiHansonOrthogonalTriple

/-! The adapted orthonormal coframe and the skew connection forms on the
regular Euler chart of the Eguchi--Hanson metric. -/
noncomputable section
open Set Function Matrix Filter Topology
namespace Ricci5.EguchiHanson.AngularForms
open LocalMetric PeriodForm

def discRoot (a r : ℝ) := Real.sqrt (r^4-a^4)
def radialLength (a r : ℝ) := r^2 / discRoot a r
def angularLength (a r : ℝ) (n : Fin 3) := if n=2 then discRoot a r/(2*r) else r/2
def radialRate (a r : ℝ) := discRoot a r/r^3
def middleRate (a r : ℝ) := 2*r/discRoot a r
def longRate (a r : ℝ) := middleRate a r-radialRate a r

def adaptedForm (a : ℝ) (x : Space4) (k : Fin 4) : Space4 :=
  Fin.cases (fun j => radialLength a (x 0)*dx 0 j) (fun n j => angularLength a (x 0) n*link x n j) k

theorem adaptedForm_zero (a : ℝ) (x : Space4) (j : Fin 4) :
    adaptedForm a x 0 j=radialLength a (x 0)*dx 0 j := rfl

theorem adaptedForm_succ (a : ℝ) (x : Space4) (n : Fin 3) (j : Fin 4) :
    adaptedForm a x n.succ j=angularLength a (x 0) n*link x n j := rfl

theorem disc_pos {a r : ℝ} (ha : 0<a) (hr : a<r) : 0<discRoot a r :=
  Real.sqrt_pos.mpr (sub_pos.mpr (pow_lt_pow_left₀ hr ha.le (by decide)))

theorem disc_deriv {a r : ℝ} (ha : 0<a) (hr : a<r) :
    HasDerivAt (discRoot a) (2*r^3/discRoot a r) r := by
  have h := ((((hasDerivAt_id r).pow 4).sub_const (a^4)).sqrt
    (sub_pos.mpr (pow_lt_pow_left₀ hr ha.le (by decide))).ne')
  convert h using 1
  · rfl
  · simp only [discRoot,Pi.pow_apply,id_eq]
    norm_num
    ring

private theorem angular_deriv {a r : ℝ} (ha : 0<a) (hr : a<r) (n : Fin 3) :
    HasDerivAt (fun t => angularLength a t n)
      ((if n=2 then longRate a r else radialRate a r)*radialLength a r*angularLength a r n) r := by
  have hn := (ha.trans hr).ne'
  have hd := (disc_pos ha hr).ne'
  by_cases en : n=2
  · have h := (disc_deriv ha hr).div ((hasDerivAt_id r).const_mul 2) (mul_ne_zero (by norm_num) hn)
    simp only [angularLength,en,if_true]
    change HasDerivAt (discRoot a / fun y => 2*id y) _ r
    convert h using 1
    dsimp [radialRate,middleRate,longRate,radialLength]
    field_simp [hd,hn] <;> ring
  · convert ((hasDerivAt_id r).div_const 2) using 1 <;>
      simp [angularLength,en,radialRate,radialLength] <;> field_simp [hd,hn] <;> ring

theorem adapted_differentiable {a : ℝ} {x : Space4} (ha : 0<a) (hr : a<x 0) (k j : Fin 4) :
    DifferentiableAt ℝ (fun y => adaptedForm a y k j) x := by
  refine Fin.cases ?_ (fun n => ?_) k
  · have d := ((hasDerivAt_id (x 0)).pow 2).div (disc_deriv ha hr) (disc_pos ha hr).ne'
    exact ((d.comp_hasFDerivAt x (hasFDerivAt_apply (𝕜:=ℝ) 0 x)).mul_const (dx 0 j)).differentiableAt
  · exact (((angular_deriv ha hr n).comp_hasFDerivAt x (hasFDerivAt_apply (𝕜:=ℝ) 0 x)).mul
      ((link_smooth n j).differentiable (by simp) x).hasFDerivAt).differentiableAt

theorem radial_exterior {a : ℝ} {x : Space4} (ha : 0<a) (hr : a<x 0) (i j : Fin 4) :
    exterior (fun y => adaptedForm a y 0) x i j=0 := by
  have d := (((hasDerivAt_id (x 0)).pow 2).div (disc_deriv ha hr) (disc_pos ha hr).ne').comp_hasFDerivAt x
    (hasFDerivAt_apply (𝕜:=ℝ) 0 x)
  unfold exterior partialDeriv
  rw [show fderiv ℝ (fun y => adaptedForm a y 0 j) x=_ from (d.mul_const (dx 0 j)).fderiv,
    show fderiv ℝ (fun y => adaptedForm a y 0 i) x=_ from (d.mul_const (dx 0 i)).fderiv]
  simp [dx,mul_comm,mul_left_comm,mul_assoc]

theorem angular_exterior {a : ℝ} {x : Space4} (ha : 0<a) (hr : a<x 0) (n : Fin 3) (i j : Fin 4) :
    exterior (fun y => adaptedForm a y n.succ) x i j=
      (if n=2 then longRate a (x 0) else radialRate a (x 0))*
        wedge (adaptedForm a x 0) (adaptedForm a x n.succ) i j-
      (if n=2 then 2*radialRate a (x 0) else middleRate a (x 0))*
        wedge (adaptedForm a x (next n).succ) (adaptedForm a x (next (next n)).succ) i j := by
  let L := angularLength a (x 0)
  let R := radialLength a (x 0)
  let c := if n=2 then longRate a (x 0) else radialRate a (x 0)
  let b := if n=2 then 2*radialRate a (x 0) else middleRate a (x 0)
  have sizes : b*L (next n)*L (next (next n))=L n := by
    have hn := (ha.trans hr).ne'
    have hd := (disc_pos ha hr).ne'
    fin_cases n <;> simp [b,L,next,angularLength,middleRate,radialRate] <;> field_simp [hn,hd] <;> ring
  have diff (k l : Fin 4) : partialDeriv (fun y => adaptedForm a y n.succ l) k x=
      (c*R*L n)*dx 0 k*link x n l+L n*partialDeriv (fun y => link y n l) k x := by
    have d := ((angular_deriv ha hr n).comp_hasFDerivAt x (hasFDerivAt_apply (𝕜:=ℝ) 0 x)).mul
      ((link_smooth n l).differentiable (by simp) x).hasFDerivAt
    unfold partialDeriv
    rw [show fderiv ℝ (fun y => adaptedForm a y n.succ l) x=_ from d.fderiv]
    by_cases en : n=2 <;> simp [en,c,R,L,dx,mul_comm,mul_left_comm,mul_assoc] <;> ring
  have mc := maurer_cartan x n i j
  unfold exterior at mc ⊢
  rw [diff,diff]
  change _=c*wedge _ _ i j-b*wedge _ _ i j
  unfold wedge at mc ⊢
  simp only [adaptedForm_zero,adaptedForm_succ]
  change _=c*(R*dx 0 i*(L n*link x n j)-R*dx 0 j*(L n*link x n i))-
    b*(L (next n)*link x (next n) i*(L (next (next n))*link x (next (next n)) j)-
       L (next n)*link x (next n) j*(L (next (next n))*link x (next (next n)) i))
  linear_combination (norm := ring_nf) L n*mc+
    (link x (next n) i*link x (next (next n)) j-link x (next n) j*link x (next (next n)) i)*sizes

def connectionForms (a : ℝ) (x : Space4) (k l : Fin 4) : Space4 := fun i =>
  let u := radialRate a (x 0)*adaptedForm a x 1 i
  let v := radialRate a (x 0)*adaptedForm a x 2 i
  let w := longRate a (x 0)*adaptedForm a x 3 i
  ![![0,-u,-v,-w],![u,0,-w,v],![v,w,0,-u],![w,-v,u,0]] k l

theorem connection_skew (a : ℝ) (x : Space4) (k l i : Fin 4) :
    connectionForms a x k l i= -connectionForms a x l k i := by
  fin_cases k <;> fin_cases l <;> simp [connectionForms]

/-- The torsion of the skew connection vanishes in all four directions. -/
theorem cartan_equation {a : ℝ} {x : Space4} (ha : 0<a) (hr : a<x 0) (k i j : Fin 4) :
    exterior (fun y => adaptedForm a y k) x i j+
      ∑ l, wedge (connectionForms a x k l) (adaptedForm a x l) i j=0 := by
  refine Fin.cases ?_ (fun n => ?_) k
  · rw [radial_exterior ha hr]
    simp [Fin.sum_univ_four,wedge,connectionForms]; ring
  · rw [angular_exterior ha hr]
    fin_cases n <;> simp [next,Fin.sum_univ_four,wedge,connectionForms,longRate,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] <;> ring

end Ricci5.EguchiHanson.AngularForms
