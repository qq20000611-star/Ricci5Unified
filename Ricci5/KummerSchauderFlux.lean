import Ricci5.KummerSchauderAverages

/-! The differentiated radial mean for Δu = div F. All derivatives of F
are transferred onto a fixed compact kernel before taking an estimate. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric Function
namespace Ricci5.Kummer.Schauder

theorem Field.pointwise_ext {f g : Field} (h : ∀ x, f x=g x) : f=g := by
  cases f; cases g; congr; exact funext h

theorem Field.swap (f : Field) (i j : I) : (f.d i).d j=(f.d j).d i :=
  Field.pointwise_ext (f.d_comm i j)

private theorem partial_sum (f : I → Field) (j : I) (x : E) :
    LocalMetric.partialDeriv (fun y => ∑ i, f i y) j x=∑ i, (f i).d j x := by
  rw [LocalMetric.partialDeriv,fderiv_fun_sum (fun i _ => (f i).diff x)]
  simp only [ContinuousLinearMap.sum_apply]; rfl

def PoissonDiv (u : Field) (F : I → Field) : Prop :=
  ∀ x, ∑ i, ((u.d i).d i) x=∑ i, (F i).d i x

theorem PoissonDiv.partial {u : Field} {F : I → Field} (h : PoissonDiv u F) (j : I) :
    PoissonDiv (u.d j) (fun i => (F i).d j) := by
  have he := funext h
  intro x
  have p := congrArg (fun f : E → ℝ => LocalMetric.partialDeriv f j x) he
  change LocalMetric.partialDeriv (fun y => ∑ i, ((u.d i).d i) y) j x=
    LocalMetric.partialDeriv (fun y => ∑ i, (F i).d i y) j x at p
  rw [partial_sum,partial_sum] at p
  calc
    _ = ∑ i, (((u.d i).d i).d j) x := by
      apply Finset.sum_congr rfl
      intro i _
      rw [u.swap j i,(u.d i).swap j i]
    _ = _ := p.trans (Finset.sum_congr rfl fun i _ => congrArg (fun z : Field => z x) ((F i).swap i j))

theorem PoissonDiv.jet {u : Field} {F : I → Field} (h : PoissonDiv u F) (l : List I) :
    PoissonDiv (u.jet l) (fun i => (F i).jet l) := by
  induction l with
  | nil => exact h
  | cons i l ih => exact ih.partial i

private theorem avg_sum (k : Kernel) (f : I → Field) (x : E) (t : ℝ) :
    avg k (fun z => ∑ i, f i z) x t=∑ i, avg k (f i) x t := by
  simp only [avg,Finset.mul_sum]
  exact integral_finset_sum _ (fun i _ => avg_integrable k (f i) x t)

theorem spatial_mean (k : Kernel) (f : Field) (x v : E) (t s : ℝ) :
    HasDerivAt (fun z : ℝ => avg k f (x+z • v) t) (∑ i, v i*avg k (f.d i) (x+s • v) t) s := by
  have h := moving_mean k f (P:=fun y => x+t • y) (V:=fun _ => v)
    (continuous_const.fun_add (continuous_id.const_smul t)) continuous_const s
  have H : (∫ y : E, k y*(fderiv ℝ f (x+t • y+s • v) v))=∑ i, v i*avg k (f.d i) (x+s • v) t := by
    simp only [directional,Finset.mul_sum,add_right_comm x (t • _) (s • v),mul_left_comm (k _) (v _)]
    rw [integral_finset_sum _ (fun i _ => (avg_integrable k (f.d i) (x+s • v) t).const_mul (v i))]
    simp only [integral_const_mul,avg]
  rw [H] at h
  simpa only [avg,add_right_comm x (_ • v) (t • _)] using h

theorem scale_mean (g : Field) (x : E) (t : ℝ) :
    HasDerivAt (avg eta g x) (t*∑ i, avg psi ((g.d i).d i) x t) t := by
  have h := moving_mean eta g (P:=fun _ => x) (V:=id) continuous_const continuous_id t
  have e (y : E) : eta y*fderiv ℝ g (x+t • y) y=∑ i, -(psi.d i y*g.d i (x+t • y)) := by
    simp only [directional,Finset.mul_sum,d_psi,neg_mul,neg_neg]; exact Finset.sum_congr rfl fun i _ => by ring
  have he : (∫ y : E, eta y*fderiv ℝ g (x+t • y) y)=t*∑ i, avg psi ((g.d i).d i) x t := by
    simp_rw [e]
    have hn (i : I) : Integrable (fun y => -(psi.d i y*g.d i (x+t • y))) := (avg_integrable (psi.d i) (g.d i) x t).neg
    rw [integral_finset_sum _ (fun i _ => hn i),Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [integral_neg]; exact (ibp psi (g.d i) x t i).symm
  exact he ▸ h

def kernelSize (l : List I) : ℝ := ∑ i : I, size (psi.jet (i::l).reverse)
theorem kernelSize_nonneg (l : List I) : 0≤kernelSize l := Finset.sum_nonneg fun _ _ => size_nonneg _

def flux (F : I → Field) (l : List I) (x : E) (t : ℝ) :=
  (t*(-1/t)^(l.length+1)) * ∑ i : I, avg (psi.jet (i::l).reverse) (F i) x t

theorem scale_flux {u : Field} {F : I → Field} (h : PoissonDiv u F) (l : List I) (x : E) {t : ℝ} (ht : 0<t) :
    HasDerivAt (avg eta (u.jet l) x) (flux F l x t) t := by
  have he : (∑ i, avg psi (((u.jet l).d i).d i) x t)=∑ i, avg psi (((F i).jet l).d i) x t := by
    rw [←avg_sum,←avg_sum]
    exact congrArg (fun f : E → ℝ => avg psi f x t) (funext (h.jet l))
  have hmean := scale_mean (u.jet l) x t
  rw [he] at hmean
  convert hmean using 1
  unfold flux
  rw [mul_assoc,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact (avg_jet psi (F i) x ht.ne' (i::l)).symm

theorem flux_bound (F : I → Field) (l : List I) (x : E) {t M : ℝ} (ht : 0<t)
    (hM : ∀ i y, ‖y‖≤2 → |F i (x+t • y)-F i x|≤M) :
    |flux F l x t|≤t*(1/t)^(l.length+1)*(kernelSize l*M) := by
  have H (i : I) : |avg (psi.jet (i::l).reverse) (F i) x t|≤size (psi.jet (i::l).reverse)*M := by
    rw [avg_cancel _ (jet_integral_zero _ (by simp)) (F i)]
    exact avg_bound _ ((F i).smooth.continuous.sub continuous_const) (hM i)
  rw [flux,abs_mul,abs_mul,abs_of_pos ht,abs_pow,abs_div,abs_neg,abs_one,abs_of_pos ht]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [kernelSize,Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => H i)

end Ricci5.Kummer.Schauder
