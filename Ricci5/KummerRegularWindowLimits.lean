import Ricci5.KummerRegularWindowEstimates
import Ricci5.KummerMarkedFieldLimits

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Compactness of the regular torus coefficients from physical residuals.
Directions are measured in the actual real translation coordinates. -/
noncomputable section
open Set Filter Topology Metric Function
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight Schauder ChartCompactness

def extendRegular (w : RegularLift → C2) (t : Torus) : C2 :=
  if ht : t∉range halfPeriod then w ⟨t,ht⟩ else 0

theorem extendRegular_at (w : RegularLift → C2) {t : Torus} (ht : t∉range halfPeriod) :
    extendRegular w t=w ⟨t,ht⟩ := dif_pos ht

/-- Real coordinate coefficients of a field pulled back by a translation
window. The signs of the two imaginary components agree with the Hodge rows. -/
def torusVector (t : Torus) (w : Torus → C2) (x : E) : E :=
  coneComponent (w (torusPoint t x))

def covectorOfComponents (v : E) : C2 := (⟨v 0,-v 1⟩,⟨v 2,-v 3⟩)

theorem covectorOfComponents_continuous : Continuous covectorOfComponents := by
  have value (i : Fin 4) : Continuous (fun v : E => v i) := continuous_apply i
  exact (Complex.equivRealProdCLM.symm.continuous.comp ((value 0).prodMk (value 1).neg)).prodMk
    (Complex.equivRealProdCLM.symm.continuous.comp ((value 2).prodMk (value 3).neg))

theorem covectorOfComponents_sub (a b : C2) : covectorOfComponents (coneComponent a-coneComponent b)=a-b := by
  apply Prod.ext <;> apply Complex.ext <;> simp [covectorOfComponents,coneComponent,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] <;> ring

theorem regular_equicontinuous {P : ℕ → BackgroundScale} {u : ℕ → OneForm} {δ M α : ℝ}
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0)) (hS : Tendsto (fun n => (P n).S) atTop (𝓝 0))
    (hb : ∀ n, Bounded (P n) δ M (u n)) (hα : 0<α) (hα' : α<1) (rows : PhysicalWindowRows P δ α u) :
    TailEquicontinuous (fun n (z : RegularLift) => torusCoeffs (u n) z.val) := by
  intro p ε he
  obtain ⟨r,A,hr,hA,dom,est⟩ := regular_window_derivative_bounds ha hS hb hα hα' rows p.property
  let B := 4*(A/r)
  have hB : 0≤B := by dsimp [B]; positivity
  obtain ⟨η,hη,small⟩ := Metric.continuous_iff.mp covectorOfComponents_continuous 0 ε he
  let d := min (min (1/4) (r/2)) (η/(B+1))
  have hd : 0<d := lt_min (lt_min (by norm_num) (half_pos hr)) (div_pos hη (by positivity))
  refine ⟨d/shapeBound,div_pos hd shape_pos,?_⟩
  filter_upwards [est] with n hn z hz
  let x := centered (z.val-p.val)
  have normdiv : ‖z.val-p.val‖<d/shapeBound := by simpa only [Subtype.dist_eq,dist_eq_norm] using hz
  have normlt := normdiv.trans_le (div_le_self hd.le shape_one)
  have near := (FlatHodge.norm_centered_le (z.val-p.val)).trans_lt
    ((lt_div_iff₀' shape_pos).mp normdiv)
  have quarter : ‖z.val-p.val‖≤1/4 := normlt.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have inside : x∈closedBall (0:E) (r/2) :=
    mem_closedBall_zero_iff.mpr (near.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have atZ : torusPoint p.val x=z.val := by
    rw [torusPoint,show wrap x=z.val-p.val from FlatHodge.wrap_centered_quarter quarter]; abel
  have parts (j : I) := windowReal_at_torusPoint p.val (u n) j x (dom x
    (closedBall_subset_closedBall (half_le_self hr.le) inside))
  have orig (j : I) := windowReal_at_torusPoint p.val (u n) j 0 (dom 0 (mem_closedBall_self hr.le))
  have unit : (fun j => windowReal p.val (u n) j x-windowReal p.val (u n) j 0) =
      coneComponent (torusCoeffs (u n) z.val)-coneComponent (torusCoeffs (u n) p.val) := by
    funext j
    rw [parts,orig,atZ,torusPoint_zero]; rfl
  have bound := cube_difference hr hA hn.1 hn.2 inside
  rw [unit] at bound
  have product : B*‖x‖<η := by
    have H : ‖x‖*(B+1)<η := (lt_div_iff₀ (show 0<B+1 by linarith)).mp
      (show ‖x‖<η/(B+1) from near.trans_le (min_le_right _ _))
    nlinarith [norm_nonneg x]
  have dec := small _ (show dist (coneComponent (torusCoeffs (u n) z.val)-
    coneComponent (torusCoeffs (u n) p.val)) 0<η by rw [dist_zero_right]; exact bound.trans_lt product)
  have dz : covectorOfComponents 0=0 := by simp [covectorOfComponents, Complex.ext_iff]
  rw [covectorOfComponents_sub,dz,dist_zero_right] at dec
  rw [dist_eq_norm]
  exact dec

/-- Pointwise convergence on the regular torus determines the C¹ jet at
every center. The subsequence used to identify that jet can depend on the center. -/
theorem regular_window_jet {P : ℕ → BackgroundScale} {u : ℕ → OneForm} {δ M α : ℝ}
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0)) (hS : Tendsto (fun n => (P n).S) atTop (𝓝 0))
    (hb : ∀ n, Bounded (P n) δ M (u n)) (hα : 0<α) (hα' : α<1) (rows : PhysicalWindowRows P δ α u)
    {w : Torus → C2} (hv : ∀ t, t∉range halfPeriod → Tendsto (fun n => torusCoeffs (u n) t) atTop (𝓝 (w t)))
    {t : Torus} (ht : t∉range halfPeriod) :
    ContDiffAt ℝ 1 (torusVector t w) 0 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ n, DifferentiableAt ℝ (vectorize (windowReal t (u (φ n)))) 0) ∧
      Tendsto (fun n => fderiv ℝ (vectorize (windowReal t (u (φ n)))) 0) atTop (𝓝 (fderiv ℝ (torusVector t w) 0)) := by
  obtain ⟨r,A,hr,hA,dom,est⟩ := regular_window_derivative_bounds ha hS hb hα hα' rows ht
  apply interior_jet_limit_on hr hα hA _ est
  intro x hx
  have hx' := dom x (closedBall_subset_closedBall (half_le_self hr.le) (ball_subset_closedBall hx))
  have pt := hv (torusPoint t x) (torusPoint_regular t hx')
  have cont : Continuous (fun v : C2 => coneComponent v) := by
    apply continuous_pi
    intro j
    fin_cases j <;> simp [coneComponent,Matrix.cons_val_two,Matrix.cons_val_three,
      Matrix.head_cons,Matrix.tail_cons] <;> fun_prop
  have lim := (cont.tendsto _).comp pt
  exact lim.congr (fun n => funext (fun j => (windowReal_at_torusPoint t (u n) j x hx').symm))

end Ricci5.Kummer.Concentration
