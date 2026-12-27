import Ricci5.KummerConeRadialLaplacian
import Ricci5.KummerRadialProfile
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Compact radial averages in the four real coordinates of a Kummer chart.
The auxiliary kernel has derivative −yᵢη(y). This permits integration by
parts without differentiating the inhomogeneous term in the final estimate. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric Function
namespace Ricci5.Kummer.Schauder

abbrev E := Hopf.Source
abbrev I := Fin 4
structure Field where
  val : E → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) val

instance : CoeFun Field (fun _ => E → ℝ) := ⟨Field.val⟩

def Field.d (f : Field) (i : I) : Field where
  val := LocalMetric.partialDeriv f i
  smooth := ((f.smooth.fderiv_right (m:=((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const)

theorem Field.diff (f : Field) : Differentiable ℝ f := f.smooth.differentiable (by simp)
theorem Field.d_comm (f : Field) (i j : I) (x : E) : ((f.d i).d j) x=((f.d j).d i) x :=
  LocalMetric.partials_commute (f.smooth.contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))) j i

def Field.jet (f : Field) : List I → Field
  | [] => f
  | i::l => (f.jet l).d i

theorem Field.jet_append (f : Field) (k l : List I) : f.jet (k++l)=(f.jet l).jet k := by
  induction k with
  | nil => rfl
  | cons i k ih => exact congrArg (fun g : Field => g.d i) ih

theorem directional (f : Field) (x v : E) : fderiv ℝ f x v=∑ i, v i*f.d i x := by
  have hv : v=∑ i, v i • (Pi.single i (1:ℝ) : E) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply,smul_eq_mul]
  conv_lhs => rw [hv,map_sum]
  simp only [map_smul,smul_eq_mul]
  rfl

/-- The support radius is fixed in the rescaled coordinates. -/
structure Kernel extends Field where
  outside : ∀ y, 2<‖y‖ → val y=0

instance : CoeFun Kernel (fun _ => E → ℝ) := ⟨fun k => k.val⟩

theorem Kernel.compact (k : Kernel) : HasCompactSupport k :=
  HasCompactSupport.intro (isCompact_closedBall (0:E) 2) fun y hy =>
    k.outside y (lt_of_not_ge (fun h => hy (mem_closedBall_zero_iff.mpr h)))

def Kernel.d (k : Kernel) (i : I) : Kernel where
  toField := k.toField.d i
  outside y hy := by
    have he : k.val =ᶠ[𝓝 y] (fun _ => 0) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
      exact k.outside z hz
    change LocalMetric.partialDeriv k.val i y=0
    rw [LocalMetric.partial_germ_eq he,LocalMetric.partialDeriv_const]

def Kernel.jet (k : Kernel) : List I → Kernel
  | [] => k
  | i::l => (k.jet l).d i

theorem Kernel.jet_append (k : Kernel) (l s : List I) : k.jet (l++s)=(k.jet s).jet l := by
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg (fun g : Kernel => g.d i) ih

theorem radius_large {y : E} (h : 2<‖y‖) : 2≤Hopf.mass y := by
  by_contra! hc
  have hl : ‖y‖≤2 := (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤2)).mpr fun i => by
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> nlinarith [Hopf.component_le_mass y i,sq_nonneg (y i-1),sq_nonneg (y i+1)]
  exact h.not_ge hl

def eta : Kernel where
  val x := Radial.cutoff (Hopf.mass x)
  smooth := Radial.cutoff_smooth.comp FlatCone.mass_smooth
  outside _ hy := Radial.cutoff_outer (radius_large hy)

private def primitive (s : ℝ) := -(∫ t in (2:ℝ)..s, Radial.cutoff t)/2

private theorem primitive_derivative (s : ℝ) : HasDerivAt primitive (-Radial.cutoff s/2) s := by
  have hc := Radial.cutoff_smooth.continuous
  exact ((intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).neg).div_const _

private theorem primitive_smooth : ContDiff ℝ (⊤ : ℕ∞) primitive := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun s => (primitive_derivative s).differentiableAt,?_⟩
  rw [show deriv primitive=fun s => -Radial.cutoff s/2 from funext fun s => (primitive_derivative s).deriv]
  exact Radial.cutoff_smooth.neg.div_const _

def psi : Kernel where
  val x := primitive (Hopf.mass x)
  smooth := primitive_smooth.comp FlatCone.mass_smooth
  outside y hy := by
    have hh := radius_large hy
    have he : (∫ t in (2:ℝ)..Hopf.mass y, Radial.cutoff t)=∫ _ in (2:ℝ)..Hopf.mass y, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hh]
      exact fun t ht => Radial.cutoff_outer ht.1
    simp [primitive,he]

theorem d_psi (i : I) (y : E) : psi.d i y= -(y i*eta y) := by
  change fderiv ℝ (primitive ∘ Hopf.mass) y (Pi.single i 1)=_
  rw [((primitive_derivative _).hasFDerivAt.comp y (FlatCone.mass_smooth.differentiable (by simp) y).hasFDerivAt).fderiv]
  change LocalMetric.partialDeriv Hopf.mass i y*(-Radial.cutoff _/2)=_
  rw [FlatCone.partial_mass]
  change _= -(y i*Radial.cutoff (Hopf.mass y)); ring

def massEta : ℝ := ∫ y : E, eta y

theorem massEta_pos : 0<massEta := by
  apply eta.smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero eta.compact
    (fun y => Radial.cutoff_nonneg _) (x:=(0:E))
  change Radial.cutoff (Hopf.mass (0:E))≠0
  rw [show Hopf.mass (0:E)=0 by simp [Hopf.mass],Radial.cutoff_inner (by norm_num)]
  norm_num

end Ricci5.Kummer.Schauder
