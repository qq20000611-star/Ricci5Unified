import Ricci5.KummerOrbitModeDualEnergy

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 500000
local instance instModeTripleRateTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {P : BackgroundScale} {R m D B : ℝ} {s : Labels → ModeSlice P R} {S : Set Labels}

def ModeSlice.onSite (z : ModeSite) (w : ModeSlice P R) : ChartTriple :=
  z.triple w.M w.A w.seq 0

/-- The witnessing chart may depend on both the parameter and the point. -/
def SiteRate (F : ModeSite → ModeSlice P R → ChartTriple) (s : Labels → ModeSlice P R) (S : Set Labels) (m D B : ℝ) : Prop :=
  ∀ u ∈ S, ∀ y : Resolved, ∃ z : ScaleChart m D, z.a = R^8 ∧ z.M.atlas = P ∧ z.y = y ∧
    let f := fun w => F z.site (s w)
    DifferentiableAt ℝ f u ∧ ∀ v : Labels, ‖v‖ ≤ 1 → ‖fderiv ℝ f u v‖ ≤ B

def ModeTripleRate (s : Labels → ModeSlice P R) (S : Set Labels) (m D B : ℝ) : Prop :=
  SiteRate ModeSlice.onSite s S m D B

def DualSiteBound (m D G : ℝ) : Prop :=
  ∀ {P R} (t : ModeSlice P R), t.inBand m D →
    ∀ z : ScaleChart m D, z.a = R^8 → z.M.atlas = P → ∀ V : Resolved → Two,
      ‖z.site.read t.M V 0‖ ≤ Real.sqrt (G * t.energy V z.y)

def SiteEvaluation (F : ModeSite → ModeSlice P R → ChartTriple)
    (Y : ModeSlice P R → Fin 3 → Resolved → Two) (m D : ℝ) : Prop :=
  ∀ (w t : ModeSlice P R) (z : ScaleChart m D), z.M.atlas = P →
    ∀ j (V : Resolved → Two), t.M.modePairing (Y w j) V z.y =
      axisCross (F z.site w j) (z.site.read t.M V 0) / (2 * Complex.normSq z.i.areaCoefficient)

variable {F : ModeSite → ModeSlice P R → ChartTriple}
  {Y : ModeSlice P R → Fin 3 → Resolved → Two}

theorem SiteRate.test_deriv (h : SiteRate F s S m D B)
    (ev : SiteEvaluation F Y m D)
    {G : ℝ} (g : DualSiteBound m D G) (bp : 0 ≤ B) (t : ModeSlice P R) (ht : t.inBand m D)
    {u : Labels} (hu : u ∈ S) (y : Resolved) (j : Fin 3) (V : Resolved → Two) :
    let f := fun w => t.M.modePairing (Y (s w) j) V y
    DifferentiableAt ℝ f u ∧
      ‖fderiv ℝ f u‖ ≤ 2 * bilinearSize axisCross * B * Real.sqrt (G * t.energy V y) := by
  obtain ⟨z,ha,hm,rfl,df,bd⟩ := h u hu y
  intro f
  let X := fun w => F z.site (s w)
  let W := z.site.read t.M V 0
  let d := 2 * Complex.normSq z.i.areaCoefficient
  let πj := (ContinuousLinearMap.proj j : ChartTriple →L[ℝ] Two)
  let L := d⁻¹ • ((crossFunctional W).comp πj)
  have e : f = L ∘ X := by
    funext w
    change t.M.modePairing (Y (s w) j) V z.y = d⁻¹ * crossFunctional W (X w j)
    rw [ev (s w) t z hm j V,axisCross_apply,crossFunctional_apply,div_eq_inv_mul]
  rw [e]
  have hd := L.hasFDerivAt.comp u df.hasFDerivAt
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.fderiv]
  have cp := bilinearSize_nonneg axisCross
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let U := fderiv ℝ X u v j
  have ub : ‖U‖ ≤ B := (norm_le_pi_norm (fderiv ℝ X u v) j).trans (bd v hv.le)
  have yb : ‖W‖ ≤ Real.sqrt (G * t.energy V z.y) := g t ht z ha hm V
  have low : 1/4 ≤ Complex.normSq z.i.areaCoefficient := z.site.area_bounds.1
  have dp : 0 < d := by unfold d; linarith
  have di : d⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ dp).mpr (by unfold d; linarith)
  change ‖d⁻¹ * crossFunctional W U‖ ≤ _
  rw [crossFunctional_apply,←axisCross_apply,norm_mul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr dp)]
  apply (mul_le_mul di (bilinearSize_bound axisCross U W) (norm_nonneg _) (by norm_num)).trans
  calc
    _ ≤ 2 * (bilinearSize axisCross * B * Real.sqrt (G * t.energy V z.y)) := by gcongr
    _ = _ := by ring


theorem SiteRate.test_bound (h : SiteRate F s S m D B)
    (ev : SiteEvaluation F Y m D)
    {G : ℝ} (gp : 0 < G) (g : DualSiteBound m D G) (bp : 0 ≤ B) (cv : Convex ℝ S)
    {u v : Labels} (hu : u ∈ S) (hv : v ∈ S) (ht : (s v).inBand m D)
    {a L : ℝ} (scale : ‖a • (u-v)‖ ≤ L) (y : Resolved) (j : Fin 3) (V : Resolved → Two) :
    ((s v).M.modePairing (a • (Y (s u) j - Y (s v) j)) V y)^2 ≤
      (2 * bilinearSize axisCross * B * L)^2 * G * (s v).energy V y := by
  let t := s v
  let f := fun w => t.M.modePairing (Y (s w) j) V y
  let C := 2 * bilinearSize axisCross * B
  have cp : 0 ≤ C := by have := bilinearSize_nonneg axisCross; unfold C; positivity
  have e := cv.norm_image_sub_le_of_norm_fderiv_le (𝕜:=ℝ) (f:=f)
    (fun w hw => (h.test_deriv ev g bp t ht hw y j V).1)
    (fun w hw => (h.test_deriv ev g bp t ht hw y j V).2) hv hu
  have ep := t.energy_nonneg V y
  have w : |a * (f u - f v)| ≤ C * L * Real.sqrt (G * t.energy V y) := by
    rw [abs_mul,←Real.norm_eq_abs (f u - f v)]
    apply (mul_le_mul_of_nonneg_left e (abs_nonneg a)).trans
    rw [norm_smul,Real.norm_eq_abs] at scale
    exact le_trans (le_of_eq (show _ = C * (|a| * ‖u-v‖) * Real.sqrt (G * t.energy V y) by
      unfold C; ring)) (by gcongr)
  have k := pow_le_pow_left₀ (abs_nonneg _) w 2
  rw [sq_abs,mul_pow (C*L),Real.sq_sqrt (by positivity),←mul_assoc] at k
  rw [modePairing,Pi.smul_apply,Pi.sub_apply,framePair_smul,framePair_sub]
  exact k

theorem ModeTripleRate.test_deriv (h : ModeTripleRate s S m D B)
    {G : ℝ} (g : DualSiteBound m D G) (bp : 0 ≤ B) (t : ModeSlice P R) (ht : t.inBand m D)
    {u : Labels} (hu : u ∈ S) (y : Resolved) (j : Fin 3) (V : Resolved → Two) :
    let f := fun w => t.M.modePairing ((s w).triple j) V y
    DifferentiableAt ℝ f u ∧
      ‖fderiv ℝ f u‖ ≤ 2 * bilinearSize axisCross * B * Real.sqrt (G * t.energy V y) := by
  exact SiteRate.test_deriv (F:=ModeSlice.onSite) (Y:=ModeSlice.triple) h
    (fun w t z hm j V => w.test_chart t z hm j V) g bp t ht hu y j V

theorem ModeTripleRate.test_bound (h : ModeTripleRate s S m D B)
    {G : ℝ} (gp : 0 < G) (g : DualSiteBound m D G) (bp : 0 ≤ B) (cv : Convex ℝ S)
    {u v : Labels} (hu : u ∈ S) (hv : v ∈ S) (ht : (s v).inBand m D)
    {a L : ℝ} (scale : ‖a • (u-v)‖ ≤ L) (y : Resolved) (j : Fin 3) (V : Resolved → Two) :
    ((s v).M.modePairing (a • ((s u).triple j - (s v).triple j)) V y)^2 ≤
      (2 * bilinearSize axisCross * B * L)^2 * G * (s v).energy V y := by
  exact SiteRate.test_bound (F:=ModeSlice.onSite) (Y:=ModeSlice.triple) h
    (fun w t z hm j V => w.test_chart t z hm j V) gp g bp cv hu hv ht scale y j V

theorem ModeTripleRate.cost (h : ModeTripleRate s S m D B)
    {G : ℝ} (gp : 0 < G) (g : DualSiteBound m D G) (bp : 0 ≤ B) (cv : Convex ℝ S)
    {u v : Labels} (hu : u ∈ S) (hv : v ∈ S) (ht : (s v).inBand m D)
    {a L : ℝ} (scale : ‖a • (u-v)‖ ≤ L) (y : Resolved) :
    (s u).tripleCost (s v) a y ≤ 3 * ((2 * bilinearSize axisCross * B * L)^2 * G) := by
  let W := (2 * bilinearSize axisCross * B * L)^2 * G
  have bd (j : Fin 3) : (s v).energy (a • ((s u).triple j - (s v).triple j)) y ≤ W := by
    rcases (s v).energy_dual (h.test_bound gp g bp cv hu hv ht scale y j) with z | z
    · exact z
    · rw [z]
      unfold W
      positivity
  simpa using! Finset.sum_le_sum (s:=Finset.univ) (fun j _ => bd j)

end Ricci5.Kummer.Forms.IndependentMarking
