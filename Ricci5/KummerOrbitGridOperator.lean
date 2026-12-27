import Ricci5.KummerOrbitGridHarmonic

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
local instance instGridOperatorTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {P : BackgroundScale} {R m D G : ℝ}
    {s : Labels → ModeSlice P R} {S : Set Labels} {B : ℕ → ℝ}

def SiteJetBound (F : ModeSite → ModeSlice P R → ChartTriple)
    (s : Labels → ModeSlice P R) (S : Set Labels) (m D : ℝ) (B : ℕ → ℝ) : Prop :=
  ∀ u ∈ S, ∀ y : Resolved, ∃ z : ScaleChart m D, z.a = R^8 ∧ z.M.atlas = P ∧ z.y = y ∧
    let f := fun w => F z.site (s w)
    (∀ᶠ a in 𝓝 u, ContDiffAt ℝ ∞ f a) ∧
      ∀ n, ∀ l, ShortLabels l → l.length ≤ n → ‖labelJet l f u‖ ≤ B n

theorem SiteJetBound.test_jet
    {F : ModeSite → ModeSlice P R → ChartTriple}
    {Y : ModeSlice P R → Fin 3 → Resolved → Two}
    (h : SiteJetBound F s S m D B) (ev : SiteEvaluation F Y m D)
    (g : DualSiteBound m D G) (bp : ∀ n, 0 ≤ B n)
    (t : ModeSlice P R) (ht : t.inBand m D) {u : Labels} (hu : u ∈ S)
    (y : Resolved) (j : Fin 3) (V : Resolved → Two) :
    let f := fun w => t.M.modePairing (Y (s w) j) V y
    ContDiffAt ℝ ∞ f u ∧ ∀ n, ∀ l, ShortLabels l → l.length ≤ n →
      ‖labelJet l f u‖ ≤ 2 * bilinearSize axisCross * B n * Real.sqrt (G * t.energy V y) := by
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
  refine ⟨L.contDiff.contDiffAt.comp _ df.self_of_nhds,?_⟩
  intro n l sh len
  have cp := bilinearSize_nonneg axisCross
  let U := labelJet l X u j
  have ub : ‖U‖ ≤ B n := (norm_le_pi_norm (labelJet l X u) j).trans (bd n l sh len)
  have yb : ‖W‖ ≤ Real.sqrt (G * t.energy V z.y) := g t ht z ha hm V
  have low : 1/4 ≤ Complex.normSq z.i.areaCoefficient := z.site.area_bounds.1
  have dp : 0 < d := by unfold d; linarith
  have di : d⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ dp).mpr (by unfold d; linarith)
  rw [(labelJet_linear l L df).self_of_nhds]
  change ‖d⁻¹ * crossFunctional W U‖ ≤ _
  rw [crossFunctional_apply,←axisCross_apply,norm_mul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr dp)]
  apply (mul_le_mul di (bilinearSize_bound axisCross U W) (norm_nonneg _) (by norm_num)).trans
  calc
    _ ≤ 2 * (bilinearSize axisCross * B n * Real.sqrt (G * t.energy V z.y)) := by
      have := bp n
      gcongr
    _ = _ := by ring



def gridRowRate (B : ℕ → ℝ) (G : ℝ) (n : ℕ) :=
  3 * (2 * bilinearSize axisCross * B n)^2 * G

theorem SiteJetBound.test_mass
    {F : ModeSite → ModeSlice P R → ChartTriple}
    {Y : ModeSlice P R → Fin 3 → Resolved → Two} {A : Labels → GridRowMap}
    (h : SiteJetBound F s S m D B) (ev : SiteEvaluation F Y m D)
    (eq : ∀ x (t : ModeSlice P R) V y j, t.M.modePairing (Y (s x) j) V y = A x V y j)
    (op : IsOpen S) (cv : Convex ℝ S) (bp : ∀ n, 0 ≤ B n) (gp : 0 < G)
    (g : DualSiteBound m D G) (band : ∀ v ∈ S, (s v).inBand m D)
    {n : ℕ} {l : List ModeIncrement} (len : l.length ≤ n) {u} (grid : ModeGrid S l u)
    {v} (hv : v ∈ S) {V H} (mass : ModeEnergyBound (s v) V H) :
    ModeRowMass (modeDelta l A u V) (gridRowRate B G n * H) := by
  let t := s v
  have rp : 0 ≤ gridRowRate B G n := by unfold gridRowRate; positivity
  refine ⟨_,mass.1.const_mul (gridRowRate B G n),?_,?_⟩
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left mass.2 rp
  refine Eventually.of_forall fun y => ?_
  have ep := t.energy_nonneg V y
  let M := 2 * bilinearSize axisCross * B n * Real.sqrt (G * t.energy V y)
  have mp : 0 ≤ M := by
    have := bilinearSize_nonneg axisCross
    have := bp n
    unfold M
    positivity
  have b (j : Fin 3) :
      |modeDelta l A u V y j| ≤ M := by
    let L : ((Resolved → Two) →ₗ[ℝ] (Resolved → Period)) →ₗ[ℝ] ℝ :=
      { toFun := fun A => A V y j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let f := fun w => t.M.modePairing (Y (s w) j) V y
    have e : f = L ∘ A := funext fun x => eq x t V y j
    have k (a) (ha : a ∈ S) := h.test_jet ev g bp t (band v hv) ha y j V
    have d : ContDiffOn ℝ ∞ f S := fun a ha => (k a ha).1.contDiffWithinAt
    have z := modeDelta_bound op cv d mp grid (fun a ha p sh le =>
      (k a ha).2 n p sh (le.le.trans len))
    rw [e,modeDelta_linear,Real.norm_eq_abs] at z
    exact z
  apply (rowSquare_le b).trans_eq
  change 3 * M^2 = gridRowRate B G n * t.energy V y
  unfold M gridRowRate
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  ring

theorem SiteJetBound.operator (h : SiteJetBound ModeSlice.onSite s S m D B)
    (op : IsOpen S) (cv : Convex ℝ S) (bp : ∀ n, 0 ≤ B n) (gp : 0 < G)
    (g : DualSiteBound m D G) (band : ∀ v ∈ S, (s v).inBand m D) :
    GridOperatorBound s S (gridRowRate B G) := by
  intro n l _ len u grid v hv V H mass
  apply h.test_mass (Y:=ModeSlice.triple) (A:=fun x => (s x).rowMap)
    (fun w z q hm j V => w.test_chart z q hm j V) _ op cv bp gp g band len grid hv mass
  intro x t V y j
  change framePair (t.M.atlas.frame y) ((s x).triple j y) (V y) =
    framePair ((s x).M.atlas.frame y) (V y) ((s x).triple j y)
  rw [t.same_atlas (s x),framePair_swap]

end Ricci5.Kummer.Forms.IndependentMarking
