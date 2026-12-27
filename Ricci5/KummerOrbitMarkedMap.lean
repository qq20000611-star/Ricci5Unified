import Ricci5.KummerOrbitDefectOrders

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
local instance instMarkedMapTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {P : BackgroundScale} {R m D G : ℝ} {s : Labels → ModeSlice P R}
    {S : Set Labels} {B : ℕ → ℝ} {l : List ModeIncrement} {u : Labels}

theorem modeDelta_sub {E : Type} [AddCommGroup E] [Module ℝ E]
    (l : List ModeIncrement) (f g : Labels → E) :
    modeDelta l (f-g) = modeDelta l f - modeDelta l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons w l ih =>
    have e : w.diff (f-g) = w.diff f - w.diff g := by
      funext x
      simp only [ModeIncrement.diff,Pi.sub_apply,←smul_sub]
      congr 1
      abel
    rw [modeDelta,e,ih,modeDelta,modeDelta]

def ModeSlice.orbitMap (t : ModeSlice P R) : GridRowMap where
  toFun := t.orbitRows
  map_add' := by
    intro U V
    funext y j
    exact framePair_add _ _ _ _
  map_smul' := by
    intro c U
    funext y j
    exact framePair_smul _ _ _ _

def ModeSlice.markedMap (t : ModeSlice P R) : GridRowMap := t.rowMap - t.orbitMap

theorem SiteJetBound.undo_normal (h : SiteJetBound ModeSlice.normalOrbitSite s S m D B) :
    SiteJetBound ModeSlice.orbitSite s S m D (fun n => (R^8)^2 * B n) := by
  intro x hx y
  obtain ⟨z,a,b,c,sm,bd⟩ := h x hx y
  refine ⟨z,a,b,c,?_⟩
  let f := fun v => (s v).normalOrbitSite z.site
  let L := (R^8)^2 • ContinuousLinearMap.id ℝ ChartTriple
  have rp := (s x).pos
  have eq : (fun v => (s v).orbitSite z.site) = L ∘ f := by
    funext v
    exact (smul_inv_smul₀ (show (R^8)^2 ≠ 0 by positivity) ((s v).orbitSite z.site)).symm
  rw [eq]
  refine ⟨sm.mono fun v hv => L.contDiff.contDiffAt.comp v hv,?_⟩
  intro n l sh len
  rw [(labelJet_linear l L sm).self_of_nhds]
  change ‖(R^8)^2 • labelJet l f x‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (bd n l sh len) (sq_nonneg _)

def OrbitGridBound (s : Labels → ModeSlice P R) (S : Set Labels) (B : ℕ → ℝ) : Prop :=
  ∀ (n : ℕ) (l : List ModeIncrement), l.length ≤ n → ∀ u, ModeGrid S l u →
    ∀ v ∈ S, ∀ V H, ModeEnergyBound (s v) V H →
      ModeRowMass (modeDelta l (fun x => (s x).orbitMap) u V) (B n * H * (R^8)^4)

theorem SiteJetBound.orbit_grid (h : SiteJetBound ModeSlice.normalOrbitSite s S m D B)
    (op : IsOpen S) (cv : Convex ℝ S) (bp : ∀ n, 0 ≤ B n) (gp : 0 < G)
    (g : DualSiteBound m D G) (band : ∀ v ∈ S, (s v).inBand m D) :
    OrbitGridBound s S (gridRowRate B G) := by
  intro n l len u grid v hv V H mass
  have eq (x) (t : ModeSlice P R) (X : Resolved → Two) y j :
      t.M.modePairing ((s x).orbitForm j) X y = (s x).orbitMap X y j := by
    change framePair (t.M.atlas.frame y) ((s x).orbitForm j y) (X y) =
      framePair ((s x).M.atlas.frame y) (X y) ((s x).orbitForm j y)
    rw [t.same_atlas (s x),framePair_swap]
  exact (h.undo_normal.test_mass (A:=fun x => (s x).orbitMap) orbit_evaluation eq op cv
    (fun n => mul_nonneg (sq_nonneg _) (bp n)) gp g band len grid hv mass).mono
    (by unfold gridRowRate; exact le_of_eq (by ring))


def markedMapCost (B J : ℕ → ℝ) (n : ℕ) := 2*(B n + J n)

theorem OrbitGridBound.marked {J : ℕ → ℝ} (h : OrbitGridBound s S J)
    (op : GridOperatorBound s S B) (jp : ∀ n, 0 ≤ J n) (hr : R ≤ 1) :
    GridMapBound s S (fun x => (s x).markedMap) (markedMapCost B J) := by
  intro n r ne len x grid y hy V H bd
  have hp : 0 ≤ H :=
    (integral_nonneg (μ:=flatMeasure) (fun z => (s y).energy_nonneg V z)).trans bd.2
  have e := (op n r ne len x grid y hy V H bd).sub (h n r len x grid y hy V H bd)
  change ModeRowMass (modeDelta r ((fun a => (s a).rowMap) - (fun a => (s a).orbitMap)) x V) _
  rw [modeDelta_sub,Pi.sub_apply,LinearMap.sub_apply]
  apply e.mono
  have rp := (s y).pos
  have k := mul_le_of_le_one_right (mul_nonneg (jp n) hp)
    (pow_le_one₀ (pow_pos rp 8).le (pow_le_one₀ rp.le hr) (n:=4))
  unfold markedMapCost
  linarith

theorem ModeSlice.marked_coercive (t : ModeSlice P R) {V : Resolved → Two} {H : ℝ}
    (mem : V ∈ modeErrorSpan P R) (bd : ModeRowMass (t.markedMap V) H) :
    ModeEnergyBound t V (128/5*H) := by
  obtain ⟨f,i,a,g⟩ := bd
  have k := t.span_null mem mem
  have me := t.energy_measurable mem
  have d := (i.const_mul 128).sub (k.1.const_mul 8)
  have e : ∀ᵐ y ∂flatMeasure, 5 * t.energy V y ≤
      128 * f y - 8 * t.M.modePairing V V y := by
    filter_upwards [g] with y hy
    have ep := t.energy_nonneg V y
    have o : rowSquare (t.orbitRows V y) ≤ t.energy V y * (1/8)^2 := by
      apply (t.orbit_control V y).trans
      apply mul_le_mul_of_nonneg_left _ ep
      rw [←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) t.small 2
    have q := rowSquare_add (t.markedMap V y) (t.orbitRows V y)
    rw [show t.markedMap V y + t.orbitRows V y = t.rows V y from sub_add_cancel _ _] at q
    have b : 7 * t.energy V y + 8 * t.M.modePairing V V y ≤ 64 * rowSquare (t.rows V y) :=
      t.sol.form_coercive t.pos t.realises t.det t.normed t.small y (V y)
    linarith only [o,q,b,hy]
  have j : Integrable (fun y => 5 * t.energy V y) flatMeasure := by
    apply d.mono' (aestronglyMeasurable_const.mul me)
    filter_upwards [e] with y hy
    rw [Real.norm_eq_abs,Pi.mul_apply,abs_of_nonneg (mul_nonneg (by norm_num) (t.energy_nonneg V y))]
    exact hy
  have c := integral_mono_ae j d e
  rw [integral_sub' (i.const_mul 128) (k.1.const_mul 8)] at c
  simp only [integral_const_mul,k.2] at c
  exact ⟨by simpa [←mul_assoc] using j.const_mul (5:ℝ)⁻¹,by linarith only [c,a]⟩


def ModeSlice.momentRow (t : ModeSlice P R) (i : Tip) (_ : Resolved) :=
  t.M.seedMoment t.A t.seq i

theorem ModeSlice.marked_equation (t : ModeSlice P R) (i : Tip) :
    t.markedMap (t.error i) =ᵐ[flatMeasure]
      t.markedProjection i - (t.momentRow i - t.orbitMap (t.harmonic i)) := by
  filter_upwards [t.equation i,(t.data.full i).in_frame] with y eq hy
  have k : t.orbitRows (t.error i) y = t.orbitProjection i y - t.orbitMap (t.harmonic i) y := by
    funext j
    simp only [orbitRows,error,comparisonError,Pi.sub_apply,framePair_sub,orbitProjection,
      orbitMap,LinearMap.coe_mk,AddHom.coe_mk,harmonic,hy,orbitForm]
  change t.rows (t.error i) y - t.orbitRows (t.error i) y =
    t.markedProjection i y - (t.momentRow i y - t.orbitMap (t.harmonic i) y)
  change t.rows (t.error i) y = t.projection i y - t.momentRow i y at eq
  rw [eq,t.projection_split,k]
  abel

end Ricci5.Kummer.Forms.IndependentMarking
