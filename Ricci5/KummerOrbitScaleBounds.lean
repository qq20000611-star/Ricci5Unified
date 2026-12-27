import Ricci5.KummerOrbitScaleMetricOrders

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
local instance instScaleBoundsTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {d D B ε : ℝ}

def WeightedSpatialOrders {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : C2 → E) (C : ℕ → ℝ) (a : ℝ) (y : Resolved) : Prop :=
  ∀ n : ℕ, ∀ x ∈ ball (0:C2) (1/4),
    let L := C n * a^(117/32:ℝ) / radiusAt a y^(5/4:ℝ)
    ‖iteratedFDeriv ℝ n f x‖ ≤ L ∧
    ∀ z ∈ ball (0:C2) (1/4), ∀ α ∈ Ioc (0:ℝ) 1,
      ‖iteratedFDeriv ℝ n f x - iteratedFDeriv ℝ n f z‖ ≤ L * dist x z ^ α

theorem ScalePatch.constants {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ScalePatch d D B ε → C2 → E}
    (h : ∀ n, WeightedInterior (fun z : ScalePatch d D B ε => z.b.weight) F (1/4) n) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧ ∀ z, WeightedSpatialOrders (F z) C z.b.a z.b.y := by
  choose C cp bd using h
  refine ⟨C,cp,?_⟩
  intro z n x hx L
  have e : L = C n * z.b.weight := by
    unfold L ScaleChart.weight physicalWeight errorSize
    rw [mul_div_assoc]
  rw [e]
  exact bd n z n le_rfl x hx

def ScaleComparison (M : IndependentMarking) (A : Mat) (seq : OrbitSeq)
    (a θ : ℝ) (C H : ℕ → ℝ) : Prop :=
  M.ScaleCover a θ fun y i o r t =>
    let U := M.approximateTriple A i o r t
    let V := fun x j => M.localTriple A seq i o r t j x
    WeightedSpatialOrders (V-U) C a y ∧ WeightedSpatialOrders (metricGap V U) H a y

theorem ScalePatch.spatial {C H : ℕ → ℝ} (z : ScalePatch d D B ε)
    (x : WeightedSpatialOrders z.X C z.b.a z.b.y) (g : WeightedSpatialOrders z.gap H z.b.a z.b.y) :
    let b := z.b
    let U := b.M.approximateTriple b.A b.i b.o b.r b.t
    let V := fun w j => b.M.localTriple b.A z.seq b.i b.o b.r b.t j w
    WeightedSpatialOrders (V-U) C b.a b.y ∧ WeightedSpatialOrders (metricGap V U) H b.a b.y := by
  intro b U V
  have e : V = U + z.X := by rfl
  rw [e,add_sub_cancel_left]
  exact ⟨x,g⟩

theorem scale_constants (hd : 0 < d) (hD : 0 < D) (B : ℝ) :
    ∃ ε : ℝ, ∃ C H : ℕ → ℝ, 0 < ε ∧ (∀ n, 0 ≤ C n) ∧ (∀ n, 0 ≤ H n) ∧
      ∀ z : ScalePatch d D B ε, WeightedSpatialOrders z.X C z.b.a z.b.y ∧
        WeightedSpatialOrders z.gap H z.b.a z.b.y := by
  obtain ⟨ε,ep,bd⟩ := scale_metric_orders hd hD B
  have b := bd (1/4) (by constructor <;> norm_num)
  obtain ⟨C,cp,x⟩ := ScalePatch.constants (fun n => (b n).1)
  obtain ⟨H,hp,g⟩ := ScalePatch.constants (fun n => (b n).2)
  exact ⟨ε,C,H,ep,cp,hp,fun z => ⟨x z,g z⟩⟩


theorem JointSmoothFamily.scale_comparison
    {M : Labels → IndependentMarking} {A : Labels → Mat} {P : BackgroundScale}
    {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple} {a θ r : ℝ}
    {K q E J : ℝ} {C H : ℕ → ℝ} {p : Labels} {s : Tip → Bool} {u : Labels}
    (smooth : JointSmoothFamily M A T r) (atlas : ∀ v, (M v).atlas = P)
    (hu : u ∈ ball (0:Labels) (r/2))
    (h : (M u).Realizes p s) (det : (M u).densityClose) (hn : A u * intersection p * (A u)ᵀ = 1)
    (ha : 0 < a) (ac : a ≤ coreRadius) (ad : a ≤ d)
    (strip : ∀ i, ((M u).tip i).scale.a ∈ Icc (d*a) (D*a))
    (bp : 0 ≤ B) (size : B * gain a ≤ ε)
    (sol : (M u).PointwiseSolution (A u) a K q E J (correctionOrbit T u))
    (sp : (M u).SpatialTriple (A u) a θ B (correctionOrbit T u))
    (all : ∀ z : ScalePatch d D B ε, WeightedSpatialOrders z.X C z.b.a z.b.y ∧
      WeightedSpatialOrders z.gap H z.b.a z.b.y) :
    (M u).ScaleComparison (A u) (correctionOrbit T u) a θ C H := by
  intro y
  obtain ⟨i,inst,o,l,t,eq,rp,tp,dom,geom,reg⟩ := sp y
  refine ⟨i,inst,o,l,t,eq,rp,tp,dom,geom,?_⟩
  let b : ScaleChart d D := ⟨M u,p,s,A u,h,det,hn,a,ha,strip,y,i,inst,o,l,t,eq,rp,tp,dom,by
    clear reg
    cases i with
    | cap => exact geom
    | window => exact ⟨geom.1,geom.2.2⟩⟩
  have act : ∀ v ∈ closedBall (0:Labels) r, b.site.active (M v) := by
    intro v _
    have inner : modeBall ⊆ (M u).zoomDomain i o l t := b.active
    change modeBall ⊆ (M v).zoomDomain i o l t
    unfold zoomDomain activeChart at inner ⊢
    rwa [atlas v,←atlas u]
  have sm (x) (hx : x ∈ modeBall) : ContDiffAt ℝ ∞ (b.site.correction (correctionOrbit T u)) x := by
    have c := (smooth b.site act).1.contDiffAt ((spatialDomain_open _).mem_nhds
      (show (u,x) ∈ spatialDomain (r/2) from ⟨hu,hx⟩))
    exact c.comp (f:=fun y => (u,y)) x (contDiffAt_const.prodMk contDiffAt_id)
  rw [tripleDifference_eq,mul_div_assoc] at reg
  have low : SpatialBound (b.site.correction (correctionOrbit T u)) (B*b.weight) := reg
  let z : ScalePatch d D B ε := ⟨b,correctionOrbit T u,⟨K,q,E,J,sol⟩,⟨ac,ad⟩,
    (mul_le_mul_of_nonneg_left b.weight_gain bp).trans size,sm,
    fun _ hx => low.four (mul_nonneg bp b.weight_pos.le) hx⟩
  exact z.spatial (all z).1 (all z).2

end Ricci5.Kummer.Forms.IndependentMarking
