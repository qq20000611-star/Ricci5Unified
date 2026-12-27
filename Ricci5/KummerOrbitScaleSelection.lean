import Ricci5.KummerOrbitRowMass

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
local instance instScaleSelectionTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup


variable {M : Labels → IndependentMarking} {S : Set Labels} {m D : ℝ}

attribute [local instance] ScaleChart.inst

structure ScaleSelection (M : Labels → IndependentMarking) (S : Set Labels)
    {m D : ℝ} (Good : ScaleChart m D → Prop) where
  cover : InnerCover M S
  chart : Resolved → ScaleChart m D
  good : ∀ y, Good (chart y)
  eq : ∀ y, (chart y).site = cover.site y
  inner : ∀ y, (cover.site y).coord y ∈ ball (0:C2) (1/4)

theorem scale_selection (Good : ScaleChart m D → Prop)
    (sites : ∀ y, ∃ b : ScaleChart m D, b.y = y ∧ Good b ∧ CommonSite M S b.site) :
    Nonempty (ScaleSelection M S Good) := by
  classical
  choose f eq good act using sites
  let b := fun y => (f y).site
  let U := fun y => (b y).i.chart.source ∩ (b y).coord ⁻¹' ball 0 (1/8)
  have op (y) : IsOpen (U y) := (b y).i.chart.isOpen_inter_preimage
    (isOpen_ball.preimage (b y).back_continuous)
  have cov : (univ : Set Resolved) ⊆ ⋃ y, U y := by
    intro y _
    have e : (b y).point 0 = y := by
      change (f y).i.chart.symm (zoom (f y).o (f y).r (f y).t 0) = y
      simpa [zoom] using (f y).eq.trans (eq y)
    have h : (0:C2) ∈ modeBall := mem_ball_self (by norm_num)
    apply mem_iUnion.mpr
    refine ⟨y,?_⟩
    change y ∈ (b y).i.chart.source ∧ (b y).coord y ∈ ball (0:C2) (1/8)
    have source := ((b y).mem_region h).1
    have zero := (b y).coord_point h
    rw [e] at source zero
    exact ⟨source,by rw [zero];exact mem_ball_self (by norm_num)⟩
  obtain ⟨s,sub⟩ := isCompact_univ.elim_finite_subcover U op cov
  choose g hg mem using fun y => mem_iUnion₂.mp (sub (mem_univ y))
  let c : InnerCover M S :=
    ⟨s.image b,by
      intro t ht
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp ht
      exact act y,1/8,by constructor <;> norm_num,b ∘ g,
      fun y => Finset.mem_image_of_mem b (hg y),
      fun y => ⟨(mem y).1,ball_subset_ball (by norm_num : (1:ℝ)/8 ≤ 1/2) (mem y).2⟩,
      fun y => ball_subset_closedBall (mem y).2⟩
  exact ⟨⟨c,f ∘ g,fun y => good _,fun _ => rfl,
    fun y => ball_subset_ball (by norm_num : (1:ℝ)/8 ≤ 1/4) (mem y).2⟩⟩

def InnerCover.readField (c : InnerCover M S) (Y : ChartField) (y : Resolved) :=
  Y (c.site y) ((c.site y).coord y)

def InnerCover.readSource (c : InnerCover M S) (A : Labels → Mat)
    (T : CorrectionMap) (u : Labels) (Y : ChartField) (y : Resolved) :=
  siteSymbol M A T u (c.site y) ((c.site y).coord y) (c.readField Y y)

variable {Good : ScaleChart m D → Prop}

theorem ScaleSelection.control (hm : 0 < m) (D : ℝ) :
    ∃ G : ℝ, 0 < G ∧ ∀ {M : Labels → IndependentMarking} {S : Set Labels}
      {Good : ScaleChart m D → Prop} (c : ScaleSelection M S Good) {u : Labels},
      (∀ b, Good b → b.M = M u) →
      ∀ v, RowBounded (M u) v → ∀ y,
        ‖c.cover.readField (fun b => b.correction v) y‖^2 ≤ G*(M u).variationDensity v y := by
  obtain ⟨G,gp,bd⟩ := ScaleChart.variation_control hm D
  refine ⟨G,gp,?_⟩
  intro M S Good c u em v hv y
  have h := bd (c.chart y) v hv.frames _ (c.cover.reg y).2
  rw [c.eq,em _ (c.good y),(c.cover.site y).point_coord (c.cover.reg y)] at h
  exact h

end Ricci5.Kummer.Forms.IndependentMarking
