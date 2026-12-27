import Ricci5.KummerOrbitEHTensor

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
local instance instEHCoverTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {c C ε : ℝ} {a : ModeConstants c C}

theorem EHChart.identification (i : EHChart a ε) {u} (hu : u ∈ a.ball) :
    let w := i.model u hu
    w.site = i.g.z.site ∧ w.FramedModel i.b ∧
    ∀ x ∈ modeBall, let y := modeContraction x
      i.formGap u x = i.g.z.a^2 • (w.coreForm i.b y - (i.g.mode i.b).omega u x) ∧
      i.tensorGap u x = i.g.z.a^2 •
        (tensorSlots (w.bare y,w.coreForm i.b y) - (i.g.mode i.b).tensor u x) := by
  obtain ⟨s,f,b,h⟩ := i.model_formula hu
  refine ⟨s,f,?_⟩
  intro x hx
  dsimp only
  rw [b,← h (modeContraction_self hx)]
  exact ⟨rfl,rfl⟩

theorem EHChart.width (i : EHChart a ε) {N : ℝ} (near : i.g.z.y ∈ modelZone i.b i.g.z.a N) :
    i.g.z.r = 1/64 ∧ i.g.z.a^2/64 ≤ i.g.z.t ∧ i.g.z.t ≤ (1+N^2)*i.g.z.a^2/64 :=
  (i.in_core (show (0:Labels) ∈ a.ball from mem_ball_self a.dp)).width_bounds near

variable {P : BackgroundScale} {R : ℝ} {p : Labels} {s : Labels → ModeSlice P R}

/-- The charts covering the model zone use the same family as the exterior estimates. -/
def GluingFamily.HasModelCover (h : GluingFamily a ε p s) (N : ℝ) : Prop :=
  ∀ b y, y ∈ modelZone b (R^8) N →
  ∃ (z : ScaleChart (relativeFloor c) (shiftFactor c C))
    (za : z.a = R^8) (hm : z.M.atlas = P) (w : z.width a.θ)
    (ac : z.site.active z.M.collarAtlas) (j : Bool) (cap : z.i = .cap b j)
    (size : 2 * radiusAt z.a z.y ^ 2 < relativeFloor c * z.a),
    let i : EHChart a ε := ⟨h.chart z za hm w ac,b,j,cap,size⟩
    z.y = y ∧ z.r = 1/64 ∧ (R^8)^2/64 ≤ z.t ∧ z.t ≤ (1+N^2)*(R^8)^2/64 ∧
    ∀ u, ∀ hu : u ∈ a.ball, let t := i.model u hu
      t.site = z.site ∧ t.FramedModel b ∧
      ∀ x ∈ modeBall, let v := modeContraction x
        i.formGap u x = (R^8)^2 • (t.coreForm b v - z.site.omega s b u v) ∧
        i.tensorGap u x = (R^8)^2 • (tensorSlots (t.bare v,t.coreForm b v) -
          z.site.tensorRead (s u).M (s u).A (s u).seq ((s u).Q b) v)

theorem model_cover_radius (a : ModeConstants c C) (ε : ℝ) (hc : 0 < c) {N : ℝ} (hn : 0 < N) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {P : BackgroundScale} {R : ℝ} {p : Labels} {s : Labels → ModeSlice P R},
      ∀ h : GluingFamily a ε p s, R^8 < ρ → h.HasModelCover N := by
  obtain ⟨ρ,rp,rad⟩ := core_cover_radius (relativeFloor_pos hc) hn
  refine ⟨ρ,rp,?_⟩
  intro P R p s h hr b y hy
  obtain ⟨z,za,hm,zy,w,ac⟩ := h.cover y
  have near : z.y ∈ modelZone b z.a N := by rw [zy,za]; exact hy
  obtain ⟨l,k⟩ := rad z.a ⟨z.ha,za.trans_lt hr⟩
  obtain ⟨⟨j,cap⟩,size⟩ := z.near_origin near l k
  let i : EHChart a ε := ⟨h.chart z za hm w ac,b,j,cap,size⟩
  obtain ⟨r,lo,hi⟩ := i.width near
  refine ⟨z,za,hm,w,ac,j,cap,size,zy,r,?_,?_,?_⟩
  · rw [← za]
    exact lo
  · rw [← za]
    exact hi
  intro u hu
  obtain ⟨e,f,eq⟩ := i.identification hu
  refine ⟨e,f,?_⟩
  intro x hx
  rw [←za]
  exact eq x hx

end Ricci5.Kummer.Forms.IndependentMarking
