import Ricci5.KummerOrbitExceptionalTangentTensor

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

open QuatCalc
variable {M : IndependentMarking} {A : Mat} {u : ℕ → SmoothPotentialTriple}
  {a K q D H : ℝ} {s : ModeSite} {X : Tip → Resolved → Two} {Γ : C2 → Connection}
  {F : Tip → C2 → Two}

def ModeSite.full (s : ModeSite) (M : IndependentMarking) (A : Mat) (u : ℕ → SmoothPotentialTriple)
    (F : Tip → C2 → Two) (b : Tip) :=
  restoredForm (s.triple M A u) (F b) (M.seedMoment A u b)

structure HarmonicWindow (M : IndependentMarking) (A : Mat) (u : ℕ → SmoothPotentialTriple)
    (X : Tip → Resolved → Two) (s : ModeSite) (Γ : C2 → Connection) (F : Tip → C2 → Two) : Prop where
  active : s.active M
  regular : ContDiffOn ℝ 5 (s.triple M A u) modeBall
  flat : ∀ x ∈ modeBall, Mode.RicciFlatAt (s.triple M A u) Γ x
  projected : ∀ b, SiteRepresentative s M (M.projectedField A u b (X b)) (F b)
  lift : ∀ b, SiteRepresentative s M (M.representativeField b (X b)) (s.full M A u F b)
  harmonic : ∀ b, ∀ x ∈ modeBall, HarmonicAt (s.triple M A u) Γ (s.full M A u F b) x
  coordinates : ∀ b, ∀ x ∈ modeBall, wedgeCoordinates (s.triple M A u x)
    (s.full M A u F b x) = M.seedMoment A u b
  projection : ∀ b, ∀ x ∈ modeBall,
    normalPart (s.triple M A u x) (s.full M A u F b x) = F b x
  kernel : ∀ b, ∀ x ∈ modeBall, Mode.ClosedTwoAt (F b) x ∧ Mode.KernelAt (s.triple M A u) Γ (F b) x

theorem KernelModes.windows {g : GaugeMetric} (h : M.KernelModes A u g)
    (sol : M.PointwiseSolution A a K q D H u) :
    ∃ X : Tip → Resolved → Two, (∀ b, M.WeakRepresentative A u g b (X b)) ∧
      ∀ y, ∃ s Γ F, y ∈ ModeSite.region s ∧ HarmonicWindow M A u X s Γ F := by
  obtain ⟨X,rep,charts⟩ := h
  refine ⟨X,rep,?_⟩
  intro y
  obtain ⟨i,inst,o,r,t,Γ,ey,hr,ht,dom,reg,_,F,sys,_,ker⟩ := charts y
  have sub : modeBall ⊆ M.zoomDomain i o r t :=
    ball_subset_closedBall.trans ((closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 2)).trans dom)
  let s : ModeSite := ⟨i,inst,o,r,t,hr,ht,fun x hx => i.chart_target ▸ (sub hx).1⟩
  have mem : y ∈ s.region := by
    have e : s.point 0 = y := by change i.chart.symm (zoom o r t 0) = y; simp [zoom,ey]
    exact e ▸ s.mem_region (x:=0) (mem_ball_self (by norm_num))
  let B := s.triple M A u
  have flat (x) (hx : x ∈ modeBall) : Mode.RicciFlatAt B Γ x :=
    (sys.system {x} isCompact_singleton (singleton_subset_iff.mpr hx)).flat x (mem_singleton x)
  have harm (b) (x) (hx : x ∈ modeBall) : HarmonicAt B Γ (s.full M A u F b) x :=
    restored_harmonic (B:=B) (F:=F b)
      ((isOpen_ball.eventually_mem hx).mono fun z hz => (flat z hz).data)
      ((isOpen_ball.eventually_mem hx).mono fun z hz => (ker b z hz).1)
      (ker b x hx).2 _
  have coord (b) (x) (hx : x ∈ modeBall) :
      wedgeCoordinates (B x) (s.full M A u F b x) = M.seedMoment A u b :=
    restored_coordinates (flat x hx).data.patch.unit (sys.normal x hx b) _
  refine ⟨s,Γ,F,mem,sub,reg,flat,fun b => ⟨sys.regular b,sys.agrees b⟩,?_,harm,coord,?_,ker⟩
  · intro b
    refine ⟨fun x hx => (harm b x hx).closed.1.continuousAt.continuousWithinAt,?_⟩
    filter_upwards [sys.agrees b,ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (zoom_ae ((rep b).coordinates sol) i o hr ht)] with x ex hx tx
    change M.zoomField i o r t (M.projectedField A u b (X b)) x = F b x at ex
    rw [sol.zoom_projected hr ht (sub hx),normalPart,sol.zoom_coordinates hr ht (sub hx),
      tx (sub hx).1] at ex
    change M.zoomField i o r t (M.representativeField b (X b)) x =
      F b x + tripleMap (B x) (M.seedMoment A u b)
    rw [←ex]
    exact (sub_add_cancel _ _).symm
  · intro b x hx
    rw [normalPart,coord b x hx]
    exact add_sub_cancel_right _ _

end Ricci5.Kummer.Forms.IndependentMarking
