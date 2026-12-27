import Ricci5.KummerOrbitNormalCap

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
local instance instNormalSmoothTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {M : IndependentMarking} {b : Tip} {p : Labels} {σ : Tip → Bool}
  {R K q D H : ℝ} {A : Mat} {u : ℕ → SmoothPotentialTriple}
  {g : GaugeMetric} {Z : Tip → Resolved → Two} {P Q : Tip → GlobalModeForm}

open QuatCalc
local instance instNormalSmoothTwo : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup

theorem smooth_null_patch {B : C2 → WedgeRows} {U V : C2 → Two}
    (cv : ContinuousOn V modeBall) (eq : U =ᵐ[windowHaar.restrict modeBall] V)
    (sm : ∀ x ∈ modeBall, ContDiffAt ℝ ∞ B x)
    (neg : ∀ x ∈ modeBall, negativeKernel (B x))
    (cl : ∀ S : Set C2, IsCompact S → S ⊆ modeBall → WeakPatch S U)
    (ker : ∀ x ∈ modeBall, B x (U x) = 0) :
    ContDiffOn ℝ ∞ V modeBall ∧ ∀ x ∈ modeBall, extDeriv V x = 0 ∧ B x (V x) = 0 := by
  have smooth : ContDiffOn ℝ ∞ V modeBall := by
    apply contDiffOn_infty.mpr
    intro n
    have h : InteriorOrder (n+3) 0 (1/2) U := by
      intro r hr L
      obtain ⟨s,rs,sh⟩ := exists_between hr.2
      have inc : closedBall (0:C2) s ⊆ modeBall := closedBall_subset_ball sh
      have src : RowSource (n+3) (closedBall 0 s) B U := by
        intro j
        have cz : HasCompactSupport (0 : C2 → ℝ) := by
          apply HasCompactSupport.intro (isCompact_empty (X:=C2))
          intros; rfl
        refine ⟨0,chartOrder_smooth contDiff_const cz _,cz,?_⟩
        intro x hx
        dsimp only
        rw [ker x (inc hx)]
        rfl
      exact forced_order (n+2) (cl _ (isCompact_closedBall _ _) inc)
        (fun x hx => (sm x (inc hx)).of_le (by simp)) (fun x hx => neg x (inc hx))
        (fun x hx => (sm x (inc hx)).of_le (by simp)) src r ⟨hr.1,rs⟩ L
    obtain ⟨W,reg,ae⟩ := h.representative
    exact reg.congr (Measure.eqOn_open_of_ae_eq (ae.trans eq).symm isOpen_ball cv reg.continuousOn)
  have nul : EqOn (fun x => B x (V x)) 0 modeBall := by
    apply Measure.eqOn_open_of_ae_eq (μ:=windowHaar) _ isOpen_ball _ continuousOn_const
    · filter_upwards [eq,ae_restrict_mem (show MeasurableSet modeBall from measurableSet_ball)] with x hx hy
      rw [←hx]
      exact ker x hy
    · intro x hx
      exact ((sm x hx).continuousAt.clm_apply (cv.continuousAt (isOpen_ball.mem_nhds hx))).continuousWithinAt
  refine ⟨smooth,fun x hx => ⟨?_,nul hx⟩⟩
  obtain ⟨ρ,lt,hρ⟩ := exists_between (mem_ball.mp hx)
  have inc : closedBall (0:C2) ρ ⊆ modeBall := closedBall_subset_ball hρ
  have hk := isCompact_closedBall (0:C2) ρ
  have d := (cl _ hk inc).2.congr (ae_restrict_of_ae_restrict_of_subset inc eq)
  have a : x ∈ interior (closedBall (0:C2) ρ) :=
    interior_maximal ball_subset_closedBall isOpen_ball (mem_ball.mpr lt)
  exact (d.classical hk (fun y hy => (smooth.contDiffAt
    (isOpen_ball.mem_nhds (inc hy))).of_le (by simp)) a).2

theorem GlobalModeData.normal_regular (data : M.GlobalModeData A u g Z P Q)
    {a : ℝ} (sol : M.PointwiseSolution A a K q D H u)
    (r : M.Realizes p σ) (det : M.densityClose) {s : ModeSite} (act : s.active M)
    (reg : ContDiffOn ℝ ∞ (s.triple M A u) modeBall) (b : Tip) :
    let V := s.read M (M.inAtlas (Q b))
    ContDiffOn ℝ ∞ V modeBall ∧ ∀ x ∈ modeBall,
      extDeriv V x = 0 ∧ WedgeNormal (s.triple M A u x) (V x) := by
  intro V
  let U := s.read M (M.projectedField A u b (Z b))
  have rep := (data.projected b).read_site (data.normal_local b) s
  have unit (x) (hx : x ∈ modeBall) : UnitWedge (s.triple M A u x) :=
    unitWedge_of_gram s.i (sol.local_gram s.i s.o s.hr s.ht (act hx))
  have cl (S : Set C2) (hk : IsCompact S) (sub : S ⊆ modeBall) : WeakPatch S U :=
    (data.weak b).local_projected sol r det s.hr s.ht hk (sub.trans act)
      (fun _ hx j => (sol.site_closed s (sub hx) j).2)
  have ker (x) (hx : x ∈ modeBall) : capSymbol (s.triple M A u x) (U x) = 0 := by
    unfold U ModeSite.read
    rw [sol.zoom_projected s.hr s.ht (act hx),capSymbol_zero_iff]
    exact normalPart_orth (unit x hx) _
  obtain ⟨h,v⟩ := smooth_null_patch (B:=fun x => capSymbol (s.triple M A u x)) rep.1 rep.2
    (fun x hx => capSymbol_regular.contDiffAt.comp x (reg.contDiffAt (isOpen_ball.mem_nhds hx)))
    (fun x hx => capSymbol_negative (unit x hx)) cl ker
  exact ⟨h,fun x hx => ⟨(v x hx).1,(capSymbol_zero_iff _ _).mp (v x hx).2⟩⟩

end Ricci5.Kummer.Forms.IndependentMarking
