import Ricci5.KummerOrbitExceptionalContinuous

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
variable {B : C2 → ChartTriple} {Γ : C2 → Connection} {Ω F : Tip → C2 → Two}
  {U : Set C2}

structure ContinuousModeSystem (U : Set C2) (B : C2 → ChartTriple) (Γ : C2 → Connection)
    (Ω F : Tip → C2 → Two) : Prop where
  agrees : ∀ b, Ω b =ᵐ[windowHaar.restrict U] F b
  regular : ∀ b, ContinuousOn (F b) U
  unique : ∀ b (W : C2 → Two), ContinuousOn W U →
    Ω b =ᵐ[windowHaar.restrict U] W → EqOn W (F b) U
  system : ∀ S, IsCompact S → S ⊆ U → WeakModeSystem S B Γ F
  normal : ∀ x ∈ U, ∀ b, WedgeNormal (B x) (F b x)
  tensor : ∀ b j v w, ContinuousOn (fun x => Mode.tensor B (F b) j x v w) U
  symmetry : ∀ x ∈ U, ∀ b j v w, Mode.tensor B (F b) j x v w = Mode.tensor B (F b) j x w v
  trace : ∀ x ∈ U, ∀ b j, LinearMap.trace ℝ C2 (modeEnd (B x) (F b x) j) = 0
  lowered : ∀ x ∈ U, ∀ b j v w, Mode.tensor B (F b) j x v w =
    patchMetric B x (modeEnd (B x) (F b x) j v) w

theorem continuous_mode_system (op : IsOpen U)
    (sys : ∀ S, IsCompact S → S ⊆ U → WeakModeSystem S B Γ Ω)
    (eq : ∀ b, Ω b =ᵐ[windowHaar.restrict U] F b) (cf : ∀ b, ContinuousOn (F b) U) :
    ContinuousModeSystem U B Γ Ω F := by
  have atx (x) (hx : x ∈ U) := sys {x} isCompact_singleton (singleton_subset_iff.mpr hx)
  have d (x) (hx : x ∈ U) := ((atx x hx).flat x (mem_singleton x)).data
  have ker (b) : EqOn (fun x => capSymbol (B x) (F b x)) 0 U := by
    apply Measure.eqOn_open_of_ae_eq (μ:=windowHaar) _ op _ continuousOn_const
    · filter_upwards [eq b,ae_restrict_mem op.measurableSet] with x ex hx
      rw [←ex]
      exact (atx x hx).homogeneous b x (mem_singleton x)
    · intro x hx
      exact (((atx x hx).regular x (mem_singleton x)).continuousAt.clm_apply
        ((cf b).continuousAt (op.mem_nhds hx))).continuousWithinAt
  have norm (x) (hx : x ∈ U) (b) : WedgeNormal (B x) (F b x) :=
    (capSymbol_zero_iff _ _).mp (ker b hx)
  refine ⟨eq,cf,fun b W c e => Measure.eqOn_open_of_ae_eq (e.symm.trans (eq b)) op c (cf b),
    ?_,norm,?_,?_,?_,?_⟩
  · intro S hk sub
    have s := sys S hk sub
    refine ⟨hk,s.flat,s.regular,s.elliptic,?_,fun b _ hx => ker b (sub hx)⟩
    intro b
    have e := ae_restrict_of_ae_restrict_of_subset sub (eq b)
    exact ⟨(memLp_congr_ae e).mp (s.closed b).1,(s.closed b).2.congr e⟩
  · intro b j v w x hx
    have e : (fun z => Mode.tensor B (F b) j z v w) =
        fun z => -(insertDir w (F b z) (quatField (B z) j v)) := by
      funext z
      rw [insertDir_apply]
      exact twoEvaluation_skew _ _ _
    rw [e]
    exact (((insertDir w).continuous.continuousAt.comp
      ((cf b).continuousAt (op.mem_nhds hx))).clm_apply
      ((d x hx).patch.operators j v).continuousAt).neg.continuousWithinAt
  · intro x hx b j v w
    have t := d x hx
    rw [Mode.tensor_eq t.patch.unit t.sign,Mode.tensor_eq t.patch.unit t.sign]
    exact modePair_symmetric t.patch.unit t.sign (norm x hx b) j v w
  · exact fun x hx b => modeEnd_trace (d x hx).patch.unit (norm x hx b)
  · exact fun x hx b => Mode.tensor_eq (d x hx).patch.unit (d x hx).sign (F b)

theorem ContinuousModeSystem.smooth_of_order {o : C2} {ρ : ℝ} {n : ℕ}
    (c : ContinuousModeSystem (ball o ρ) B Γ Ω F) (b : Tip)
    (h : InteriorOrder (n+3) o ρ (Ω b)) :
    ContDiffOn ℝ n (F b) (ball o ρ) := by
  obtain ⟨W,sm,eq⟩ := h.representative
  exact sm.congr (c.unique b W sm.continuousOn eq.symm).symm

theorem ContinuousModeSystem.of_coefficients {o : C2} {ρ : ℝ} {n : ℕ}
    (c : ContinuousModeSystem (ball o ρ) B Γ Ω F)
    (high : ∀ x ∈ ball o ρ, ContDiffAt ℝ (n+3 : ℕ) (fun z => capSymbol (B z)) x)
    (b : Tip) : ContDiffOn ℝ n (F b) (ball o ρ) := by
  have h : InteriorOrder (n+3) o ρ (F b) := by
    intro r hr L
    obtain ⟨s,rs,sρ⟩ := exists_between hr.2
    have inc := closedBall_subset_ball (x:=o) sρ
    have sy := c.system _ (isCompact_closedBall _ _) inc
    have src : RowSource (n+3) (closedBall o s) (fun z => capSymbol (B z)) (F b) := by
      intro j
      have cz : HasCompactSupport (0 : C2 → ℝ) := by
        apply HasCompactSupport.intro (isCompact_empty (X:=C2))
        intros; rfl
      refine ⟨0,chartOrder_smooth contDiff_const cz _,cz,?_⟩
      intro x hx
      dsimp only
      rw [sy.homogeneous b x hx]
      rfl
    exact forced_order (n+2) (sy.closed b) sy.regular sy.elliptic
      (fun x hx => high x (inc hx)) src r ⟨hr.1,rs⟩ L
  obtain ⟨W,sm,eq⟩ := h.representative
  exact sm.congr (Measure.eqOn_open_of_ae_eq eq.symm isOpen_ball (c.regular b) sm.continuousOn)

end Ricci5.Kummer.Forms.IndependentMarking
