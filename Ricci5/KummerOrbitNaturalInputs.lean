import Ricci5.KummerOrbitNaturalModelCover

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


open Radial
variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] {z : U}
  {m : U → Marking} {x v w : U → C2}

variable {M : U → IndependentMarking}

theorem changed_frame_joint (h : ∀ b, FrameSmoothAt (fun t => (M t).tip b) z)
    (b : Tip) (s : Bool) (c : Tip) :
    FrameSmoothAt (fun t => ((M t).changeTip b s).tip c) z := by
  by_cases hc : c = b
  · subst c
    simp only [changeTip,ite_true]
    exact ⟨contDiffAt_const,(h b).core,(h b).shell⟩
  · simpa only [changeTip,ite_eq_right hc] using h c

theorem exceptional_joint (h : ∀ b, FrameSmoothAt (fun t => (M t).tip b) z)
    (hx : ContDiffAt ℝ ∞ x z) (b : Tip) (i : ChartIndex) :
    ContDiffAt ℝ ∞ (fun t => (M t).exceptionalSeed b i (x t)) z := by
  have fac : ContDiffAt ℝ ∞ (fun t => (M t).boltFactor b) z := by
    apply ContDiffAt.inv
    · exact contDiffAt_const.mul (contDiffAt_const.mul ((h b).core.pow 2))
    · have a := ((M z).tip b).scale.ha
      change 2 * (Real.pi * ((M z).tip b).scale.a ^ 2) ≠ 0
      positivity
  have sm (s : Bool) := marked_joint (M:=fun t => (M t).changeTip b s)
    (changed_frame_joint h b s) hx (component 0) i
  exact fac.smul ((sm false).sub (sm true))

theorem local_rows_joint (h : ∀ b, FrameSmoothAt (fun t => (M t).tip b) z)
    (hx : ContDiffAt ℝ ∞ x z) (i : ChartIndex) :
    ContDiffAt ℝ ∞ (fun t => (M t).localRows i (x t)) z := by
  let _ := two_finite
  rw [←contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
  intro D
  rw [contDiffWithinAt_univ,contDiffAt_pi]
  intro j
  have hj := marked_joint h hx (component j) i
  exact ((((pf_smooth.contDiffAt.comp z (contDiffAt_const.add hj)).sub contDiffAt_const).sub
    (pf_smooth.contDiffAt.comp z hj))).div_const _

def JointInputs (N : Labels → IndependentMarking) (u : Labels) : Prop :=
  ∀ (i : ChartIndex) (o : C2) (r t : ℝ) (y : C2),
    ContDiffAt ℝ ∞ (fun z : Labels × C2 => (N z.1).scaledRows i o r t z.2) (u,y) ∧
    ∀ b, ContDiffAt ℝ ∞ (fun z : Labels × C2 =>
      liftTwo r t ((N z.1).exceptionalSeed b i (zoom o r t z.2))) (u,y)

theorem joint_inputs {N : Labels → IndependentMarking} {u : Labels} {R : ℝ}
    (hr : 0 < R) (h : ContDiffAt ℝ ∞ (observedFrame R ∘ N) u) : JointInputs N u := by
  intro i o r t y
  have hm (b : Tip) : FrameSmoothAt (fun z : Labels × C2 => (N z.1).tip b) (u,y) :=
    FrameSmoothAt.comp (m:=fun t => (N t).tip b) (y:=(u,y)) (f:=Prod.fst)
      (frame_from_observed hr h b) contDiffAt_fst
  have hz : ContDiffAt ℝ ∞ (fun z : Labels × C2 => zoom o r t z.2) (u,y) :=
    (zoom_smooth o r t).contDiffAt.comp _ contDiffAt_snd
  exact ⟨(local_rows_joint (M:=N ∘ Prod.fst) hm hz i).clm_comp contDiffAt_const,
    fun b => (liftTwo r t).contDiff.contDiffAt.comp _
      (exceptional_joint (M:=N ∘ Prod.fst) hm hz b i)⟩

open scoped Matrix.Norms.Operator
theorem joint_model_family {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d r K L H θ J B Z D W Y N : ℝ, ∃ S G : ℕ → ℝ, (∀ n, 0 < G n) ∧ (∀ n, 0 < S n) ∧
    0 ≤ W ∧ 0 ≤ Y ∧ 0 ≤ N ∧ 0 ≤ Z ∧ 0 ≤ D ∧ 0 < θ ∧ 0 ≤ J ∧ 0 ≤ B ∧ 0 ≤ H ∧ 0 < d ∧ 0 < r ∧ 0 < K ∧ 0 ≤ L ∧
    ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (s : Tip → Bool) (M : Labels → IndependentMarking) (P : BackgroundScale)
      (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple),
      (∀ u, (M u).atlas = P) ∧
      (∀ u ∈ ball (0:Labels) (d/2), ContDiffAt ℝ ∞ (observedFrame R ∘ M) u ∧
        ∀ n, ‖iteratedFDeriv ℝ n (observedFrame R ∘ M) u‖ ≤ G n) ∧
      (∀ u ∈ ball (0:Labels) (d/2),
        let A := fun v => normalizer (R^8) (p+v)
        let seq := fun n : ℕ => (T u)^[n] originTriple
        JointInputs M u ∧ JointModel M A u ∧
        SmoothComparison M A u seq (fun v => (M v).scaledFrame) (R^8) θ Y N ∧
        SmoothComparison M A u seq (fun v => (M v).approximateTriple (A v)) (R^8) θ B W) ∧
      (∀ u ∈ ball (0:Labels) d,
        ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun z => normalizer (R^8) (p+z)) u ∧
        (∀ n, ‖iteratedFDeriv ℝ n (forwardShift (R^8) p - id) u‖ ≤ S n * (R^8)^4) ∧
        (M u).NaturalSolution P s p u R K L H θ J B Z D W Y N (T u)) ∧
      ∀ side, PeriodCoordinates (R^8) p d S (measuredPeriods (R^8) p M T side) ∧
        ∀ u ∈ ball (0:Labels) d, ∀ n,
          ‖iteratedFDeriv ℝ n (measuredPeriods (R^8) p M T side - relativePeriod (R^8) p) u‖ ≤
            S n * (R^8)^(181/32:ℝ) := by
  obtain ⟨d,r,K,L,H,θ,J,B,Z,D,W,Y,N,S,G,gp,sp,wp,yp,np,zp,dp,tp,jp,bp,hp,hd,rp,hk,hl,fam⟩ :=
    framed_spatial_metrics hc hC
  refine ⟨d,r,K,L,H,θ,J,B,Z,D,W,Y,N,S,G,gp,sp,wp,yp,np,zp,dp,tp,jp,bp,hp,hd,rp,hk,hl,?_⟩
  intro R hr p band
  obtain ⟨s,M,P,T,atlas,obs,sol,coord⟩ := fam R hr p band
  refine ⟨s,M,P,T,atlas,obs,?_,sol,coord⟩
  intro u hu
  obtain ⟨sm,_,hs⟩ := sol u (ball_subset_ball (half_le_self hd.le) hu)
  have joint := joint_model hr.1 (obs u hu).1 (sm.of_le (by simp))
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,met,raw,_⟩ := hs
  exact ⟨joint_inputs hr.1 (obs u hu).1,joint,joint.comparisons met raw⟩

end Ricci5.Kummer.Forms.IndependentMarking
