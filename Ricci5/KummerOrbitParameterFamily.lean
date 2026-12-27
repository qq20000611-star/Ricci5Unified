import Ricci5.KummerOrbitParameterGlobal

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


open scoped Matrix.Norms.Operator
def correctionOrbit (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple)
    (u : Labels) (n : ℕ) := (T u)^[n] originTriple

def EnergyLipschitz (M : Labels → IndependentMarking)
    (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple) (S : Set Labels) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ u ∈ S, ∀ v ∈ S,
    let w := correctionOrbit T
    let F := (M u).LimitGap (M v) (w u) (w v)
    (∀ n, (M u).energyGap (w v n) (w u n) ≤ D * ‖u-v‖^2) ∧
    (∀ᵐ y ∂flatMeasure, 0 ≤ F y) ∧ Integrable F flatMeasure ∧
      (∫ y, F y ∂flatMeasure) ≤ D * ‖u-v‖^2

theorem solution_energy_lipschitz {M : Labels → IndependentMarking} {P : BackgroundScale}
    {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple} {p : Labels} {s : Tip → Bool}
    {R d K L H θ J B Z D W Y N : ℝ} (hr : 0 < R) (hd : 0 < d)
    (atlas : ∀ u, (M u).atlas = P)
    (obs : ∀ u ∈ ball (0:Labels) (d/2), ContDiffAt ℝ ∞ (observedFrame R ∘ M) u)
    (sm : ∀ u ∈ ball (0:Labels) d, ContDiffAt ℝ ∞ (fun v => normalizer (R^8) (p+v)) u)
    (sol : ∀ u ∈ ball (0:Labels) d,
      (M u).NaturalSolution P s p u R K L H θ J B Z D W Y N (T u)) :
    EnergyLipschitz M T (closedBall (0:Labels) (d/4)) := by
  let S := closedBall (0:Labels) (d/4)
  let A := fun u => normalizer (R^8) (p+u)
  let w := correctionOrbit T
  have sub : S ⊆ ball (0:Labels) d := closedBall_subset_ball (by linarith)
  have sub' : S ⊆ ball (0:Labels) (d/2) := closedBall_subset_ball (by linarith)
  have fam : BalanceFamily M A P S := by
    refine ⟨atlas,isCompact_closedBall _ _,convex_closedBall _ _,
      fun u hu => frame_from_observed hr (obs u (sub' hu)),fun u hu => sm u (sub hu),?_⟩
    intro u hu
    obtain ⟨_,r,det,hn,_⟩ := sol u (sub hu)
    exact ⟨_,_,r,det,hn⟩
  have step (u) (hu : u ∈ S) :
      (∀ n, (M u).SolvesBalanceStep (RealGeometry.smoothMetric P) (A u) (w u n) (w u (n+1))) ∧
      (∀ n y, (M u).tripleEnergy (w u n).val y ≤ 1/64) ∧
      ∀ᵐ y ∂flatMeasure, Tendsto (fun n => frameExact (w u n) ((M u).atlas.frame y))
        atTop (𝓝 ((M u).atlasLimit (w u) y)) := by
    obtain ⟨_,r,_,_,sq,eq,stay,_,_,pt,_⟩ := sol u (sub hu)
    refine ⟨?_,?_,pt.energy.convergence.mono fun _ e => e.1⟩
    · intro n
      apply (eq _ _).mp
      unfold w correctionOrbit
      rw [iterate_succ_apply']
    · intro n y
      exact ((stay n).uniform r (pow_pos hr 8) y).trans (by linarith only [sq])
  obtain ⟨C,cp,change⟩ := fam.change_bound
  refine ⟨864 * flatMeasure.real univ * C,mul_nonneg (mul_nonneg (by norm_num) measureReal_nonneg) cp.le,?_⟩
  intro u hu v hv
  obtain ⟨_,_,mu,du,au⟩ := fam.data u hu
  obtain ⟨_,_,mv,dv,av⟩ := fam.data v hv
  obtain ⟨eu,bu,cu⟩ := step u hu
  obtain ⟨ev,bv,cv⟩ := step v hv
  have ch := change u hu v hv
  have bound (n) : (M u).energyGap (w v n) (w u n) ≤ 864 * flatMeasure.real univ * C * ‖u-v‖^2 := by
    rw [mul_assoc _ C]
    exact ch.all_iterates (u:=w u) (v:=w v) mu mv du dv au av rfl eu ev bu bv n
  exact ⟨bound,limit_gap_bound (u:=w u) (v:=w v) mu ch.atlas cu cv bound⟩

theorem energy_lipschitz_family {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d r K L H θ J B Z D W Y N : ℝ, ∃ S G : ℕ → ℝ, (∀ n, 0 < G n) ∧ (∀ n, 0 < S n) ∧
    0 ≤ W ∧ 0 ≤ Y ∧ 0 ≤ N ∧ 0 ≤ Z ∧ 0 ≤ D ∧ 0 < θ ∧ 0 ≤ J ∧ 0 ≤ B ∧ 0 ≤ H ∧ 0 < d ∧ 0 < r ∧ 0 < K ∧ 0 ≤ L ∧
    ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (s : Tip → Bool) (M : Labels → IndependentMarking) (P : BackgroundScale)
      (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple),
      (∀ u, (M u).atlas = P) ∧
      EnergyLipschitz M T (closedBall (0:Labels) (d/4)) ∧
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
    joint_model_family hc hC
  refine ⟨d,r,K,L,H,θ,J,B,Z,D,W,Y,N,S,G,gp,sp,wp,yp,np,zp,dp,tp,jp,bp,hp,hd,rp,hk,hl,?_⟩
  intro R hr p band
  obtain ⟨s,M,P,T,atlas,obs,joint,sol,coord⟩ := fam R hr p band
  refine ⟨s,M,P,T,atlas,?_,obs,joint,sol,coord⟩
  exact solution_energy_lipschitz (s:=s) (p:=p) (K:=K) (L:=L) (H:=H) (θ:=θ) (J:=J)
    (B:=B) (Z:=Z) (D:=D) (W:=W) (Y:=Y) (N:=N) hr.1 hd atlas
    (fun u hu => (obs u hu).1) (fun u hu => (sol u hu).1.of_le (by simp))
    (fun u hu => (sol u hu).2.2)

end Ricci5.Kummer.Forms.IndependentMarking
