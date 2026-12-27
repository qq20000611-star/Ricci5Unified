import Ricci5.KummerOrbitGridCompose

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
local instance instGridCoverTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {P : BackgroundScale} {R m D d θ : ℝ}
  {M : Labels → IndependentMarking} {A : Labels → Mat} {T : CorrectionMap}
  {E : ℕ → ℕ → ℝ} {G : ℕ → ℝ} {s : Labels → ModeSlice P R} {S : Set Labels}

theorem grid_cover
    (joint : JointSmoothFamily M A T d)
    (atlas : ∀ u, (M u).atlas = P)
    (small : R^8 ≤ coreRadius ∧ R^8 ≤ m)
    (op : IsOpen S) (sub : S ⊆ ball (0:Labels) (d/2))
    (bg : ∀ u ∈ S, JointModel M A u ∧
      ∀ b : ScaleChart m D, b.M = M u → b.a = R^8 →
        ∀ n l, ShortLabels l → l.length ≤ n →
        ‖relativeJet l (b.site.background M A) (u,0)‖ ≤ G n)
    (mixed : ∀ u ∈ S, MixedCover M T u R θ E)
    (matchAt : ∀ u ∈ S, (s u).M = M u ∧ (s u).A = A u ∧
      (s u).seq = correctionOrbit T u ∧ (s u).inBand m D) :
    SiteJetBound ModeSlice.onSite s S m D (fun n => G n + gridMax (fun k => E k 0) n) := by
  intro u hu y
  obtain ⟨em,ea,es,band⟩ := matchAt u hu
  obtain ⟨i,inst,o,r,t,eq,rp,tp,dom,geom,bd⟩ := mixed u hu y
  let z : ScaleChart m D := ⟨(s u).M,(s u).p,(s u).σ,(s u).A,(s u).realises,
    (s u).det,(s u).normed,R^8,pow_pos (s u).pos 8,band,y,i,inst,o,r,t,eq,rp,tp,
    by rw [em]; exact dom,by
      cases i with
      | cap => exact geom
      | window => exact ⟨geom.1,geom.2.2⟩⟩
  refine ⟨z,rfl,(s u).atlas,rfl,?_⟩
  let W := z.site.background M A
  let X := fun w : Labels × C2 => z.site.correction (correctionOrbit T w.1) w.2
  let j := fun x : Labels => (x,(0:C2))
  have hx : (0:C2) ∈ modeBall := mem_ball_self (by norm_num)
  have cx := (joint z.site (z.common em atlas _)).1
  have cw : ∀ᶠ x in 𝓝 u, ContDiffAt ℝ ∞ W (x,0) := by
    filter_upwards [op.mem_nhds hu] with x h
    exact ((bg x h).1 i o r t 0).2
  have rx : ∀ᶠ x in 𝓝 u, ContDiffAt ℝ ∞ X (x,0) := by
    filter_upwards [op.mem_nhds hu] with x h
    exact cx.contDiffAt ((spatialDomain_open _).mem_nhds
      (show (x,(0:C2)) ∈ spatialDomain (d/2) from ⟨sub h,hx⟩))
  have cj (x : Labels) : ContDiffAt ℝ ∞ j x := contDiffAt_id.prodMk contDiffAt_const
  have sw : ∀ᶠ x in 𝓝 u, ContDiffAt ℝ ∞ (W ∘ j) x := cw.mono fun x h => h.comp x (cj x)
  have sx : ∀ᶠ x in 𝓝 u, ContDiffAt ℝ ∞ (X ∘ j) x := rx.mono fun x h => h.comp x (cj x)
  let f := fun w => (s w).onSite z.site
  have fe : f =ᶠ[𝓝 u] W ∘ j + X ∘ j := by
    filter_upwards [op.mem_nhds hu] with w hw
    obtain ⟨a,b,c,_⟩ := matchAt w hw
    unfold f ModeSlice.onSite
    rw [a,b,c]
    rfl
  constructor
  · filter_upwards [sw,sx,eventually_eventually_nhds.mpr fe] with w a b e
    exact (a.add b).congr_of_eventuallyEq e
  intro n l sh hl
  rw [(labelJet_germ l fe).self_of_nhds,(labelJet_add l sw sx).self_of_nhds,Pi.add_apply]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · exact (congrArg norm (relativeJet_slice l cw).self_of_nhds.symm).le.trans
      ((bg u hu).2 z em rfl n l sh hl)
  · have a := (bd l sh 0 0 (mem_ball_self (by norm_num))).1
    rw [norm_iteratedFDeriv_zero,mul_div_assoc] at a
    have b : ‖relativeJet l X (u,0)‖ ≤ E l.length 0 * z.weight := a
    have c := gridMax_le (fun k => E k 0) hl
    have p := gridMax_nonneg (fun k => E k 0) n
    exact (congrArg norm (relativeJet_slice l rx).self_of_nhds.symm).le.trans
      (b.trans ((mul_le_mul_of_nonneg_right c z.weight_pos.le).trans
        (mul_le_of_le_one_right p (z.weight_le_one small))))

end Ricci5.Kummer.Forms.IndependentMarking
