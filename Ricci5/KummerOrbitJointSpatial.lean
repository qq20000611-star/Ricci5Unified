import Ricci5.KummerOrbitAllJetLimits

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


variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {d : ℝ}
  {B : Labels × C2 → E} {Z : Labels × C2 → F}

def spatialDomain (d : ℝ) := ball (0:Labels) d ×ˢ modeBall

structure SpatialJets (B : Labels × C2 → E) (d : ℝ) : Prop where
  sm : ∀ u ∈ ball (0:Labels) d, ContDiffOn ℝ ∞ (fun x => B (u,x)) modeBall
  ct : ∀ k : ℕ, ContinuousOn (fun z : Labels × C2 =>
    iteratedFDeriv ℝ k (fun y => B (z.1,y)) z.2) (spatialDomain d)

theorem spatialDomain_open (d : ℝ) : IsOpen (spatialDomain d) := isOpen_ball.prod isOpen_ball

theorem SpatialJets.along (h : SpatialJets B d) {z : Labels × C2} (hz : z ∈ spatialDomain d)
    {b : ℕ → Labels × C2} (hb : Tendsto b atTop (𝓝 z)) (k : ℕ) :
    JetAlong k (fun n y => B ((b n).1,y)) (fun y => B (z.1,y)) (Prod.snd ∘ b) z.2 := by
  have a (w : Labels × C2) (hw : w ∈ spatialDomain d) :=
    ((h.sm _ hw.1).contDiffAt (isOpen_ball.mem_nhds hw.2)).of_le (m:=↑k) (by simp)
  exact ⟨a z hz,(hb.eventually ((spatialDomain_open d).mem_nhds hz)).mono
    (fun n hn => a _ hn),fun j _ => ((h.ct j).continuousAt
      ((spatialDomain_open d).mem_nhds hz)).tendsto.comp hb⟩

theorem SpatialJets.prod (h : SpatialJets B d) (a : SpatialJets Z d) :
    SpatialJets (fun z => (B z,Z z)) d := by
  refine ⟨fun u hu => (h.sm u hu).prodMk (a.sm u hu),?_⟩
  intro k z hz
  apply tendsto_of_subseq_tendsto
  intro b hb
  have l := hb.mono_right nhdsWithin_le_nhds
  exact ⟨id,((h.along hz l k).prod (a.along hz l k)).jets k le_rfl⟩

theorem SpatialJets.post (h : SpatialJets B d) {g : E → F}
    (sm : ∀ z ∈ spatialDomain d, ContDiffAt ℝ ∞ g (B z))
    (eq : EqOn Z (g ∘ B) (spatialDomain d)) : SpatialJets Z d := by
  have e (z : Labels × C2) (hz : z ∈ spatialDomain d) :
      (fun y => Z (z.1,y)) =ᶠ[𝓝 z.2] g ∘ (fun y => B (z.1,y)) := by
    filter_upwards [isOpen_ball.mem_nhds hz.2] with y hy using eq (show (z.1,y) ∈ spatialDomain d from ⟨hz.1,hy⟩)
  constructor
  · intro u hu x hx
    have t := (sm (u,x) ⟨hu,hx⟩).comp x ((h.sm u hu).contDiffAt (isOpen_ball.mem_nhds hx))
    exact (t.congr_of_eventuallyEq (e (u,x) ⟨hu,hx⟩)).contDiffWithinAt
  intro k z hz
  apply tendsto_of_subseq_tendsto
  intro b hb
  have l := hb.mono_right nhdsWithin_le_nhds
  have t := h.along hz l k
  have q := JetAlong.comp (f:=fun n y => B ((b n).1,y)) (g:=fun y => B (z.1,y))
    (JetAlong.fixed ((sm z hz).of_le (m:=↑k) (by simp)) t.value) t
  have r := q.congr (p:=fun n y => Z ((b n).1,y))
    ((l.eventually ((spatialDomain_open d).mem_nhds hz)).mono (fun _ hn => e _ hn)) (e z hz)
  exact ⟨id,r.jets k le_rfl⟩


theorem SpatialJets.of_smooth (sm : ∀ z ∈ spatialDomain d, ContDiffAt ℝ ∞ B z) :
    SpatialJets B d := by
  refine ⟨?_,?_⟩
  · intro u hu x hx
    have a : ContDiffAt ℝ ∞ (fun y : C2 => (u,y)) x := contDiffAt_const.prodMk contDiffAt_id
    exact ((sm (u,x) ⟨hu,hx⟩).comp x a).contDiffWithinAt
  intro k z hz
  apply tendsto_of_subseq_tendsto
  intro b hb
  have l := hb.mono_right nhdsWithin_le_nhds
  have hv := continuous_fst.continuousAt.tendsto.comp l
  have c : JetAlong k (fun n (_ : C2) => (b n).1) (fun _ => z.1) (Prod.snd ∘ b) z.2 := by
    refine ⟨contDiffAt_const,Eventually.of_forall fun _ => contDiffAt_const,?_⟩
    intro j _
    cases j with
    | zero => exact ((continuousMultilinearCurryFin0 ℝ C2 Labels).symm.continuous.tendsto _).comp hv
    | succ j => simp only [iteratedFDeriv_succ_const]; exact tendsto_const_nhds
  have a := c.prod (JetAlong.fixed contDiffAt_id (continuous_snd.continuousAt.tendsto.comp l))
  have q := JetAlong.comp (f:=fun n y => ((b n).1,y)) (g:=fun y => (z.1,y))
    (JetAlong.fixed ((sm z hz).of_le (m:=↑k) (by simp)) a.value) a
  exact ⟨id,q.jets k le_rfl⟩

structure MixedJets (B : Labels × C2 → E) (d : ℝ) : Prop where
  diff : ∀ z ∈ spatialDomain d, DifferentiableAt ℝ B z
  space : SpatialJets B d
  first : ∀ v : Labels × C2, SpatialJets (fun z => fderiv ℝ B z v) d

theorem MixedJets.of_smooth (sm : ∀ z ∈ spatialDomain d, ContDiffAt ℝ ∞ B z) :
    MixedJets B d :=
  ⟨fun z hz => (sm z hz).differentiableAt (by simp),SpatialJets.of_smooth sm,
    fun v => SpatialJets.of_smooth fun z hz =>
      ((sm z hz).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const⟩

theorem MixedJets.add {H : Labels × C2 → E} (h : MixedJets B d) (k : MixedJets H d) :
    MixedJets (B+H) d := by
  have sm : ContDiff ℝ ∞ (fun p : E × E => p.1 + p.2) := contDiff_fst.add contDiff_snd
  refine ⟨fun z hz => (h.diff z hz).add (k.diff z hz),
    (h.space.prod k.space).post (fun _ _ => sm.contDiffAt) (fun _ _ => rfl),?_⟩
  intro v
  apply ((h.first v).prod (k.first v)).post (fun _ _ => sm.contDiffAt)
  intro z hz
  dsimp only
  rw [fderiv_add (h.diff z hz) (k.diff z hz)]
  rfl

theorem MixedJets.post (h : MixedJets B d) {g : E → F}
    (sm : ∀ z ∈ spatialDomain d, ContDiffAt ℝ ∞ g (B z))
    (eq : EqOn Z (g ∘ B) (spatialDomain d)) : MixedJets Z d := by
  have e (z) (hz : z ∈ spatialDomain d) := eq.eventuallyEq_of_mem ((spatialDomain_open d).mem_nhds hz)
  refine ⟨fun z hz => (((sm z hz).differentiableAt (by simp)).comp _ (h.diff z hz)).congr_of_eventuallyEq
    (e z hz),h.space.post sm eq,?_⟩
  intro v
  let G := fun p : E × E => fderiv ℝ g p.1 p.2
  have c (z) (hz : z ∈ spatialDomain d) : ContDiffAt ℝ ∞ G (B z,fderiv ℝ B z v) := by
    have t := (sm z hz).fderiv_right (m:=∞) (by simp)
    exact (t.comp (B z,fderiv ℝ B z v) contDiffAt_fst).clm_apply contDiffAt_snd
  apply (h.space.prod (h.first v)).post (g:=G) c
  intro z hz
  dsimp only
  rw [(e z hz).fderiv_eq,fderiv_comp _ ((sm z hz).differentiableAt (by simp)) (h.diff z hz)]
  rfl

set_option synthInstance.maxHeartbeats 500000
local instance instJointSpatialTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

theorem mixed_of_orders {X : Labels × C2 → ChartTriple}
    (ct : ContDiffOn ℝ 1 X (spatialDomain d))
    (s : ∀ u ∈ ball (0:Labels) d, SmoothSlice X u)
    (h : ∀ a < d, InteriorOrders X a) : MixedJets X d := by
  have c (z) (hz : z ∈ spatialDomain d) := ct.contDiffAt ((spatialDomain_open d).mem_nhds hz)
  have sm (u) (hu : u ∈ ball (0:Labels) d) := (s u hu).smooth
  refine ⟨fun z hz => (c z hz).differentiableAt one_ne_zero,
    ⟨sm,local_jet_continuous ct.continuousOn sm (fun a ha k => (h a ha k).2.2.1)⟩,?_⟩
  have unit (w : Labels × C2) (hw : ‖w‖ ≤ 1) :
      SpatialJets (fun z => fderiv ℝ X z w) d := by
    have t := fun u hu => (s u hu).first w
    refine ⟨t,local_jet_continuous (f:=fun z => fderiv ℝ X z w) ?_ t ?_⟩
    · intro z hz
      exact (((c z hz).fderiv_right (m:=0) (by simp)).continuousAt.clm_apply
        continuousAt_const).continuousWithinAt
    · intro a ha k r hr
      obtain ⟨D,dp,bd⟩ := (h a ha k).2.2.2 r hr
      exact ⟨D,dp,fun i => bd (i,⟨w,mem_closedBall_zero_iff.mpr hw⟩)⟩
  intro v
  let r := 1+‖v‖
  have rp : 0 < r := by unfold r; positivity
  have hw : ‖r⁻¹ • v‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp),inv_mul_le_iff₀ rp,mul_one]
    exact le_add_of_nonneg_left zero_le_one
  have g : ContDiff ℝ ∞ (fun p : ChartTriple => r • p) := contDiff_id.const_smul r
  apply (unit _ hw).post (fun _ _ => g.contDiffAt)
  intro z _
  change fderiv ℝ X z v = r • fderiv ℝ X z (r⁻¹ • v)
  rw [map_smul,smul_inv_smul₀ rp.ne']

end Ricci5.Kummer.Forms.IndependentMarking
