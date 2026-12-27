import Ricci5.KummerOrbitExceptionalMajorant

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
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric

local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup
variable {M : IndependentMarking} {A : Mat} {u : ℕ → SmoothPotentialTriple}
  {a K q D H : ℝ} {V : WedgeTest}

open QuatCalc

def testRate (S : Set C2) (W : C2 → Two) (φ : C2 → ℝ) (v b c : C2) :=
  ∫ x in S, alt W x b c * fderiv ℝ φ x v ∂windowHaar

def DistributionClosed (S : Set C2) (W : C2 → Two) : Prop :=
  ∀ φ : C2 → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ S → ∀ a b c : C2,
    testRate S W φ a b c - testRate S W φ b a c + testRate S W φ c a b = 0

variable {S : Set C2} {W : C2 → Two} {φ : C2 → ℝ}

theorem entry_regular {x : C2} (h : ContDiffAt ℝ 2 W x) (b c : C2) :
    ContDiffAt ℝ 2 (fun z => alt W z b c) x := by
  have q := ((insertDir b).contDiff.contDiffAt.comp x h).clm_apply (contDiffAt_const (c:=c))
  simpa only [Function.comp_def,insertDir_apply] using! q

theorem testRate_parts (hk : IsCompact S) (h : ∀ x ∈ S, ContDiffAt ℝ 2 W x)
    (hs : ContDiff ℝ ∞ φ) (sub : tsupport φ ⊆ S) (v b c : C2) :
    IntegrableOn (fun x => rate (alt W) x v b c * φ x) S windowHaar ∧
    testRate S W φ v b c = -(∫ x in S, rate (alt W) x v b c * φ x ∂windowHaar) := by
  let f := fun x => alt W x b c
  have cf : ContinuousOn f S := fun x hx => (entry_regular (h x hx) b c).continuousAt.continuousWithinAt
  have df : ContinuousOn (fun x => fderiv ℝ f x v) S := by
    intro x hx
    exact (((entry_regular (h x hx) b c).fderiv_right (m:=1) (by norm_num)).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt
  have dp : Continuous (fun x => fderiv ℝ φ x v) :=
    (hs.fderiv_right (m:=∞) (by simp)).continuous.clm_apply continuous_const
  have z (x) (hx : x ∉ S) : φ x = 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp (mt (@sub x) hx)).eq_of_nhds
  have dz (x) (hx : x ∉ S) : fderiv ℝ φ x v = 0 := by
    rw [(notMem_tsupport_iff_eventuallyEq.mp (mt (@sub x) hx)).fderiv_eq]
    simp
  have it {g : C2 → ℝ} (c : ContinuousOn g S) (zero : ∀ x ∉ S, g x = 0) :
      Integrable g windowHaar :=
    (integrableOn_iff_integrable_of_support_subset (show support g ⊆ S from
      fun x hx => by_contra fun hn => hx (zero x hn))).mp (c.integrableOn_compact hk)
  have law := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ:=windowHaar) (f:=f) (g:=φ) (v:=v)
    (it (df.mul hs.continuous.continuousOn) (fun x hx => by simp [z x hx]))
    (it (cf.mul dp.continuousOn) (fun x hx => by simp [dz x hx]))
    (it (cf.mul hs.continuous.continuousOn) (fun x hx => by simp [z x hx]))
    (fun x hx => (entry_regular (h x (sub hx)) b c).differentiableAt (by norm_num))
    (fun x _ => hs.differentiable (by simp) x)
  refine ⟨(df.mul hs.continuous.continuousOn).integrableOn_compact hk,?_⟩
  rw [testRate,setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [dz x hx,mul_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [z x hx,mul_zero])]
  exact law

theorem distribution_closed_of_classical (hk : IsCompact S) (h : ∀ x ∈ S, Mode.ClosedTwoAt W x) :
    DistributionClosed S W := by
  intro φ hs sub a b c
  have p := testRate_parts hk (fun x hx => (h x hx).1) hs sub
  rw [(p a b c).2,(p b a c).2,(p c a b).2,neg_sub_neg,←neg_sub,←neg_add,
    ←integral_sub (p a b c).1 (p b a c).1]
  have it : IntegrableOn (fun x => rate (alt W) x a b c * φ x - rate (alt W) x b a c * φ x)
      S windowHaar := (p a b c).1.sub (p b a c).1
  rw [←integral_add it (p c a b).1,neg_eq_zero]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
  rw [←sub_mul,←add_mul,cyclic ((h x hx).1.differentiableAt (by norm_num)) (h x hx).2,zero_mul]
  rfl


theorem DominatedPatch.test_limit {F : ℕ → C2 → Two} (h : DominatedPatch S F W)
    (hk : IsCompact S) (hs : ContDiff ℝ ∞ φ) (v b c : C2) :
    Tendsto (fun n => testRate S (F n) φ v b c) atTop (𝓝 (testRate S W φ v b c)) := by
  let L : Two →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ c).comp (insertDir b)
  let g := fun x => fderiv ℝ φ x v
  have cg : Continuous g := (hs.fderiv_right (m:=∞) (by simp)).continuous.clm_apply continuous_const
  obtain ⟨C,bd⟩ := hk.exists_bound_of_continuousOn cg.continuousOn
  obtain ⟨d,id,hd⟩ := h.majorant
  have m (n) : AEStronglyMeasurable (fun x => L (F n x) * g x) (windowHaar.restrict S) := by
    have cf : ContinuousOn (F n) S :=
      fun x hx => (h.regular n x hx).1.continuousAt.continuousWithinAt
    exact ((L.continuous.comp_continuousOn cf).mul cg.continuousOn).aestronglyMeasurable hk.measurableSet
  have i1 : IntegrableOn (fun _ : C2 => (1:ℝ)) S windowHaar :=
    continuousOn_const.integrableOn_compact hk
  have ib : IntegrableOn (fun x => ‖L‖ * (1+d x) * |C|) S windowHaar :=
    ((i1.add id).const_mul ‖L‖).mul_const _
  have e (U : C2 → Two) : testRate S U φ v b c =
      ∫ x in S, L (U x) * g x ∂windowHaar := by
    simp only [L,g,ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply,insertDir_apply]
    rfl
  simp_rw [e]
  apply tendsto_integral_of_dominated_convergence _ m ib
  · intro n
    filter_upwards [hd,ae_restrict_mem hk.measurableSet] with x hx sx
    rw [norm_mul]
    have le : ‖F n x‖ ≤ 1+d x := by nlinarith only [hx n,sq_nonneg (‖F n x‖-1)]
    exact mul_le_mul ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left le (norm_nonneg _)))
      ((bd x sx).trans (le_abs_self _)) (norm_nonneg _) (mul_nonneg (norm_nonneg L) ((norm_nonneg _).trans le))
  · filter_upwards [h.limit] with x hx
    exact ((L.continuous.tendsto _).comp hx).mul tendsto_const_nhds

theorem DominatedPatch.closed {F : ℕ → C2 → Two} (h : DominatedPatch S F W)
    (hk : IsCompact S) : DistributionClosed S W := by
  intro φ hs sub a b c
  have t := h.test_limit hk hs
  apply tendsto_nhds_unique (((t a b c).sub (t b a c)).add (t c a b))
  exact tendsto_const_nhds.congr fun n =>
    (distribution_closed_of_classical hk (h.regular n) φ hs sub a b c).symm

end Ricci5.Kummer.Forms.IndependentMarking
