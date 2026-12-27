import Ricci5.KummerB2FrameRead
import Ricci5.KummerB2Pull
import Ricci5.KummerBianchiProfile

/-! # Expressing an arbitrary smooth coordinate array in smooth global sections -/
noncomputable section
open Bundle Manifold Set Filter Topology
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor.Multilinear
namespace Ricci5.Kummer.AxialGauge.Intrinsic
open RealGeometry
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open Metric (ball)
variable [FlatShape] {Ω ι : Type*} {ref : Metric}
open Matrix
namespace MetricAtlas
variable (a : MetricAtlas Ω ι ref)


theorem expand (w i x) (hx : x ∈ ball (0:X) a.R) (b : X → X)
    (hb : ∀ j, ContDiffAt ℝ ∞ (fun y => b y j) x) :
    ∃ (e : IX → Section ref) (q : IX → X → ℝ), (∀ j, ContDiffAt ℝ ∞ (q j) x) ∧
      ∀ᶠ y in 𝓝 x, a.read w i (∑ j, q j y • e j) y = b y := by
  choose e he using fun j => a.onto w i x hx (fun k => (1:Mx) k j)
  let F : X → Mx := fun y => Matrix.of fun j k => a.read w i (e k) y j
  have hF : F x = 1 := by ext j k; exact congrFun (he k) j
  have sm : Local.MatC ∞ F x := fun j k => a.smooth w i (e k) j x hx
  have d : IsUnit (F x).det := by rw [hF,det_one]; exact isUnit_one
  let q : IX → X → ℝ := fun j y => ((F y)⁻¹ *ᵥ b y) j
  refine ⟨e,q,fun j => ?_,?_⟩
  · exact ContDiffAt.sum (s := Finset.univ) (fun k _ =>
      (profile_inverse_smooth (A:=F) sm (isUnit_iff_ne_zero.mp d) j k).mul (hb k))
  filter_upwards [sm.unit d] with y hy
  have z : F y *ᵥ ((F y)⁻¹ *ᵥ b y) = b y := by
    rw [mulVec_mulVec,mul_nonsing_inv _ hy,one_mulVec]
  funext j
  refine Eq.trans ?_ (congrFun z j)
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- Only smoothness of the inverse near chart centres is needed for gluing. -/
def SmoothInverse : Prop :=
  ∀ w i, ContMDiffAt realModel 𝓘(ℝ,X) ∞ (a.chart w i).symm (a.chart w i 0)

theorem expansion_at (sm : a.SmoothInverse) (w i) (b : X → X)
    (hb : ∀ j, ContDiffAt ℝ ∞ (fun y => b y j) 0)
    (u : ∀ y : Resolved, TensorRSSpace 0 1 realModel y)
    (hu : ∀ x, x ∈ ball 0 a.R → ∃ v, a.read w i v x = b x ∧
      u (a.chart w i x) = atPoint ref (a.chart w i x) v) :
    ∃ (e : IX → Section ref) (f : IX → Resolved → ℝ),
      (∀ j, ContMDiffAt realModel 𝓘(ℝ,ℝ) ∞ (f j) (a.chart w i 0)) ∧
      ∀ᶠ y in 𝓝 (a.chart w i 0), u y = ∑ j, f j y • atPoint ref y (e j) := by
  have h0 := Metric.mem_ball_self (x:=(0:X)) a.pos
  obtain ⟨e,q,hq,z⟩ := a.expand w i 0 h0 b hb
  let F := a.chart w i
  have c : F.symm (F 0) = 0 := F.left_inv (a.source w i h0)
  refine ⟨e,fun j => q j ∘ F.symm,fun j => ?_,?_⟩
  · apply ContMDiffAt.comp _ _ (sm w i)
    rw [c]
    exact (hq j).contMDiffAt
  have near : Tendsto F.symm (𝓝 (F 0)) (𝓝 0) := by
    have h : Tendsto F.symm (𝓝 (F 0)) (𝓝 (F.symm (F 0))) := (sm w i).continuousAt.tendsto
    rwa [c] at h
  filter_upwards [near.eventually z, near.eventually (Metric.isOpen_ball.mem_nhds h0),
    F.open_target.mem_nhds (F.map_source (a.source w i h0))] with y hy hy' hey
  let x := F.symm y
  obtain ⟨v,hv,hvu⟩ := hu x hy'
  have eq : u (F x) = ∑ j, q j x • atPoint ref (F x) (e j) := by
    rw [hvu,(a.eq_iff w i x hy' v _).mp (hv.trans hy.symm),map_sum]
    simp_rw [map_smul]
    rfl
  have r : F x = y := F.right_inv hey
  rw [r] at eq
  exact eq

end MetricAtlas

end Ricci5.Kummer.AxialGauge.Intrinsic

