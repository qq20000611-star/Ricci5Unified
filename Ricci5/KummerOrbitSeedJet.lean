import Ricci5.KummerOrbitCapSeed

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


theorem constant_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : List C2} (ne : l ≠ []) (c : E) : jetList l (fun _ => c) = 0 := by
  cases l with
  | nil => contradiction
  | cons v l =>
    rw [jetList,show along v (fun _ => c) = 0 by funext z;simp [along],jet_zero]

theorem cap_seed_jet (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (det : M.densityClose) {A : Mat} (hn : A * intersection p * Aᵀ = 1)
    (b : Tip) (u : Bool) [Nonempty (ChartIndex.cap b u).domain]
    (o : C2) (r t : ℝ) (j : Fin 3) {x : C2} (hx : x ∈ M.zoomDomain (.cap b u) o r t) :
    let F := M.zoomSeed (.cap b u) o r t A j
    ContDiffAt ℝ ∞ F x ∧ ∀ l : List C2, l ≠ [] →
      ‖jetList l F x‖ ≤ 2 * ‖jetList l (capRadial (M.tip b).scale o r t) x‖ := by
  intro F
  obtain ⟨v,w,bw,e⟩ := M.cap_seed_affine h det hn b u o r t j
  let D := capRadial (M.tip b).scale o r t
  let V : C2 → Period := fun _ => v
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight w
  have ge : F =ᶠ[𝓝 x] V + L ∘ D := by
    filter_upwards [(M.zoomDomain_open (.cap b u) o r t).mem_nhds hx] with z hz
    exact e z hz
  have sm : ContDiffAt ℝ ∞ D x :=
    (((capD_smooth _ (M.tip b).scale.hS).comp (zoom_smooth o r t)).sub contDiff_const).contDiffAt
  have vs : ContDiffAt ℝ ∞ V x := contDiffAt_const
  have ls := L.contDiff.contDiffAt.comp x sm
  refine ⟨(vs.add ls).congr_of_eventuallyEq ge,?_⟩
  intro l ne
  rw [(jet_germ l ge).self_of_nhds,jet_add l vs ls,jet_linear l L sm,
    show jetList l V = 0 from constant_jet ne v,Pi.zero_apply,zero_add]
  change ‖jetList l D x • w‖ ≤ 2*‖jetList l D x‖
  rw [norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_right bw (norm_nonneg _)

theorem cap_radial_off (P : BackgroundScale) (o : C2) (r t : ℝ) {x : C2}
    (hx : radiusSq (zoom o r t x) ∉ Icc P.S (2*P.S)) (l : List C2) :
    jetList l (capRadial P o r t) x = 0 := by
  have op := (isClosed_Icc (a:=P.S) (b:=2*P.S)).isOpen_compl.preimage
    (radiusSq_continuous.comp (zoom_smooth o r t).continuous)
  have e : capRadial P o r t =ᶠ[𝓝 x] 0 := by
    filter_upwards [op.mem_nhds hx] with z hz
    change radiusSq (zoom o r t z) ∉ Icc P.S (2*P.S) at hz
    change Radial.density P.a P.S (radiusSq (zoom o r t z)) - 1 = 0
    apply sub_eq_zero.mpr
    rcases lt_or_ge (radiusSq (zoom o r t z)) P.S with a|a
    · exact density_one_inner P.hS a.le
    · exact density_one_outer P.hS (le_of_not_ge fun k => hz ⟨a,k⟩)
  rw [(jet_germ l e).self_of_nhds,jet_zero];rfl

end Ricci5.Kummer.Forms.IndependentMarking
