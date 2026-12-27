import Ricci5.KummerCutoffPrimitive
import Ricci5.KummerSurfaceWeight
import Ricci5.KummerScalarCoordinates
import Ricci5.KummerRealTangent

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! At fixed exceptional period, a change in the gluing cutoff has a
single smooth potential on the resolution. The logarithmic terms cancel
in each cap, and the normalization makes the potential zero on the flat
exterior. -/
noncomputable section
open Set Filter Topology Function
open scoped Manifold
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight Radial RadialHodge

def cutoffPotential (P Q : BackgroundScale) (y : Resolved) : ℝ := by
  classical
  exact if y ∈ exterior (cutoffHeight P Q) then 0
    else cutoffDifference P Q (base (blowdown y) ^ 2)

variable {P Q : BackgroundScale}

theorem cutoffPotential_in_cap (a : Q.a = P.a) (b : Tip) (s : Bool) (q : affineDomain) :
    cutoffPotential P Q (chartParam b s q) =
      capPotential Q.a Q.S q.val - capPotential P.a P.S q.val - cutoffConstant P Q := by
  classical
  rw [← cutoffDifference_cap a]
  unfold cutoffPotential
  split_ifs with he
  · exact (cutoffDifference_zero a
      (exterior_cap_flat (cutoffHeight_fit P Q) b s q he).le).symm
  rw [base_near b (param_mem b s q).1.le, (cap_radius_data b s q).2]

theorem cutoffPotential_cap_germ (a : Q.a = P.a) {y : Resolved}
    (F : SurfaceFrame y) {b : Tip} {s : Bool} (hi : F.index = .cap b s) :
    inCoordinates F (cutoffPotential P Q) =ᶠ[𝓝 F.parameter.val]
      fun z => capPotential Q.a Q.S z - capPotential P.a P.S z - cutoffConstant P Q := by
  rcases F with ⟨i,q,hy⟩
  change i = .cap b s at hi
  subst i
  let : Nonempty (ChartIndex.cap b s).domain := ⟨q⟩
  filter_upwards [affineDomain_open.mem_nhds q.property] with z hz
  change cutoffPotential P Q ((ChartIndex.cap b s).chart.symm z) = _
  rw [(ChartIndex.cap b s).chart_symm_param ⟨z,hz⟩]
  exact cutoffPotential_in_cap a b s ⟨z,hz⟩

theorem cutoffPotential_exterior_germ {y : Resolved} (F : SurfaceFrame y)
    (hy : y ∈ exterior (cutoffHeight P Q)) :
    inCoordinates F (cutoffPotential P Q) =ᶠ[𝓝 F.parameter.val] fun _ => 0 := by
  have he : F.chart.symm F.parameter.val ∈ exterior (cutoffHeight P Q) := by
    rwa [frame_inverse_parameter F]
  filter_upwards [(F.chart.symm.continuousAt (frame_parameter_mem_target F)).preimage_mem_nhds
    ((exterior_open _).mem_nhds he)] with z hz
  change F.chart.symm z ∈ exterior (cutoffHeight P Q) at hz
  simp [inCoordinates, cutoffPotential, hz]

theorem cutoffPotential_germ (a : Q.a = P.a) {y : Resolved} (F : SurfaceFrame y)
    (h : y ∈ F.index.active (cutoffHeight P Q)) :
    ∃ c : ℝ, inCoordinates F (cutoffPotential P Q) =ᶠ[𝓝 F.parameter.val]
      fun z => Q.potential F.index z - P.potential F.index z - c := by
  rcases F with ⟨i,q,hq⟩
  cases i with
  | window t =>
    refine ⟨0, ?_⟩
    simpa only [BackgroundScale.potential, sub_self] using
      cutoffPotential_exterior_germ (P:=P) (Q:=Q) (y:=y) ⟨.window t,q,hq⟩ h
  | cap b s =>
    exact ⟨cutoffConstant P Q, cutoffPotential_cap_germ a (y:=y) ⟨.cap b s,q,hq⟩ (b:=b) (s:=s) rfl⟩

theorem cutoffPotential_smooth (a : Q.a = P.a) :
    ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) (cutoffPotential P Q) := by
  intro y
  obtain ⟨i,q,hq,ha⟩ := active_charts_cover (cutoffHeight_fit P Q) y
  let F : SurfaceFrame y := ⟨i,q,hq⟩
  obtain ⟨c,germ⟩ := cutoffPotential_germ a F ha
  have hs : ContDiffAt ℝ (⊤ : ℕ∞) (inCoordinates F (cutoffPotential P Q)) (F.chart y) := by
    rw [F.value]
    exact (((Q.potential_smooth F.index).sub (P.potential_smooth F.index)).sub
      (contDiff_const (c:=c))).contDiffAt.congr_of_eventuallyEq germ
  have hc := (realChart_smooth F).contMDiffAt (F.chart.open_source.mem_nhds F.in_source)
  apply (hs.contMDiffAt.comp y hc).congr_of_eventuallyEq
  filter_upwards [F.chart.open_source.mem_nhds F.in_source] with z hz
  simp only [inCoordinates, comp_apply, F.chart.left_inv hz]

end Ricci5.Kummer.RealGeometry
