import Ricci5.KummerOrbitRingOrders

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
local instance instModeContractionTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

def modeContraction := zoom (0:C2) (1/8) (1/8)

theorem modeContraction_smooth : ContDiff ℝ ∞ modeContraction := zoom_smooth _ _ _

theorem modeContraction_maps :
    MapsTo modeContraction (closedBall (0:C2) 1) (closedBall 0 (1/8)) := by
  intro x hx
  rw [mem_closedBall_zero_iff]
  change ‖(0:C2) + (1/8:ℝ) • x‖ ≤ _
  rw [zero_add,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/8)]
  exact mul_le_of_le_one_right (by norm_num) (mem_closedBall_zero_iff.mp hx)

theorem modeContraction_inside {x : C2} (hx : x ∈ modeBall) :
    modeContraction x ∈ ball (0:C2) (1/4) :=
  closedBall_subset_ball (by norm_num : (1:ℝ)/8 < 1/4) (modeContraction_maps
    (closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 1) (ball_subset_closedBall hx)))

theorem modeContraction_self : MapsTo modeContraction modeBall modeBall :=
  fun _ hx => modeDisk_sub (ball_subset_closedBall (modeContraction_inside hx))

theorem CompactJets.pre_contract {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ι → C2 → E} {n : ℕ} (h : CompactJets F n) :
    CompactJets (fun i => F i ∘ modeContraction) n := by
  intro v x hx z hz
  have cv := (modeContraction_smooth.continuous.tendsto x).comp hz
  obtain ⟨φ,hφ,t⟩ := h v (modeContraction_self hx) (modeContraction ∘ z) cv
  refine ⟨φ,hφ,?_⟩
  exact JetCluster.comp (f:=fun _ => modeContraction) (p:=F ∘ v ∘ φ) t
    (JetCluster.fixed (modeContraction_smooth.contDiffAt.of_le (by simp)) (hz.comp hφ.tendsto_atTop))

theorem contract_closed {V : C2 → Two} (h : FlatSystem 0 modeBall V) :
    FlatSystem 0 modeBall (V ∘ modeContraction) := by
  intro x hx
  obtain ⟨s,c,_⟩ := h _ (modeContraction_self hx)
  refine ⟨s.comp x modeContraction_smooth.contDiffAt,?_,fderiv_const_apply _⟩
  have df : fderiv ℝ (V ∘ modeContraction) x = (1/8:ℝ) • fderiv ℝ V (modeContraction x) := by
    rw [fderiv_comp x (s.differentiableAt (by simp)) (modeContraction_smooth.differentiable (by simp) x)]
    apply ContinuousLinearMap.ext
    intro v
    rw [ContinuousLinearMap.comp_apply,modeContraction,zoom_deriv]
    change fderiv ℝ V _ ((1/8:ℝ) • v) = _
    rw [map_smul]
    rfl
  let A := ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ C2 ℝ (n:=2)
  change A (fderiv ℝ V (modeContraction x)) = 0 at c
  change A (fderiv ℝ (V ∘ modeContraction) x) = 0
  rw [df,map_smul,c,smul_zero]

theorem contract_mass {V : C2 → Two} (h : FlatSystem 0 modeBall V) {K : ℝ}
    (bd : DiskMassBound (1/8) V K) :
    ballEnergy 1 (V ∘ modeContraction) ≤ (((1/8:ℝ)*(1/8))^2)⁻¹ * K :=
  (scaled_row_energy (by norm_num : (0:ℝ) < 1/8) (by norm_num) modeContraction_maps
    (B:=V) (fun x hx => (h x (closedBall_subset_ball (by norm_num : (1:ℝ)/8 < 1/2) hx)).1)
    []).trans (mul_le_mul_of_nonneg_left bd.2 (by positivity))


variable {ι : Type} {B : ι → C2 → ChartTriple} {V : ι → C2 → Two} {G : ℝ}

def modePairField (B : C2 → ChartTriple) (V : C2 → Two) :=
  fun x => coreProduct (B x,V x)

/-- A nonzero right side with compact spatial jets is allowed. -/
theorem mode_pair_interior
    (mem : ∀ i x, x ∈ modeBall → B i x ∈ unitRegion G)
    (sm : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (B i) x)
    (cb : ∀ n, CompactJets B n)
    (cl : ∀ i, FlatSystem 0 modeBall (V i))
    (src : ∀ n, CompactJets (fun i => modePairField (B i) (V i)) n)
    {L : ℝ} (lp : 0 ≤ L) (seed : ∀ i, ballEnergy 1 (V i) ≤ L)
    (integ : ∀ i, IntegrableOn (fun x => ‖V i x‖^2) (closedBall (0:C2) 1) windowHaar) :
    ∀ n, CompactJets V n := by
  let Y : ι → C2 → ChartTriple := fun i x _ => V i x
  have closed (i) : RowsClosed (Y i) := fun _ => cl i
  obtain ⟨sys,ps⟩ := core_system mem sm cb Y closed
  have base : UniformMass Y 0 := by
    intro a ha
    refine ⟨L,lp,?_⟩
    intro i l _ hl
    have e : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    have nv (x) : ‖Y i x‖ = ‖V i x‖ := le_antisymm
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => le_rfl)
      (norm_le_pi_norm (Y i x) 0)
    simp only [jetList,massOf,Pi.one_apply,one_pow,one_mul,nv]
    exact (setIntegral_mono_set (integ i) (ae_of_all _ fun _ => sq_nonneg _)
      (Eventually.of_forall (closedBall_subset_closedBall (by linarith [ha.2] : a ≤ 1)))).trans (seed i)
  let f := fun i => applyTriple (coreSymbol ∘ B i) (Y i)
  have sf (i x) (hx : x ∈ modeBall) : ContDiffAt ℝ ∞ (f i) x :=
    applyTriple_reg (sys.reg i x hx) ((closed i).reg x hx)
  have bound (n) : UniformMass f n := by
    have k : CompactJets f n := src n
    exact (k.sup (fun i x hx => (sf i x hx).contDiffWithinAt)).mass sf
  intro n
  have t := (sys.linear base (bound (n+4)) (ps _)).compact
    (fun i x hx => ((closed i).reg x hx).contDiffWithinAt)
  let L : ChartTriple →L[ℝ] Two := ContinuousLinearMap.proj 0
  exact t.post L.contDiff

theorem contract_integrable {V : C2 → Two} (h : FlatSystem 0 modeBall V) :
    IntegrableOn (fun x => ‖(V ∘ modeContraction) x‖^2) (closedBall (0:C2) 1) windowHaar := by
  have c : ContinuousOn (V ∘ modeContraction) (closedBall (0:C2) 1) := by
    intro x hx
    have w : modeContraction x ∈ modeBall :=
      closedBall_subset_ball (by norm_num : (1:ℝ)/8 < 1/2) (modeContraction_maps hx)
    exact ((h _ w).1.continuousAt.comp modeContraction_smooth.continuous.continuousAt).continuousWithinAt
  exact (c.norm.pow 2).integrableOn_compact (isCompact_closedBall _ _)

end Ricci5.Kummer.Forms.IndependentMarking
