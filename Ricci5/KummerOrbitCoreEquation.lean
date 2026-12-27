import Ricci5.KummerOrbitTensorOrders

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
local instance instCoreEquationTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

open QuatCalc

def coreSymbol (B : ChartTriple) := coupledSymbol B 0
def coreProduct (z : ChartTriple × Two) := coreSymbol z.1 (fun _ => z.2)

theorem coreSymbol_smooth : ContDiff ℝ ∞ coreSymbol :=
  by
    let _ := two_finite
    apply contDiff_clm_apply_iff.mpr
    intro Y
    apply contDiff_pi.mpr
    intro j
    simp only [coreSymbol,coupledSymbol_apply]
    simp only [balanceVariation,map_zero,_root_.zero_apply,add_zero,smul_zero]
    exact (crossRow j Y).contDiff

theorem coreProduct_smooth : ContDiff ℝ ∞ coreProduct := by
  have h : ContDiff ℝ ∞ (fun z : ChartTriple × Two => fun _ : Fin 3 => z.2) :=
    contDiff_pi.mpr fun _ => contDiff_snd
  exact (coreSymbol_smooth.comp contDiff_fst).clm_apply h

theorem coreProduct_eval (B : ChartTriple) (V : Two) (j k : Fin 3) :
    coreProduct (B,V) j k = axisCross V (B k) := by
  rw [coreProduct,coreSymbol,coupledSymbol_apply,axisCross_apply]
  simp only [balanceVariation,map_zero,_root_.zero_apply,add_zero,smul_zero]
  rfl

theorem core_equation {B C : ChartTriple} {U V : Two} {δ : ℝ}
    (dp : 0 < δ) (h : WedgeNormal B U) (g : WedgeNormal C V) :
    coreProduct (B,U-V) = coreProduct (δ⁻¹ • (C-B),δ • V) := by
  funext j k
  have l : axisCross U (B k) = 0 := by rw [axisCross_apply,cross_commute,h k]
  have r : axisCross V (C k) = 0 := by rw [axisCross_apply,cross_commute,g k]
  rw [coreProduct_eval,coreProduct_eval,map_sub,_root_.sub_apply,l,Pi.smul_apply,Pi.sub_apply,
    map_smul,map_smul,_root_.smul_apply,inv_smul_smul₀ dp.ne',map_sub,r]

variable {ι : Type} {B : ι → C2 → ChartTriple} {G : ℝ}

theorem core_system
    (mem : ∀ i x, x ∈ modeBall → B i x ∈ unitRegion G)
    (sm : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (B i) x)
    (cb : ∀ n, CompactJets B n) (Y : ι → C2 → ChartTriple) (cl : ∀ i, RowsClosed (Y i)) :
    InteriorSystem (fun i => coreSymbol ∘ B i) Y ∧
    ∀ n, UniformJetSup (fun i => coreSymbol ∘ B i) n := by
  have ps (n) : UniformJetSup (fun i => coreSymbol ∘ B i) n :=
    ((cb n).post coreSymbol_smooth).sup fun i x hx =>
      (coreSymbol_smooth.contDiffAt.comp x (sm i x hx)).contDiffWithinAt
  obtain ⟨ε,ep,L,cp,neg,fit⟩ := scale_kernel_compact G
  exact ⟨InteriorSystem.of_rows cp neg
    (fun i x hx => fit (B i x) 0 (by rw [add_zero];exact mem i x hx) (by simpa using ep.le))
    (ps 1) (fun i x hx => coreSymbol_smooth.contDiffAt.comp x (sm i x hx)) cl,ps⟩


variable {δ : ι → ℝ} {C : ι → C2 → ChartTriple} {U V : ι → C2 → Two}

theorem core_gap_estimate
    (dp : ∀ i, 0 < δ i) (mem : ∀ i x, x ∈ modeBall → B i x ∈ unitRegion G)
    (sm : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (B i) x)
    (cb : ∀ n, CompactJets B n)
    (cd : ∀ n, CompactJets (fun i => (δ i)⁻¹ • (C i - B i)) n)
    (cv : ∀ n, CompactJets (fun i => (δ i) • V i) n)
    (hu : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (U i) x ∧ extDeriv (U i) x = 0 ∧
      WedgeNormal (B i x) (U i x))
    (hv : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (V i) x ∧ extDeriv (V i) x = 0 ∧
      WedgeNormal (C i x) (V i x))
    {L : ℝ} (lp : 0 ≤ L) (seed : ∀ i, ∀ ρ ∈ Ioo (0:ℝ) (1/2),
      (∫ x in closedBall (0:C2) ρ, ‖U i x - V i x‖^2 ∂windowHaar) ≤ L) :
    ∀ n, CompactJets (fun i => U i - V i) n := by
  let Y : ι → C2 → ChartTriple := fun i x _ => U i x - V i x
  have cl (i) : RowsClosed (Y i) := by
    intro j x hx
    obtain ⟨a,b,_⟩ := hu i x hx
    obtain ⟨c,d,_⟩ := hv i x hx
    have u : Mode.ClosedTwoAt (U i) x := ⟨a.of_le (by simp),b⟩
    have v : Mode.ClosedTwoAt (V i) x := ⟨c.of_le (by simp),d⟩
    exact ⟨a.sub c,(u.sub v).2,fderiv_const_apply _⟩
  obtain ⟨sys,ps⟩ := core_system mem sm cb Y cl
  have base : UniformMass Y 0 := by
    intro a ha
    refine ⟨L,lp,?_⟩
    intro i l _ hl
    have e : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    have nv (x) : ‖Y i x‖ = ‖U i x - V i x‖ := le_antisymm
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => le_rfl)
      (norm_le_pi_norm (Y i x) 0)
    simp only [jetList,massOf,Pi.one_apply,one_pow,one_mul,nv]
    exact seed i a ha
  let f := fun i => applyTriple (coreSymbol ∘ B i) (Y i)
  have sf (i x) (hx : x ∈ modeBall) : ContDiffAt ℝ ∞ (f i) x :=
    applyTriple_reg (sys.reg i x hx) ((cl i).reg x hx)
  have src (n) : UniformMass f n := by
    have h : CompactJets f n := by
      apply (((cd n).prod (cv n)).post coreProduct_smooth).congr
      intro i x hx
      exact core_equation (dp i) (hu i x hx).2.2 (hv i x hx).2.2
    exact (h.sup (fun i x hx => (sf i x hx).contDiffWithinAt)).mass sf
  intro n
  have t := (sys.linear base (src (n+4)) (ps _)).compact
    (fun i x hx => ((cl i).reg x hx).contDiffWithinAt)
  let P : ChartTriple →L[ℝ] Two := ContinuousLinearMap.proj 0
  exact t.post P.contDiff

end Ricci5.Kummer.Forms.IndependentMarking
