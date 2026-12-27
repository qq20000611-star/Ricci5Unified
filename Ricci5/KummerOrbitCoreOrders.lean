import Ricci5.KummerCoreArithmetic
import Ricci5.KummerOrbitCoreShift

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
local instance instCoreOrdersTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

structure CoreSection (d D B ε L F J : ℝ) where
  patch : ScalePatch d D B ε
  b : Tip
  j : Bool
  V : C2 → Two
  inner : patch.b.InCore b j
  reg : ContDiffOn ℝ ∞ V modeBall ∧ ∀ x ∈ modeBall,
    extDeriv V x = 0 ∧ WedgeNormal (patch.exactFrame x) (V x)
  mass : ∀ ρ ∈ Ioo (0:ℝ) (1/2),
    (∫ x in closedBall (0:C2) ρ, ‖V x‖^2 ∂windowHaar) ≤ L*((patch.b.a^2)⁻¹)^2
  err : ∀ ρ ∈ Ioo (0:ℝ) (1/2),
    (∫ x in closedBall (0:C2) ρ, ‖patch.b.coreForm b x - V x‖^2 ∂windowHaar) ≤ F
  shift : ‖matrixAct patch.b.A - ContinuousLinearMap.id ℝ ChartTriple‖ ≤ J*patch.b.a^2

variable {d D B ε L F J : ℝ}

def CoreSection.asNormal (z : CoreSection d D B ε L F J) : NormalSection d D B ε L :=
  ⟨z.patch,z.V,(z.patch.b.a^2)⁻¹,inv_pos.mpr (pow_pos z.patch.b.ha _),z.reg,z.mass⟩

def CoreSection.formError (z : CoreSection d D B ε L F J) :=
  z.patch.b.a^2 • (z.patch.b.coreForm z.b - z.V)

def CoreSection.tensorError (z : CoreSection d D B ε L F J) :=
  coreTensorGap z.patch.b.bare z.patch.exactFrame (z.patch.b.coreForm z.b) z.V (z.patch.b.a^2)

theorem core_section_orders (hd : 0 < d) (hD : 0 < D) (B : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ L F J : ℝ, 0 ≤ L → 0 ≤ F → 0 ≤ J →
      ∀ r ∈ Ioo (0:ℝ) (1/2), ∀ k, ∃ T : ℝ, 0 ≤ T ∧
      ∀ z : CoreSection d D B ε L F J, ModeBound z.formError r k (T*z.patch.b.a^2) ∧
        ModeBound z.tensorError r k (T*z.patch.b.a^2) := by
  obtain ⟨η,hp,frm⟩ := core_frame_list hd hD B
  obtain ⟨ρ,rp,nm⟩ := normal_compact_orders hd hD B
  obtain ⟨τ,G,tp,ef⟩ := frame_compact_orders hd hD B
  let ε := min η (min ρ τ)
  have le : ε ≤ η := min_le_left _ _
  obtain ⟨cn,efit⟩ := ef ε ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨H,_,bd⟩ := ScaleChart.raw_bounds (D:=D) hd 0
  refine ⟨ε,lt_min hp (lt_min rp tp),?_⟩
  intro L F J lp fp jp
  let I := CoreSection d D B ε L F J
  let z : I → ScalePatch d D B ε := CoreSection.patch
  let δ := fun i : I => (z i).b.a^2
  let W := fun i : I => (z i).b.bare
  let C := fun i : I => (z i).exactFrame
  let U := fun i : I => (z i).b.coreForm i.b
  let V : I → C2 → Two := CoreSection.V
  have p (i : I) : 0 < δ i := pow_pos (z i).b.ha _
  have up (i : I) : δ i ≤ 1 := pow_le_one₀ (z i).b.ha.le
    ((z i).small.1.trans core_le_one)
  have sw (i : I) (x) (_ : x ∈ modeBall) : ContDiffAt ℝ ∞ (W i) x := (z i).b.bare_smooth x
  have sc (i : I) (x) (hx : x ∈ modeBall) : ContDiffAt ℝ ∞ (C i) x :=
    (z i).frame_regular.contDiffAt (isOpen_ball.mem_nhds hx)
  have sv (i : I) (x) (hx : x ∈ modeBall) : ContDiffAt ℝ ∞ (V i) x :=
    i.reg.1.contDiffAt (isOpen_ball.mem_nhds hx)
  have wc (n) : CompactJets W n :=
    (((ScaleChart.bare_uniform hd n).reindex (fun i : I => (z i).b))).compact
      (fun i x hx => (sw i x hx).contDiffWithinAt)
  have cc (n) : UniformJetSup C n := ((cn n).sup (fun i => i.frame_regular)).reindex z
  have wf (i : I) (x) (hx : x ∈ modeBall) : W i x ∈ unitRegion H :=
    i.inner.region hx (bd _ x hx [] (by simp [Short]) le_rfl)
  have dc : InteriorList δ (fun i => C i - W i) := frm ε le z jp (fun i => i.shift)
  have sd (i : I) (x) (hx : x ∈ modeBall) : ContDiffAt ℝ ∞ (C i - W i) x :=
    (sc i x hx).sub (sw i x hx)
  have cd (n) : CompactJets (fun i => (δ i)⁻¹ • (C i - W i)) n :=
    (dc.normalized p sd n).compact fun i x hx => ((sd i x hx).const_smul (δ i)⁻¹).contDiffWithinAt
  have cv (n) : CompactJets (fun i => δ i • V i) n := by
    have h := nm ε ((min_le_right _ _).trans (min_le_left _ _)) L lp n
    have e : (fun i : I => δ i • V i) = fun i : I => i.asNormal.δ⁻¹ • i.asNormal.V := by
      funext i
      change δ i • V i = (δ i)⁻¹⁻¹ • V i
      rw [inv_inv]
    rw [e]
    exact fun v => h (fun k => (v k).asNormal)
  have ce := core_gap_estimate (U:=U) (V:=V) (C:=C) p wf sw wc cd cv
    (fun i => i.inner.reg) (fun i x hx => ⟨sv i x hx,i.reg.2 x hx⟩) fp (fun i => i.err)
  have join (i : I) (x) (hx : x ∈ modeBall) :
      C i x ∈ unitRegion (max G H) ∧ W i x ∈ unitRegion (max G H) := by
    have grow {S T : ℝ} (le : S ≤ T) {Y : ChartTriple} (h : Y ∈ unitRegion S) : Y ∈ unitRegion T :=
      ⟨⟨⟨closedBall_subset_closedBall le h.1.1.1,h.1.1.2⟩,h.1.2⟩,h.2⟩
    exact ⟨grow (le_max_left _ _) (efit (z i) x hx),grow (le_max_right _ _) (wf i x hx)⟩
  intro r hr k
  obtain ⟨⟨A,ap,a⟩,⟨T,_,t⟩⟩ := core_tensor_post (U:=U) p up join sc sv sw
    (fun i x hx => (i.inner.reg x hx).1) cc cv (dc.reverse_sub sc sw) ce r hr k
  refine ⟨max A T,le_max_of_le_left ap,?_⟩
  intro i
  exact ⟨ModeBound.mono (a i) (mul_le_mul_of_nonneg_right (le_max_left _ _) (p i).le),
    ModeBound.mono (t i) (mul_le_mul_of_nonneg_right (le_max_right _ _) (p i).le)⟩

end Ricci5.Kummer.Forms.IndependentMarking
