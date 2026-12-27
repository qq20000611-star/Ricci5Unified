import Ricci5.KummerOrbitB1Connection
import Ricci5.KummerOrbitExceptionalHarmonicWindow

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
local instance instOrbitB1KernelTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

/-! The harmonic and TT equations in physical length units. -/
open QuatCalc
namespace Length
variable {l : ℝ}

theorem normal {B : ChartTriple} {U : Two} (h : WedgeNormal B U) (l : ℝ) :
    WedgeNormal (expand l B) U := by
  intro j
  change formPfCross (l^2 • B j) U = 0
  simpa only [one_smul,h j,mul_zero] using cross_scale (B j) U (l^2) 1

omit flatShapeData in
theorem restore (hl : 0 < l) (B : C2 → ChartTriple) (W : C2 → Two) (v : Period) :
    restoredForm (expand l ∘ B) W ((l^2)⁻¹ • v) = restoredForm B W v := by
  have r (t : ℝ) (X : Two) : ((l^2)⁻¹ * t) • (l^2 • X) = t • X := by
    rw [smul_smul, mul_comm _ t,mul_assoc, inv_mul_cancel₀ (pow_pos hl 2).ne',mul_one]
  funext z
  simp only [restoredForm,Pi.add_apply,Function.comp_apply,expand,tripleMap,LinearMap.coe_mk,
    AddHom.coe_mk,Pi.smul_apply,smul_eq_mul,r]

structure PhysicalWindow (l : ℝ) (B : C2 → ChartTriple) (Γ : C2 → Connection)
    (H F : Tip → C2 → Two) : Prop where
  flat : ∀ x ∈ modeBall, Mode.RicciFlatAt (expand l ∘ B) Γ x
  metric : ∀ x ∈ modeBall, ∀ v w, patchMetric (expand l ∘ B) x v w =
    l^2 * patchMetric B x v w
  operator : ∀ x ∈ modeBall, ∀ i, patchOp (expand l ∘ B) i x = patchOp B i x
  harmonic : ∀ b, ∀ x ∈ modeBall, HarmonicAt (expand l ∘ B) Γ (H b) x
  projection : ∀ b, ∀ x ∈ modeBall, normalPart (expand l (B x)) (H b x) = F b x
  kernel : ∀ b, ∀ x ∈ modeBall,
    Mode.ClosedTwoAt (F b) x ∧ Mode.KernelAt (expand l ∘ B) Γ (F b) x
  tensor : ∀ b j, ∀ x ∈ modeBall,
    Mode.tensor (expand l ∘ B) (F b) j x = Mode.tensor B (F b) j x

variable {M : IndependentMarking} {A : Mat} {u : ℕ → SmoothPotentialTriple}
  {s : ModeSite} {X : Tip → Resolved → Two} {Γ : C2 → Connection} {F : Tip → C2 → Two}

theorem physical (w : HarmonicWindow M A u X s Γ F) (hl : 0 < l) :
    PhysicalWindow l (s.triple M A u) Γ (s.full M A u F) F := by
  let B := s.triple M A u
  let V := expand l ∘ B
  have atB (x) (hx : x ∈ modeBall) : localData B Γ x :=
    ⟨(w.flat x hx).data,fun i => (contDiffAt_pi.mp
      (w.regular.contDiffAt (isOpen_ball.mem_nhds hx)) i).of_le (by norm_num)⟩
  have atV (x) (hx : x ∈ modeBall) : Mode.RicciFlatAt V Γ x :=
    ricci ((isOpen_ball.eventually_mem hx).mono atB) hl
  have normV (b x) (hx : x ∈ modeBall) : WedgeNormal (V x) (F b x) := by
    rw [←w.projection b x hx]
    exact normal (normalPart_orth (w.flat x hx).data.patch.unit _) _
  have ker (b x) (hx : x ∈ modeBall) : Mode.KernelAt V Γ (F b) x := by
    refine Mode.kernel_of_closed ⟨?_,(w.kernel b x hx).1.1⟩
    filter_upwards [isOpen_ball.eventually_mem hx] with z hz
    have c := (w.kernel b z hz).1
    have a := (atV z hz).data
    exact ⟨a.patch,a.sign,normV b z hz,c.1.differentiableAt (by simp),c.2⟩
  have full (b) : s.full M A u F b =
      restoredForm V (F b) ((l^2)⁻¹ • M.seedMoment A u b) :=
    (restore hl _ _ _).symm
  refine ⟨atV,fun x hx => metric (atB x hx).1.patch.unit hl,
    fun x hx => operator (atB x hx).1.patch.unit hl,?_,?_,
    fun b x hx => ⟨(w.kernel b x hx).1, ker b x hx⟩,?_⟩
  · intro b x hx
    rw [full]
    exact restored_harmonic ((isOpen_ball.eventually_mem hx).mono fun z hz => (atV z hz).data)
      ((isOpen_ball.eventually_mem hx).mono fun z hz => (w.kernel b z hz).1) (ker b x hx) _
  · intro b x hx
    rw [full]
    change normalPart (V x) (F b x + tripleMap (V x) _) = _
    rw [normalPart,restored_coordinates (atV x hx).data.patch.unit (normV b x hx),add_sub_cancel_right]
  · intro b j x hx
    simp only [Mode.tensor,Mode.twist,patchOp,Function.comp_apply]
    rw [operator (w.flat x hx).data.patch.unit hl]

end Length

end Ricci5.Kummer.Forms.IndependentMarking
