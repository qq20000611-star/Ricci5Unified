import Ricci5.KummerOrbitB1Dilation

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
local instance instOrbitB1ConnectionTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

/-! The physical metric and its normalized expression have the same connection. -/
open QuatCalc

namespace Length
variable {B : C2 → ChartTriple} {l : ℝ} {Γ : C2 → Connection} {p : C2}

def localData (B : C2 → ChartTriple) (Γ : C2 → Connection) (p : C2) :=
  Mode.ChartData B Γ p ∧ ∀ i, ContDiffAt ℝ 3 (fun z => B z i) p

theorem levi (h : ∀ᶠ z in 𝓝 p, localData B Γ z) (hl : 0 < l) :
    LeviAt (patchMetric (expand l ∘ B)) p (Γ p) := by
  have a := h.self_of_nhds.1.patch
  have scale (v w) : patchMetric (expand l ∘ B) p v w = l^2 * patchMetric B p v w :=
    metric a.unit hl v w
  have d (u v w) : rate (patchMetric (expand l ∘ B)) p u v w =
      l^2 * rate (patchMetric B) p u v w := by
    have e : (fun z => patchMetric (expand l ∘ B) z v w) =ᶠ[𝓝 p]
        (l^2 • fun z => patchMetric B z v w) :=
      h.mono fun z hz => metric hz.1.patch.unit hl v w
    have r : DifferentiableAt ℝ (fun z => patchMetric B z v w) p :=
      (a.regular v w).differentiableAt (by simp)
    rw [rate,e.fderiv_eq,(r.hasFDerivAt.const_smul (l^2)).fderiv]
    rfl
  refine ⟨a.levi.torsion,?_,?_⟩
  · intro x y z
    rw [d,scale,scale,a.levi.compatible,mul_add]
  · intro x y z
    rw [scale,a.levi.formula,koszul,koszul,d,d,d]
    ring

theorem data (h : ∀ᶠ z in 𝓝 p, localData B Γ z) (hl : 0 < l) :
    Mode.ChartData (expand l ∘ B) Γ p := by
  let V := expand l ∘ B
  have reg (q) (hq : localData B Γ q) (i) :
      ContDiffAt ℝ 3 (fun z => V z i) q := (hq.2 i).const_smul (l^2)
  have cl (q) (hq : localData B Γ q) (i) :
      Mode.ClosedTwoAt (fun z => V z i) q := (hq.1.closed i).smul (l^2)
  have near : ∀ᶠ q in 𝓝 p, QuaternionPatch V q :=
    h.mono fun q hq => quaternionPatch_of_closed (reg q hq) (unit hq.1.patch.unit hl)
      (fun i => (cl q hq i).2)
  have qa := near.self_of_nhds
  have hp := h.self_of_nhds
  obtain ⟨G,lc,par⟩ := patch_parallel (reg p hp) near
  have e := LeviAt.unique lc (levi h hl) qa.positive
  subst G
  exact ⟨⟨qa,lc,hp.1.patch.regularConnection,fun i => funext fun v => funext fun w =>
    patch_nijenhuis (reg p hp) near i v w,par,fun i _ hy => covariant_quat qa i (par i) hy⟩,
    (sign hp.1.patch.unit hl).trans hp.1.sign, cl p hp⟩

theorem ricci (h : ∀ᶠ z in 𝓝 p, localData B Γ z) (hl : 0 < l) :
    Mode.RicciFlatAt (expand l ∘ B) Γ p :=
  Mode.ricciFlatAt (h.eventually_nhds.mono fun _ hz => data hz hl)

end Length

end Ricci5.Kummer.Forms.IndependentMarking
