import Ricci5.KummerOrbitExceptionalKernelAtlas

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

open QuatCalc Mode
variable {B : C2 → ChartTriple} {Γ : C2 → Connection} {p : C2} {F G : C2 → Two}

theorem fundamental_nabla (h : ∀ᶠ z in 𝓝 p, Mode.ChartData B Γ z)
    (j : Fin 3) (x y z : C2) : nabla Γ (alt (fun q => B q j)) p x y z = 0 := by
  have e : alt (fun q => B q j) =ᶠ[𝓝 p] Mode.twist (patchOp B j) (patchMetric B) := by
    filter_upwards [h] with q hq
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro w
    change B q j ![v,w] = tripleMetric (B q) (quatField (B q) j v) w
    rw [hq.patch.fundamental,signedForm,hq.sign,one_smul]
  have s := h.self_of_nhds.patch
  have law := nabla_twist (I:=patchOp B j) (metric_twice s.toQuaternionPatch).reg
    (fun v => (s.operators j v).differentiableAt (by simp)) (s.parallel j) x y z
  rw [metric_parallel s] at law
  have t : (fun q => alt (fun q => B q j) q y z) =ᶠ[𝓝 p]
      (fun q => Mode.twist (patchOp B j) (patchMetric B) q y z) :=
    e.mono fun q eq => by dsimp only; rw [eq]
  unfold nabla rate
  rw [t.fderiv_eq,e.eq_of_nhds]
  exact law

theorem nabla_add_multiple (hf : Mode.ClosedTwoAt F p) (hg : Mode.ClosedTwoAt G p)
    (c : ℝ) (x y z : C2) :
    nabla Γ (alt (F + c • G)) p x y z =
      nabla Γ (alt F) p x y z + c * nabla Γ (alt G) p x y z := by
  have e (u v q : C2) : alt (F + c • G) q u v = alt F q u v + c * alt G q u v := by
    let L := ContinuousAlternatingMap.apply ℝ C2 ℝ ![u,v]
    change L (F q + c • G q) = L (F q) + c * L (G q)
    rw [map_add,map_smul,smul_eq_mul]
  have df := alt_reg (hf.1.differentiableAt (by norm_num)) y z
  have dg := alt_reg (hg.1.differentiableAt (by norm_num)) y z
  simp only [nabla,rate,e]
  rw [fderiv_fun_add df (dg.const_mul c),(dg.hasFDerivAt.const_mul c).fderiv]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  ring

def restoredForm (B : C2 → ChartTriple) (F : C2 → Two) (v : Period) : C2 → Two :=
  F + (fun q => tripleMap (B q) v)

theorem restored_closed (h : Mode.ChartData B Γ p) (hf : Mode.ClosedTwoAt F p) (v : Period) :
    Mode.ClosedTwoAt (restoredForm B F v) p :=
  hf.add (Mode.closed_combination h.closed v)

theorem restored_nabla (h : ∀ᶠ z in 𝓝 p, Mode.ChartData B Γ z)
    (hf : Mode.ClosedTwoAt F p) (v : Period) (x y z : C2) :
    nabla Γ (alt (restoredForm B F v)) p x y z = nabla Γ (alt F) p x y z := by
  let R (j) := fun q => B q j
  have c (j) : Mode.ClosedTwoAt (R j) p := h.self_of_nhds.closed j
  have eq : restoredForm B F v = ((F + v 0 • R 0) + v 1 • R 1) + v 2 • R 2 := by
    change F + (v 0 • R 0 + v 1 • R 1 + v 2 • R 2) = _
    abel
  have s := hf.add ((c 0).smul (v 0))
  rw [eq,nabla_add_multiple (s.add ((c 1).smul (v 1))) (c 2),
    nabla_add_multiple s (c 1),nabla_add_multiple hf (c 0)]
  unfold R
  simp only [fundamental_nabla h,mul_zero,add_zero]

theorem restored_coclosed (h : ∀ᶠ z in 𝓝 p, Mode.ChartData B Γ z)
    (hf : Mode.ClosedTwoAt F p) (ker : Mode.KernelAt B Γ F p) (v : Period)
    (x : C2) (hx : patchMetric B p x x = 1) (y : C2) :
    Mode.divergence Γ (alt (restoredForm B F v)) p (axes B p x) y = 0 := by
  unfold Mode.divergence
  simp_rw [restored_nabla h hf]
  exact ker.coclosed x hx y

end Ricci5.Kummer.Forms.IndependentMarking
