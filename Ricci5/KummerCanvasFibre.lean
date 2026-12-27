import Ricci5.KummerBaseMetricRegular
import Ricci5.KummerMagnifyInput
import Ricci5.KummerPencilMirror
import Ricci5.KummerPencilTensor
import Ricci5.KummerRelabelField

/-! # Decoding five-dimensional atlas components into adapted bilinear forms -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Canvas

open Kummer Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas
open Kummer.Residual (Form Space Jet Sharp spatial Frame Pullback)
open BaseMetric (placed tangent height lateral Good)
open HeatGauge (eu)
open ALE (Spin)
open AtlasHeat Parametrix
open Pencil (Sheet Stroke Input Positive)
abbrev Room := Space C2

variable {t o T α s r : ℝ} {u w : Stroke} {b : Spin} {H K : Sheet C2}
    {p q : Room} {x y : C2} {M N : Form Room} {h : Fibre} {D : E →L[ℝ] E}
    {V W : J → Field} {z : Y} {a : E} {j : J}

def frame : Residual.Frame Room Ix := Relabel.moved tangent.symm (Spatial.standard 5)

def decode (h : Fibre) := Relabel.twist tangent (build h)
def encode (M : Form Room) := read (Relabel.twist tangent.symm M)

theorem decode_apply (h : Fibre) (p q : Room) :
    decode h p q = value h (placed p) (placed q) := by
  change build h (tangent p) (tangent q) =
    build h (eu.symm (eu (tangent p))) (eu.symm (eu (tangent q)))
  rw [eu.symm_apply_apply,eu.symm_apply_apply]

theorem decode_sym (h : Fibre) (p q : Room) : decode h p q = decode h q p :=
  build_sym h _ _

theorem decode_encode (m : ∀ p q, M p q = M q p) : decode (encode M) = M := by
  unfold decode encode
  rw [build_read (fun x y => m (tangent.symm x) (tangent.symm y))]
  apply ContinuousLinearMap.ext
  intro p
  apply ContinuousLinearMap.ext
  intro q
  simp only [Relabel.twist_apply,tangent.symm_apply_apply]

theorem encode_decode (h : Fibre) : encode (decode h) = h := by
  funext j
  unfold encode decode ProductAtlas.read
  rw [Relabel.twist_apply,Relabel.twist_apply,tangent.apply_symm_apply,tangent.apply_symm_apply,
    build_unit,key_of]

theorem test {h k : Fibre} (e : ∀ p q, decode h p q = decode k p q) : h = k := by
  rw [←encode_decode h,←encode_decode k]
  exact congrArg encode (ContinuousLinearMap.ext fun p => ContinuousLinearMap.ext (e p))

theorem assign (D : E →L[ℝ] E) (h : Fibre) (p q : Room) :
    decode (ProductAtlas.assign D h) p q =
      decode h (placed.symm (D (placed p))) (placed.symm (D (placed q))) := by
  rw [decode_apply,assign_value,decode_apply,placed.apply_symm_apply,placed.apply_symm_apply]

end Ricci5.Canvas
