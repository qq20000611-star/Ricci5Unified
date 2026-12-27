import Ricci5.KummerReadingMeasured

/-! # Reconstruction of the original field by affine recentering -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Reading

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder
variable {T S α M N ε t s r R : ℝ} {z y : Y} {F G : Field}
  {i j : Ix} {x : E} {D : Set Y}
variable {I : Type*} {l : Filter I} {f g : I → Field}

open Weighted
open Lens (zoom)
variable {p : Ultrafilter I} {u v : I → ℝ}

def reverse (d t r : ℝ) (x : E) := zoom ((d-t)/r^2) r⁻¹ (-(r⁻¹ • x))

theorem undo (d t : ℝ) (x : E) (m : 0 < r) (y : Y) :
    (zoom t r x).act ((reverse d t r x).act y) = Puncture.slide d y := by
  simp only [zoom,reverse,Lens.Map.act,Lens.Map.clock,Lens.dilation,Puncture.slide,
    smul_add,smul_neg,smul_inv_smul₀ m.ne']
  congr 1
  · field_simp; ring
  abel

theorem return_field (d t : ℝ) (x : E) (m : 0 < r) (h : 0 < M) (F : Field) (y : Y) :
    M * (measure M t r x F) ((reverse d t r x).act y) = F (Puncture.slide d y) := by
  rw [measure,undo d t x m,mul_inv_cancel_left₀ h.ne']

theorem middle (a : 0 < r) (S : ℝ) (t : ℝ) (x : E) :
    (reverse (t-1/2) (start S r t) r x).act (1/2,x) = (center S r t,0) := by
  simp only [reverse,zoom,Lens.Map.act,Lens.Map.clock,Lens.dilation,neg_add_cancel,center]
  congr 1
  field_simp; ring

theorem zoom_early (T : ℝ) (x : E) (r : ℝ) :
    (reverse 0 (start T r 0) r x).act (0,x) = (0,0) := by
  simp [reverse,zoom,Lens.Map.act,Lens.Map.clock,Lens.dilation,Admits.begins (T:=T) (at_zero r)]

theorem restore {d : ℝ} (h : 0 < M) (a : 0 < r) (k : Fraction α)
    (b : JetBound l 1 α (Lens.via (fun i => reverse d (u i) r x)
      (fun i => measure M (u i) r x (f i))) z) :
    Envelope l 1 α (fun i => f i ∘ Puncture.slide d) z := by
  have c := (JetBound.const M).mul b one_pos k
  simp only [Lens.via,Function.comp_apply,return_field _ _ _ a h] at c
  exact c.envelope

end Ricci5.Reading
