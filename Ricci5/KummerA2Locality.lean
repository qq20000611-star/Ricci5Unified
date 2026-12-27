import Ricci5.KummerA2Leibniz
import Ricci5.KummerA2CutoffValues

/-! # Exact equality of differentiated fields on open tubes -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

variable {u v : Family} {b : ℝ} {D : Set Y}

theorem Coherent.locality (a : Coherent u) (c : Coherent v) (d : 0 < b)
    (j : IsOpen D) (h : EqOn (u b []) (v b []) D) (w : Word) :
    EqOn (u b w) (v b w) D := by
  induction w with
  | nil => exact h
  | cons i w ih =>
    intro z e
    apply (a b d w i z).unique
    refine (c b d w i z).congr_of_eventuallyEq ?_
    have p := (line_diff z (dir i) 0).continuousAt
    have x : D ∈ 𝓝 (line z (dir i) 0) := by rw [line_zero]; exact j.mem_nhds e
    filter_upwards [p x] with s l
    exact ih l

theorem Coherent.vanish (a : Coherent u) (d : 0 < b)
    (j : IsOpen D) (h : ∀ z ∈ D, u b [] z = 0) (w : Word) :
    ∀ z ∈ D, u b w z = 0 := by
  have e : Coherent 0 := fun _ _ _ _ _ => hasDerivAt_const _ _
  exact fun z l => a.locality e d j (fun _ t => h _ t) w l

def reconstruction (r : Radius) (F : Field) : Family := product r.χ (heatPart F)
def remainder (r : Radius) (F : Field) : Family := heatPart F - reconstruction r F

variable {F : Field} {r : Radius} {z : Y}

theorem rebuild_coherent (r : Radius) (f : Data F) : Coherent (reconstruction r F) :=
  r.cutoff_coherent.product (heat_coherent f)
theorem rest_coherent (r : Radius) (f : Data F) : Coherent (remainder r F) :=
  (heat_coherent f).sub (rebuild_coherent r f)

theorem rebuild_in (d : 0 < b) (f : Data F) (x : r.ρ z.2 < b) (w : Word) :
    reconstruction r F b w z = piece b F w z := by
  apply (rebuild_coherent r f).locality (heat_coherent f) d
    (D:={y : Y | r.ρ y.2 < b}) (isOpen_lt (r.cont.comp continuous_snd) continuous_const) _ w x
  intro y h
  change r.χ b [] y * piece b F [] y = _
  rw [Radius.cutoff_inner d (le_of_lt h),one_mul]; rfl

theorem rebuild_out (d : 0 < b) (f : Data F) (x : 3*b < r.ρ z.2) (w : Word) :
    reconstruction r F b w z = 0 := by
  apply (rebuild_coherent r f).vanish d (D:={y : Y | 3*b < r.ρ y.2})
    (isOpen_lt continuous_const (r.cont.comp continuous_snd)) _ w z x
  intro y h
  change r.χ b [] y * piece b F [] y = _
  rw [Radius.cutoff_outer d (le_of_lt h),zero_mul]

theorem rest_in (d : 0 < b) (f : Data F) (x : r.ρ z.2 < b) (w : Word) :
    remainder r F b w z = 0 := sub_eq_zero.mpr (rebuild_in d f x w).symm

end Ricci5.Kummer.AxisHeat
