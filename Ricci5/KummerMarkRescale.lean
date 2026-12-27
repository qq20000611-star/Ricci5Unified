import Ricci5.KummerMarkDilate

/-! # Normalized affine generator, including at the zero section -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Mark

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.Forms
open ALE (Spin)
open scoped Quaternion ContDiff ComplexConjugate
variable {v w u : Spin} {x y z p j : C2} {a r b t : ℝ} {q : ℍ}

open Kummer.EHBolt
variable [FlatShape]

open Kummer.CapScale

theorem field_rescale (h : 0 < b) (k : 0 < r) (d : Bool) (u : Spin) (p : C2) :
    ALE.affineField d (r^2*b) u (dilate r p) =
      dilate r (ALE.affineField d b u p) := by
  have l : (ALE.scaleSq b p : ℂ) ≠ 0 := by exact_mod_cast (ALE.scaleSq_pos h p).ne'
  have m : (r:ℂ) ≠ 0 := by exact_mod_cast k.ne'
  rw [ALE.affineField,ALE.affineField,dilate_scaleSq]
  apply Prod.ext <;>
    simp [ALE.fibreVector,dilate,Complex.real_smul,Complex.normSq_mul,Complex.normSq_ofReal] <;>
      field_simp

theorem Band.inner_scaled (h : Band v) (k : 0 < r) (d : Bool) (p : C2) (w : Spin) :
    innerField d (r^2 • v) (r^2 • w) (dilate r p) = dilate r (innerField d v w p) := by
  rw [innerField,innerField,magnitude_scale _ (sq_pos_of_pos k),spin_scale _ _ (sq_pos_of_pos k),
    field_rescale h.pos k]
  simp [dilate]

theorem Band.marked_scaled (h : Band v) (k : 0 < r) (x : C2) :
    marked (r^2 • v) (r • x) = marked v x := by
  apply (marked_symm _ _).ext (marked_symm _ _)
  intro j
  rw [marked_diag,marked_diag,h.length_scaled k]

def boltData (d : Bool) (z : Point) :=
  (affine z.1 z.2.1 z.2.2.1 z.2.2.1,innerField d z.1 z.2.2.2 z.2.1)

theorem bolt_bounds {s : Set C2} (h : IsCompact s) (d : Bool) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ window s, ‖iteratedFDeriv ℝ n (boltData d) z‖ ≤ C := by
  apply bounded (window_compact h)
  intro z k
  have m := allowed k.1
  have a := affine_smooth (f:=Prod.fst) (A:=fun z : Point => z.2.1) m
    contDiffAt_fst contDiffAt_snd.fst
  exact ((a.clm_apply contDiffAt_snd.snd.fst).clm_apply contDiffAt_snd.snd.fst).prodMk
    (innerField_smooth (f:=Prod.fst) m contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd.snd d)

end Ricci5.Mark
