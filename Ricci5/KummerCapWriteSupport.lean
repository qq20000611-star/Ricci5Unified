import Ricci5.KummerCapWriteStationary

/-! # Tight support in the stationary transverse charts -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapWrite

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open Kummer.PeriodFrame (magnitude lift)
open Kummer.Residual (Form)
open ALE (Spin radius)
variable {v u w : Spin} {a b s r S : ℝ} {p i j : C2} {d : Bool}

variable [FlatShape]

theorem bound_momentum (b : ℝ) (p : C2) : radiusSq p ≤ momentum b p := by
  rw [momentum,Real.le_sqrt (radiusSq_nonneg _) (add_nonneg (sq_nonneg _) (fibreSquare_nonneg _))]
  rw [radiusSq_square]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem vanish (h : 0 < a) (q : 36*a^2 ≤ radiusSq p) (u : Spin) (d : Bool) :
    emission a u d p = 0 := by
  have k : (6*a)^2 ≤ momentum (a^2) p := by
    nlinarith [bound_momentum (a^2) p]
  have e := (Real.le_sqrt (by positivity : 0 ≤ 6*a) (momentum_pos (sq_pos_of_pos h) p).le).mpr k
  rw [emission,ALE.coreCut,Main.Setup.mask_zero ((one_le_div (by positivity)).mpr e),zero_smul]

theorem outside (h : Mark.Band v) (q : 36*magnitude v ≤ radiusSq p) (u : Spin) (d : Bool) :
    put v u d p = 0 := by
  apply vanish (a:=radius v) h.scale_pos
  rw [show radius v ^ 2 = magnitude v from h.sq]
  exact q

theorem keep (s : Collar.Fits S) (h : Mark.Band v) (q : 36*magnitude v ≤ S)
    (u : Spin) (d : Bool) (p : C2) :
    CapRead.keep S p • put v u d p = put v u d p := by
  rcases le_total (radiusSq p) S with l|l
  · rw [CapRead.full s l,one_smul]
  rw [outside h (q.trans l),smul_zero]

end Ricci5.CapWrite
