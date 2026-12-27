import Ricci5.KummerA1Gain

/-! # Averaging a twice regular field and its axial derivative -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {K L F G u : Scalar} {w z y : Y} {i : Dir} {a S T R U V : ℝ} {D' : Set Y}


theorem Sampling.avg_cross (s : Sampling (cyl S T R) D' u) (k : Weight K)
    (f : Smooth D' F) (j : z ∈ cyl S T R) :
    u z * avg u K (Dt (X 0 F)) z = avg u (X 0 K) (Dt F) z := by
  have q : EqOn (Dt (X 0 F)) (X 0 (Dt F)) D' := fun _ e => f.swap _ _ e
  rw [s.congr K q j,s.bySpace k (f.partial none) j]

theorem Sampling.avg_sigma (s : Sampling (cyl S T R) D' u) (k : Weight K)
    (p : Fraction a) (f : Reg D' a 2 F) :
    Reg (cyl S T R) a 1 (avg u K (X 0 F)) := by
  have g := f.dx 0
  have r := s.avg_reg0 k p (g.lower (Nat.zero_le _))
  refine reg1 r.smooth r.c (s.avg_tick k g.smooth (g.tick (by decide))) ?_
  intro i
  have h := ((s.avg_reg0 k p (g.dx 0)).smul (unit (some i) 0)).sub
    (((s.avg_reg0 k.sigma p (g.dx 0)).add
      ((s.avg_reg0 (k.time.partial (some 0)) p f.dt).smul 2)).smul (X i u 0))
  exact h.c.congr (fun z j => by
    rw [s.avg_dx k g.smooth i j,mul_assoc (2:ℝ),s.avg_cross k.time f.smooth j]; rfl)

theorem Sampling.avg_reg2 (s : Sampling (cyl S T R) D' u) (k : Weight K)
    (p : Fraction a) (f : Reg D' a 2 F) :
    Reg (cyl S T R) a 2 (avg u K F) := by
  apply of_next p (s.smoothAvg k f.smooth) (s.avg_b k f.b)
  · intro i
    have h := ((s.avg_sigma k p f).smul (unit (some i) 0)).sub
      (((s.avg_sigma k.sigma p f).add ((s.u_reg1 k.time p f.dt).smul 2)).smul (X i u 0))
    exact h.congr (fun z j => by rw [s.avg_dx k f.smooth i j,mul_assoc (2:ℝ)]; rfl)
  exact (s.avg_reg0 k p f.dt).congr (s.avg_dt k f.smooth).symm

end Ricci5.Kummer.AxisChart
