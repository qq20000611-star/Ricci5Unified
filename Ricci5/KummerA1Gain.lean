import Ricci5.KummerA1GainTick

/-! # One or two degrees of regularity from a signed normal factor -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {K L F G u : Scalar} {w z y : Y} {i : Dir} {a S T R U V : ℝ} {D' : Set Y}


variable {n : ℕ}

theorem Sampling.ux_reg (s : Sampling (cyl S T R) D' u) (k : Weight K)
    (f : Smooth D' F) (g : ∀ L, Weight L → Reg (cyl S T R) a n (avg u L F)) (i : Ix) :
    Reg (cyl S T R) a n (X i (u * avg u K F)) := by
  refine (((g _ k).smul (X i u 0)).add (((g _ (k.partial (some 0))).smul
    (unit (some i) 0)).sub (((g _ (k.sigma.partial (some 0))).add
      ((g _ (k.time.partial none)).smul 2)).smul (X i u 0)))).congr ?_
  exact fun _ j => (s.u_dx k f i j).symm

theorem Sampling.u_reg1 (s : Sampling (cyl S T R) D' u) (k : Weight K)
    (p : Fraction a) (f : Reg D' a 0 F) :
    Reg (cyl S T R) a 1 (u * avg u K F) := by
  have r := (s.toScale.reg p S T R 0).mul (s.avg_reg0 k p f)
  exact reg1 r.smooth r.c (s.u_tick k p f) (fun i =>
    (s.ux_reg k f.smooth (fun _ v => s.avg_reg0 v p f) i).c)

theorem Sampling.uu_dt (s : Sampling (cyl S T R) D' u) (k : Weight K) (f : Smooth D' F) :
    EqOn (Dt (u * (u * avg u K F))) (u * (u * avg u K (Dt F))) (cyl S T R) := by
  have g : Smooth (cyl S T R) u := fun _ _ => s.smooth.contDiffAt
  intro z j
  rw [Dt,g.pmul (g.mul (s.smoothAvg k f)) _ j]
  simp [show pd none u = _ from s.toScale.dt,
    show pd none (u * avg u K F) z = _ from s.u_dt k f j]

theorem Sampling.uu_reg2 (s : Sampling (cyl S T R) D' u) (k : Weight K)
    (p : Fraction a) (f : Reg D' a 0 F) :
    Reg (cyl S T R) a 2 (u * (u * avg u K F)) := by
  have b := s.u_reg1 k p f
  have g := s.toScale.reg p S T R 1
  have r := g.mul b
  apply of_next p r.smooth r.b
  · intro i
    have m := ((s.u_reg1 (k.partial (some 0)) p f).smul (unit (some i) 0)).sub
      (((s.u_reg1 (k.sigma.partial (some 0)) p f).add
        ((s.u_reg1 (k.time.partial none) p f).smul 2)).smul (X i u 0))
    have n := (b.smul (X i u 0)).add ((b.smul (X i u 0)).add m)
    refine n.congr (fun z j => ?_)
    rw [X,g.smooth.pmul b.smooth _ j]
    simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,←s.space i z,X]
    rw [show pd (some i) (u * avg u K F) z = _ from s.u_dx k f.smooth i j,←s.space i z]
    unfold X; ring
  refine (s.avg_reg0 (k.partial none) p f).congr (fun z j => ?_)
  rw [s.uu_dt k f.smooth j,Pi.mul_apply,Pi.mul_apply,←mul_assoc,←sq,s.byTime k f.smooth j]

end Ricci5.Kummer.AxisChart
