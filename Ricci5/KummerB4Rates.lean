import Ricci5.KummerB4PathRates
import Ricci5.KummerB4HasRate
import Ricci5.KummerB4Shear

/-! # Dependence of the averaged and difference slots on spacetime -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
variable {ι : Type*} [Fintype ι]


abbrev Low (P : Type*) := P × P × P
abbrev High (P : Type*) := P × P

namespace Path
variable (p : Path P)
def low (h : ℝ) (x : Chart (Space X)) : Low P :=
  (p.u h x.1 (q x.2),p.v h x.1 (q x.2),p.z h x.1 (q x.2))

def high (h : ℝ) (x : Chart (Space X)) : High P :=
  (p.w h x.1 (q x.2),p.m h x.1 (q x.2))

def ordinary (x : Chart (Space X)) : Low P :=
  (p.pq x.1 (q x.2),p.pqq x.1 (q x.2),p.pt x.1 (q x.2))

omit [FiniteDimensional ℝ X] in
theorem zero : p.low 0 (X:=X) = p.ordinary := by
  funext x; simp [low,u,v,z,ordinary]

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ P] in
theorem low_cont : Continuous (Function.uncurry (p.low (X:=X))) := by
  have e : Continuous (fun y : ℝ × Chart (Space X) => q y.2.2) := by fun_prop
  have aux {f : ℝ → ℝ → P} (k : Continuous (Function.uncurry f)) :
      Continuous (fun y : ℝ × Chart (Space X) => avg (f y.2.1) y.1 (q y.2.2)) :=
    avg_cont (k.comp ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
      continuous_snd)) continuous_fst e
  exact (aux p.c_q).prodMk ((aux p.c_qq).prodMk (aux p.c_t))

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ P] in
theorem high_cont (h : ℝ) : Continuous (p.high h (X:=X)) := by
  have a : Continuous (fun y : Chart (Space X) => (y.1,q y.2+h)) := by fun_prop
  have c : Continuous (fun y : Chart (Space X) => (y.1,q y.2)) := by fun_prop
  exact (continuous_const.smul ((p.c_qq.comp a).sub (p.c_qq.comp c))).prodMk
    (continuous_const.smul ((p.c_t.comp a).sub (p.c_t.comp c)))
end Path
end Weak

end Ricci5.Kummer.Residual
