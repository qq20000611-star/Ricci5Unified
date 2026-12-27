import Ricci5.KummerB4Rates

/-! # Rates on a product chart under the common axial smoothing -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
variable {ι : Type*} [Fintype ι]


variable {x : Chart (Space X)} {h : ℝ} {p : Path P}

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ X] in
theorem lift_space {f : ℝ → ℝ → P} {d : P}
    (t : HasDerivAt (f x.1) d (q x.2)) (v : Space X) :
    HasDerivAt (fun l => f (step x v l).1 (q (step x v l).2)) (q v • d) 0 := by
  have e : HasDerivAt (fun u : ℝ => q x.2 + u * q v) (q v) 0 := by
    simpa using! (((hasDerivAt_id' (0:ℝ)).mul_const (q v)).const_add (q x.2))
  have z := t.scomp_of_eq (0:ℝ) e (by simp)
  simpa [step,ray,Function.comp_def] using! z

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ X] in
theorem lift_time {f : ℝ → ℝ → P} {d : P}
    (t : HasDerivAt (fun l => f l (q x.2)) d x.1) :
    HasDerivAt (fun l => f (tick x l).1 (q (tick x l).2)) d 0 := by
  have e := (hasDerivAt_id' (0:ℝ)).const_add x.1
  have z := t.scomp_of_eq (0:ℝ) e (by simp)
  simpa [tick,ray,Function.comp_def] using! z

structure Speeds (u : Chart (Space X) → Low P) (v : Chart (Space X) → High P)
    (x : Chart (Space X)) : Prop where
  q : ∀ y, HasDerivAt (fun l => (u (step x y l)).1) (Residual.q y • (u x).2.1) 0
  qq : ∀ y, HasDerivAt (fun l => (u (step x y l)).2.1) (Residual.q y • (v x).1) 0
  tq : ∀ y, HasDerivAt (fun l => (u (step x y l)).2.2) (Residual.q y • (v x).2) 0
  qt : HasDerivAt (fun l => (u (tick x l)).1) (v x).2 0

omit [FiniteDimensional ℝ X] in
theorem Path.speeds (e : h ≠ 0) (x : Chart (Space X)) :
    Speeds (p.low h) (p.high h) x :=
  ⟨lift_space (p.uq _ _ e),lift_space (p.vq _ _ e),lift_space (p.zq _ _ e),
    lift_time (f:=p.u h) (p.ut _ _ e)⟩
end Weak

end Ricci5.Kummer.Residual
