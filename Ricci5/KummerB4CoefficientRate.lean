import Ricci5.KummerB4Coefficient

/-! # Derivatives of the two shifts along arbitrary spatial directions -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {ι : Type*} [Fintype ι]


structure Spatial (B : Chart (Space X) → Coefficient X P) (p : Chart (Space X)) : Prop where
  first : ∀ x, HasDerivAt (fun t => (B (step p x t)).val) ((B p).d x) 0
  second : ∀ x y, HasDerivAt (fun t => (B (step p x t)).d y) ((B p).dd x y) 0
  time : HasDerivAt (fun t => (B (tick p t)).val) (B p).dt 0
  sym : ∀ x y, (B p).dd x y = (B p).dd y x

variable {B : Chart (Space X) → Coefficient X P} {u : Chart (Space X) → Low P}
    {v : Chart (Space X) → High P} {p : Chart (Space X)}
namespace Spatial
variable (h : Spatial B p) (e : Speeds u v p)
include h

theorem first_s (r : ∀ y, HasDerivAt (fun l => (u (step p y l)).1) (q y • (u p).2.1) 0)
    (x : Space X) :
    HasDerivAt (fun t => (B (step p x t)).s (u (step p x t))) ((B p).ds (u p) x) 0 := by
  simpa only [Coefficient.ds,bundle_apply,step_zero,map_smul] using!
    (h.first x).clm_apply (r x)

include e
theorem first_c (x : Space X) :
    HasDerivAt (fun t => (B (step p x t)).c (u (step p x t))) ((B p).dc (u p) (v p) x) 0 := by
  simpa only [Coefficient.dc,bundle_apply,step_zero,map_smul] using!
    (h.first x).clm_apply (e.tq x)

omit [FiniteDimensional ℝ X] in
theorem time_s :
    HasDerivAt (fun t => (B (tick p t)).s (u (tick p t))) ((B p).st (u p) (v p)) 0 := by
  simpa only [tick_zero] using! h.time.clm_apply e.qt

theorem second_s (x y : Space X) :
    HasDerivAt (fun t => (B (step p x t)).ds (u (step p x t)) y)
      (((B p).shift (u p) (v p)).dd x y) 0 := by
  have a := ((h.second x y).clm_apply (e.q x)).add
    (((h.first x).clm_apply (e.qq x)).const_smul (q y))
  simp only [step_zero,map_smul,smul_add,smul_comm (q y) (q x)] at a
  simp only [Coefficient.ds,bundle_apply,Coefficient.shift,Shift.dd,bundle2_apply,add_assoc]
  simpa only [Pi.add_apply,Pi.smul_apply,add_assoc] using! a
end Spatial
end Weak

end Ricci5.Kummer.Residual
