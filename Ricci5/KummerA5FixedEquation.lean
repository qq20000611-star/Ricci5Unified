import Ricci5.KummerA5BaseForcing
import Mathlib.Topology.MetricSpace.Contracting

/-! # The exact equivalence of the perturbed equation and the complete fixed-point bracket -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {ι : Type} [Fintype ι] {p : Params} {b : Pattern} {P : Coefficients ι}
  {W : Vector ι} {F : ι → Fn} {e : Solution p b ι} {g : Forcing p b ι}

def Correct (W : Vector ι) (P : Coefficients ι) (F : ι → Fn) (e : Solution p b ι) :=
  (∀ i, Initial p b (fields e i)) ∧ P.equation (W+fields e) F p.strip

def Represents (W : Vector ι) (P : Coefficients ι) (F : ι → Fn)
    (e : Solution p b ι) (g : Forcing p b ι) :=
  ∀ i, EqOn (P.perturb p (W+fields e) i + F i) (g i).src p.strip

theorem pde_iff (a : Background p b W) (h : Represents W P F e g) :
    P.equation (W+fields e) F p.strip ↔
      ∀ i, EqOn (heat p (fields e i)) (g i).src p.strip := by
  have s (i : ι) (u : Point) (x : u ∈ p.strip) :
      heat p (fields e i) u = (g i).src u ↔
        (W+fields e) i .t u = P.A u * (W+fields e) i .zz u +
        P.B u * (W+fields e) i .z u +
        (∑ j, P.C i j u * (W+fields e) j .v u) + F i u := by
    have z : W i .t u - p.a * W i .zz u = 0 := a.solves i x
    rw [←h i x,Pi.add_apply,P.perturb_apply,heat]
    simp only [Pi.add_apply]
    constructor <;> intro k <;> linarith only [z,k]
  exact ⟨fun d i x m => (s i x m).mpr (d i x m),fun d i x m => (s i x m).mp (d i m)⟩

theorem correct_iff (a : Background p b W) (h : Represents W P F e g) :
    Correct W P F e ↔ e = Jvec p b ι g := by
  rw [Correct,pde_iff a h]
  constructor
  · exact fun k => funext fun i => (J_iff (g i) (e i)).mpr ⟨k.1 i,k.2 i⟩
  rintro rfl
  exact ⟨fun i => (J_solves (g i)).initial,fun i => (J_solves (g i)).pde⟩

theorem Coefficients.Controlled.fixed_iff {G L : ℝ}
    (a : P.Controlled p b G L) (h : Background p b W) (v : Forcing p b ι) (e : Solution p b ι) :
    Correct W P (values v) e ↔ e = Jvec p b ι (a.bracket h v e) :=
  correct_iff h (a.bracket_eq h v e)

theorem inverse_dist (f g : Forcing p b ι) :
    dist (Jvec p b ι f) (Jvec p b ι g) ≤ ‖J p b‖ * dist f g := by
  rw [dist_eq_norm,←map_sub,dist_eq_norm]
  exact (Jvec p b ι).le_of_opNorm_le (Jvec_norm _ _ _) _

theorem Coefficients.Controlled.bracket_lip {G L : ℝ}
    (a : P.Controlled p b G L) (h : Background p b W)
    (v : Forcing p b ι) (x y : Solution p b ι) :
    dist (a.bracket h v x) (a.bracket h v y) ≤ perturbCost p ι G L * dist x y := by
  rw [bracket,bracket,dist_eq_norm,add_sub_add_right_eq_sub,add_sub_add_left_eq_sub,
    ←map_sub,dist_eq_norm]
  exact a.D_bound _

end Ricci5.Kummer.Terminal
