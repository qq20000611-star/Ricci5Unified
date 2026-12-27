import Ricci5.KummerAxialFamilyRestrict

/-! # Parabolic value, first derivative and time-increment bounds -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.AxialFamily

open Kummer Kummer.Terminal
open Kummer.AxisHeat (Ix E Y e slab Near Field)
open AtlasHeat
variable {p : Params} {T t M K r : ℝ} {z y : Y} {x : E} {U : Jet} {f : Fn}

theorem tick_value (d : Terminal.Classical p U) (s : GlobalU p U M) (m : 0 ≤ M) :
    Tick p.strip (U .v) p.α (2*M) := by
  intro u a v b r n g h
  rcases le_total r 1 with j|j
  · have e := (rect_strip p).time a b d.time (GlobalU.sup s .t)
    rw [h] at e
    refine e.trans ((mul_le_mul_of_nonneg_left g m).trans ?_)
    have q : r ^ 2 ≤ r ^ (1+p.α) := by
      rw [←Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge n j (by norm_num; linarith [p.holder.lt])
    gcongr
    linarith
  exact (abs_sub _ _).trans ((add_le_add (GlobalU.sup s .v _ b) (GlobalU.sup s .v _ a)).trans
    ((two_mul M).symm.le.trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow j (by linarith [p.holder.pos])))))

theorem local_read (d : Cut p T) (h : Bdd p.strip f M) (w : Osc p.strip f p.α K) :
    Local T p.α (read p T f) z := by
  refine Local.of_bounds (D:=slab T) (M:=M) (N:=K * 2^p.α) (fun y _ => h _ (inside d y))
    ?_ self_mem_nhdsWithin
  intro u a v b r l g
  have e := w (inside d u) (inside d v) (by positivity : 0 < 2*r) (near a b g).dist
  rwa [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) l.le,←mul_assoc] at e

theorem half_read (d : Cut p T) (h : Bdd p.strip f M) (m : M ≤ K) (w : Tick p.strip f p.α K) :
    Half T p.α (read p T f) z := by
  refine ⟨slab T,self_mem_nhdsWithin,K,(abs_nonneg _).trans ((h _ (inside d z)).trans m),
    fun y _ => (h _ (inside d y)).trans m,?_⟩
  intro u a v b r l g e
  exact w (inside d u) (inside d v) l (near a b g).time (congrArg (fun x : E => x 0) e)

end Ricci5.AxialFamily
