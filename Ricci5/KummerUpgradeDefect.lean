import Ricci5.KummerUpgradeCommute

/-! # Exact defect formula for a single spatial difference quotient -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Upgrade

open Kummer.AxisHeat Parametrix AtlasHeat
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

theorem slide_tends (i : Ix) (s : ℝ) :
    Tendsto (slide i s) (𝓝[slab T] z) (𝓝[slab T] (slide i s z)) := by
  have c : Continuous (slide i s) := by unfold slide; fun_prop
  exact c.continuousAt.continuousWithinAt.tendsto_nhdsWithin (fun _ w => w)

theorem shift_lim (i : Ix) : Tendsto (fun p => slide i p.1 p.2) (joint right T z) (𝓝[slab T] z) :=
  (slide_lim i).mono_left (Filter.prod_mono nhdsWithin_le_nhds le_rfl)

theorem smooth_diff (a : Smooth T F (slide i s z)) (b : Smooth T F z) :
    Smooth T (diff i F s) z := by
  have c : Smooth T (F ∘ slide i s) z :=
    ⟨a.space.comp (f:=fun x => x+s • e i) z.2 ((translate i s).contDiffAt.of_le (by simp)),a.time⟩
  have d : diff i F s = (F ∘ slide i s - F) * (fun _ => s⁻¹) := by
    funext x; exact div_eq_mul_inv _ _
  rw [d]
  exact (sm_sub c b).mul (Smooth.const _)

theorem cont_diff (a : ContinuousWithinAt F (slab T) (slide i s z))
    (b : ContinuousWithinAt F (slab T) z) : ContinuousWithinAt (diff i F s) (slab T) z :=
  (ContinuousWithinAt.sub (show ContinuousWithinAt (F ∘ slide i s) (slab T) z from
    a.tendsto.comp (slide_tends i s)) b).div_const _

theorem rate_diff (a : Smooth T F (slide i s z)) (b : Smooth T F z) (p : 0 < T) (h : z ∈ slab T) :
    rate T (diff i F s) z = diff i (rate T F) s z :=
  ((a.time.hasDerivWithinAt.sub b.time.hasDerivWithinAt).div_const s).derivWithin
    (uniqueDiffOn_Icc p _ h)

def vary (q : Coeff J) (i : Ix) (F : Field) (s : ℝ) (z : Y) :=
  ∑ k, ∑ j, diff i (q.A k j) s z * ds k (ds j F) (slide i s z)

theorem defect (q : Coeff J) (a : Smooth T F (slide i s z)) (b : Smooth T F z)
    (p : 0 < T) (h : z ∈ slab T) :
    q.principal T (diff i F s) z = diff i (q.principal T F) s z + vary q i F s z := by
  have u (k j : Ix) : q.A k j z * ds k (ds j (diff i F s)) z =
      (q.A k j (slide i s z)*ds k (ds j F) (slide i s z) -
        q.A k j z*ds k (ds j F) z)/s -
        diff i (q.A k j) s z * ds k (ds j F) (slide i s z) := by
    rw [twice_diff a b]
    unfold diff; ring
  simp only [Coeff.principal,u,rate_diff a b p h,vary,diff,Finset.sum_sub_distrib,←Finset.sum_div]
  ring

end Ricci5.Upgrade
