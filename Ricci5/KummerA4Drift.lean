import Ricci5.KummerA4Amplitude
import Ricci5.KummerA5CoefficientOrder
import Mathlib.Analysis.ODE.ExistUnique

/-! # Recovering time regularity of the odd drift from its spatial derivative -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

namespace Anchor

variable {p : Params} {B G A : Fn} {z c s t x y h M K r : ℝ} {u v : Point} {b χ : ℝ → ℝ}

open scoped NNReal

structure Drift (p : Params) (B G : Fn) (M : ℝ) : Prop where
  odd : oddOn p B
  per : periodic p B
  nn : 0 ≤ M
  bound : Bdd p.strip B M
  dx : Spatial p B G
  slope : GlobalF p G M

theorem Drift.lip (d : Drift p B G M) (a : t ∈ p.I) (x y : ℝ) :
    |B (t,y)-B (t,x)| ≤ M*|y-x| :=
  AxisHeat.real_segment (d.dx t a) (fun _ _ => d.slope.sup _ a)

theorem Drift.lipschitz (d : Drift p B G M) (a : t ∈ p.I) :
    LipschitzWith ⟨M,d.nn⟩ (fun x => -B (t,x)) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  simp only [Real.dist_eq,neg_sub_neg,abs_sub_comm (B (t,y))]
  exact d.lip a y x

/-- A mixed spatial increment removes the unknown time trace. -/
theorem Drift.mixed (d : Drift p B G M) (i : s ∈ p.I) (j : t ∈ p.I)
    (a : 0 < h) (l : distP (s,x) (t,y) ≤ h) (u : ℝ) :
    |(B (t,y+u)-B (t,y))-(B (s,x+u)-B (s,x))| ≤ M*h^p.α*|u| := by
  have f (v) : HasDerivAt (fun q => B (t,y+q) - B (s,x+q))
      (G (t,y+v)-G (s,x+v)) v := by
    simpa only [mul_one] using!
      (((d.dx t j (y+v)).comp v ((hasDerivAt_id' v).const_add y)).sub
        ((d.dx s i (x+v)).comp v ((hasDerivAt_id' v).const_add x)))
  have e (v) (_ : v ∈ uIcc 0 u) : |G (t,y+v)-G (s,x+v)| ≤ M*h^p.α :=
    d.slope.osc (u:=(s,x+v)) (y:=(t,y+v)) i j a (by
      simpa only [distP,add_sub_add_right_eq_sub] using l)
  have k := AxisHeat.real_segment f e
  rw [add_zero,add_zero,sub_zero] at k
  rwa [show B (t,y+u)-B (t,y)-(B (s,x+u)-B (s,x)) =
    B (t,y+u)-B (s,x+u)-(B (t,y)-B (s,x)) by ring]

theorem Drift.time (d : Drift p B G M) (i : s ∈ p.I) (j : t ∈ p.I)
    (a : 0 < h) (l : |t-s| ≤ h^2) (x : ℝ) : |B (t,x)-B (s,x)| ≤ M*Real.pi*h^p.α := by
  obtain ⟨y,v,n,rfl⟩ := circle_repr x
  have k := d.mixed i j a (x:=0) (y:=0)
    (by simpa [distP] using Real.sqrt_le_iff.mpr ⟨a.le,l⟩) y
  rw [zero_add,d.odd.zero i,d.odd.zero j,sub_zero,sub_zero] at k
  have u : B (t,y+n • (2*Real.pi)) = B (t,y) := (d.per t j).zsmul n y
  have w : B (s,y+n • (2*Real.pi)) = B (s,y) := (d.per s i).zsmul n y
  rw [u,w,mul_right_comm M]; exact k.trans (mul_le_mul_of_nonneg_left
    (abs_le.mpr v) (mul_nonneg d.nn (by positivity)))

theorem Drift.slice (d : Drift p B G M) (x : ℝ) :
    ContinuousOn (fun t => -B (t,x)) p.I := by
  have o : Osc p.strip (fun u => B (u.1,x)) p.α (M*Real.pi) :=
    fun _ i _ j _ a l => d.time i j a (((close_dist _ _).inc l).time) x
  have v : ContinuousOn (fun t => B (t,x)) p.I := (o.cont p.holder.pos).comp
    (show ContinuousOn (fun t => (t,x)) p.I by fun_prop) (fun _ h => h)
  exact v.neg

end Anchor

end Ricci5.Kummer.Terminal
