import Ricci5.KummerA4Algebra

/-! # Hölder stability under the time-dependent spatial substitution -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

namespace Anchor

variable {p : Params} {B G A : Fn} {z c s t x y h M K r : ℝ} {u v : Point} {b χ : ℝ → ℝ}

theorem Holder.comp {f : Fn} {F : Point → Point} (a : Holder p f)
    (k : MapsTo F p.strip p.strip) (l : 0 < K)
    (e : ∀ ⦃u⦄, u ∈ p.strip → ∀ ⦃v⦄, v ∈ p.strip →
      ∀ ⦃h : ℝ⦄, 0 < h → h ≤ 1 → Close u v h → distP (F u) (F v) ≤ K*h) :
    Holder p (f ∘ F) := by
  obtain ⟨m,i,w⟩ := a
  apply Holder.short i (by positivity : 0 ≤ m*K^p.α) (fun _ y => w.sup _ (k y))
  intro u s v t h d g o
  have r := w.osc (k s) (k t) (mul_pos l d) (e s t d g o)
  rwa [Real.mul_rpow l.le d.le,←mul_assoc] at r

theorem Holder.spacelike (p : Params) (a : ContDiff ℝ ∞ χ)
    (k : Function.Periodic χ (2*Real.pi)) : Holder p (fun u => χ u.2) := by
  obtain ⟨c,d,n⟩ := per_bound k a.continuous
  obtain ⟨m,b,g⟩ := per_bound (per_deriv k) (a.continuous_deriv (by simp))
  apply Holder.from_lip d.le b.le (fun u _ => n u.2)
  intro u s v t h i l j
  exact (AxisHeat.real_segment (fun x => ((a.differentiable (by simp)) x).hasDerivAt)
    (u:=u.2) (v:=v.2) (C:=m) (fun _ _ => g _)).trans (mul_le_mul_of_nonneg_left j.space b.le)

theorem Drift.holder (d : Drift p B G M) : Holder p B := by
  have n := d.nn
  apply Holder.short n (by positivity : 0 ≤ M+M*Real.pi) d.bound
  intro u i v j h k l o
  have b := Real.rpow_le_rpow_of_exponent_ge k l p.holder.lt.le
  rw [Real.rpow_one] at b
  rw [add_mul]
  exact (abs_sub_le _ (B (v.1,u.2)) _).trans (add_le_add
    ((d.lip j _ _).trans (mul_le_mul_of_nonneg_left (o.space.trans b) n))
      (d.time i j k o.time _))

theorem Path.offset (a : Path p B z b) (d : Drift p B G M) :
    Holder p (fun u => b u.1-z) := by
  have g := sub_pos.mpr p.span
  have m := d.nn
  apply Holder.from_lip (by positivity : 0 ≤ M*(p.T-p.t₀)) m
  · exact fun u i => (a.displacement d i).trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_left i.1 _) m)
  intro u i v j h k l o
  rw [sub_sub_sub_cancel_right]
  exact (a.lip d i j).trans (mul_le_mul_of_nonneg_left (o.time.trans (by nlinarith)) m)

theorem Path.speed (a : Path p B z b) (d : Drift p B G M) :
    Holder p (fun u => -B (u.1,b u.1)) := by
  have f := d.holder.comp (F:=fun u => (u.1,b u.1)) (fun _ h => h)
    (add_pos_of_nonneg_of_pos d.nn zero_lt_one)
    (fun _ h _ l _ _ k => fun o => a.separation d h l o k)
  have e : (fun u : Point => -B (u.1,b u.1)) = (fun _ => (0:ℝ)) -
      (B ∘ fun u : Point => (u.1,b u.1)) := by ext; simp
  rw [e]; exact (Holder.const p 0).sub f

end Anchor

end Ricci5.Kummer.Terminal
