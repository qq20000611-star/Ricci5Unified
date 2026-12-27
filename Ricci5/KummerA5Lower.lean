import Ricci5.KummerA5Lines

/-! # Lower Hölder readings with the correct scale, including at the time faces -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {D : Set Point} {f g : Fn} {U : Jet}
  {α q M h r b : ℝ}

theorem exchange_power (x : 0 < h) (d : 0 < r) (m : 0 ≤ M) (s : h ≤ r)
    (l : α ≤ b) (q : ℝ) :
    M * r^(q-b) * h^b ≤ M * r^(q-α) * h^α := by
  have e := Real.rpow_le_rpow x.le s (sub_nonneg.mpr l)
  calc
    _ = M * r^(q-b) * (h^(b-α) * h^α) := by rw [←Real.rpow_add x,sub_add_cancel]
    _ ≤ M * r^(q-b) * (r^(b-α) * h^α) := by gcongr
    _ = _ := by rw [←mul_assoc,mul_assoc M,←Real.rpow_add d,sub_add_sub_cancel]

theorem osc_from_short (d : 0 < r) (m : 0 ≤ M) (a : 0 ≤ α)
    (v : Bdd D f (M * r^q))
    (e : ∀ ⦃u⦄, u ∈ D → ∀ ⦃y⦄, y ∈ D → ∀ ⦃h⦄, 0 < h → h ≤ r → Close u y h →
      |f y-f u| ≤ 2*M * r^(q-α) * h^α) :
    Osc D f α (2*M * r^(q-α)) := by
  intro u x y l h t b
  rcases le_total h r with j|j
  · exact e x l t j ((close_dist _ _).inc b)
  apply ((abs_sub _ _).trans (add_le_add (v _ l) (v _ x))).trans
  rw [←two_mul,←mul_assoc]
  have k := Real.rpow_le_rpow d.le j a
  calc
    _ = 2*M * r^(q-α) * r^α := by rw [mul_assoc (2*M),←Real.rpow_add d,sub_add_cancel]
    _ ≤ _ := by gcongr

theorem Full.value (s : Full D U p.α q r M) (d : 0 < r) (m : 0 ≤ M)
    (w : Rect p D) (v : Classical p U) :
    Source D (U .v) p.α q r (2*M) := by
  have b := s.sup .v
  simp only [deg,sub_zero] at b
  refine ⟨b.mono (by gcongr; linarith),osc_from_short d m p.holder.pos.le b ?_⟩
  intro u x y j h t k a
  have l := w.variation v x j (s.sup .z) (s.sup .t)
  have i := exchange_power t d m k p.holder.lt.le q
  have z := exchange_power t d m k (by linarith [p.holder.lt] : p.α ≤ 2) q
  rw [Real.rpow_one] at i
  rw [Real.rpow_two] at z
  simp only [deg] at l
  apply l.trans
  have e := (mul_le_mul_of_nonneg_left a.space (by positivity : 0 ≤ M * r^(q-1))).trans i
  have e' := (mul_le_mul_of_nonneg_left a.time (by positivity : 0 ≤ M * r^(q-2))).trans z
  linarith only [e,e']

theorem Full.first (s : Full D U p.α q r M) (d : 0 < r) (m : 0 ≤ M)
    (w : Rect p D) (v : Classical p U) :
    Source D (U .z) p.α (q-1) r (2*M) := by
  have b := s.sup .z
  simp only [deg] at b
  refine ⟨b.mono (by gcongr; linarith),osc_from_short d m p.holder.pos.le b ?_⟩
  intro u x y j h t k a
  have l := w.space x j v.second (s.sup .zz)
  have u₁ := s.tick (w.corner x j) j t a.time rfl
  have i := exchange_power t d m k p.holder.lt.le (q-1)
  have z := exchange_power t d m k (by linarith : p.α ≤ 1+p.α) (q-1)
  rw [Real.rpow_one,show q-1-1 = q-2 by ring] at i
  rw [show q-1-(1+p.α) = q-2-p.α by ring] at z
  simp only [deg] at l
  have e := l.trans ((mul_le_mul_of_nonneg_left a.space (by positivity)).trans i)
  apply (abs_sub_le _ (U .z (u.1,y.2)) _).trans
  linarith only [e,u₁.trans z]

theorem GlobalU.cont (s : GlobalU p U M) (m : 0 ≤ M) (v : Classical p U) (i) :
    ContinuousOn (U i) p.strip := by
  cases i with
  | v => exact (Full.value s zero_lt_one m (rect_strip p) v).osc.cont p.holder.pos
  | z => exact (Full.first s zero_lt_one m (rect_strip p) v).osc.cont p.holder.pos
  | zz => exact s.hess.cont p.holder.pos
  | t => exact s.rate.cont p.holder.pos

end Ricci5.Kummer.Terminal
