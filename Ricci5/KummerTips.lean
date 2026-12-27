import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.Tactic

/-! The sixteen labels in the cap sum are the two-torsion of the four-torus. -/
noncomputable section
open Set Function Metric MeasureTheory
namespace Ricci5.Kummer

abbrev Tip := Fin 4 → ZMod 2
abbrev Torus := Fin 4 → UnitAddCircle

theorem card_tip : Fintype.card Tip = 16 := by simp [Tip, Fintype.card_pi]

def halfPeriod : Tip →+ Torus where
  toFun b i := ZMod.toAddCircle (b i)
  map_zero' := by ext i; simp
  map_add' _ _ := by ext i; exact map_add _ _ _

theorem halfPeriod_injective : Injective halfPeriod := by
  intro b c h
  funext i
  exact ZMod.toAddCircle_injective 2 (congrFun h i)

theorem neg_halfPeriod (b : Tip) : -halfPeriod b = halfPeriod b := by
  rw [← map_neg]
  congr 1
  funext i
  change -(b i) = b i
  exact (show ∀ z : ZMod 2, -z = z by decide) (b i)

/-- Each point fixed by inversion has exactly one half-lattice label. -/
theorem fixed_iff_halfPeriod (x : Torus) :
    -x = x ↔ ∃! b : Tip, halfPeriod b = x := by
  constructor
  · intro hx
    have h (i : Fin 4) : ∃ c : ZMod 2, ZMod.toAddCircle c = x i := by
      have hz : 2 • x i = 0 := by
        rw [two_nsmul, ← neg_add_cancel (x i)]
        exact congrArg (fun u => u+x i) (congrFun hx i).symm
      obtain ⟨m,_,hm⟩ := (AddCircle.nsmul_eq_zero_iff (by norm_num : 0 < 2)).mp hz
      exact ⟨m, by simpa [ZMod.toAddCircle_natCast] using hm⟩
    choose b hb using h
    have he : halfPeriod b = x := funext hb
    exact ⟨b, he, fun _ hc => halfPeriod_injective (hc.trans he.symm)⟩
  · rintro ⟨b, rfl, _⟩
    exact neg_halfPeriod b

/-- Realize the sign quotient without choosing representatives. -/
def signSetoid : Setoid Torus where
  r x y := x=y ∨ x = -y
  iseqv := ⟨fun _ => Or.inl rfl, by
    rintro x y (h|h)
    · exact Or.inl h.symm
    · exact Or.inr (by simp [h]), by
    rintro x y z (h|h) (k|k)
    · exact Or.inl (h.trans k)
    · exact Or.inr (h.trans k)
    · exact Or.inr (by rw [h,k])
    · exact Or.inl (by simp [h,k])⟩

abbrev FlatQuotient := Quotient signSetoid
def quotientPoint (x : Torus) : FlatQuotient := Quotient.mk signSetoid x

def translate (b : Tip) : FlatQuotient → FlatQuotient :=
  Quotient.map (fun x => halfPeriod b + x) (by
    rintro x y (h|h)
    · exact Or.inl (by rw [h])
    · exact Or.inr (by simp only [h,neg_add,neg_halfPeriod]))

theorem translate_add (b c : Tip) (x : FlatQuotient) :
    translate (b+c) x = translate b (translate c x) := by
  induction x using Quotient.inductionOn with
  | _ y => change quotientPoint (halfPeriod (b+c)+y) = quotientPoint (halfPeriod b+(halfPeriod c+y))
           rw [map_add, add_assoc]

theorem translate_tip (b c : Tip) :
    translate b (quotientPoint (halfPeriod c)) = quotientPoint (halfPeriod (b+c)) := by
  change quotientPoint (halfPeriod b+halfPeriod c) = _
  rw [map_add]

theorem quotient_tip_injective : Injective (fun b => quotientPoint (halfPeriod b)) := by
  intro b c h
  rcases (Quotient.exact h : signSetoid.r (halfPeriod b) (halfPeriod c)) with h | h
  · exact halfPeriod_injective h
  · exact halfPeriod_injective (h.trans (neg_halfPeriod c))

theorem shift_between_tips (b c : Tip) :
    ∃! d : Tip, translate d (quotientPoint (halfPeriod b)) = quotientPoint (halfPeriod c) := by
  simp only [translate_tip, quotient_tip_injective.eq_iff]
  exact ⟨c-b, sub_add_cancel _ _, fun d hd => (eq_sub_iff_add_eq).2 hd⟩

private theorem coord_norm (x : ZMod 2) (hx : x ≠ 0) :
    ‖ZMod.toAddCircle x‖ = (1:ℝ)/2 := by
  have hx1 : x = 1 := by fin_cases x <;> first | rfl | exact (hx rfl).elim
  rw [hx1, ← Nat.cast_one (R := ZMod 2), ZMod.toAddCircle_natCast]
  simpa using AddCircle.norm_half_period_eq (1:ℝ)

/-- Open balls of radius 1/4 around distinct half-periods are disjoint in the sup metric. -/
theorem tip_balls_disjoint :
    Pairwise (Disjoint on (fun b : Tip => ball (halfPeriod b) (1/4 : ℝ))) := by
  intro b c hbc
  obtain ⟨i,hi⟩ : ∃ i, b i ≠ c i := Function.ne_iff.mp hbc
  have hdist : (1:ℝ)/2 ≤ dist (halfPeriod b) (halfPeriod c) := by
    rw [dist_eq_norm, ← map_sub]
    calc
      _ = ‖halfPeriod (b-c) i‖ := (coord_norm _ (sub_ne_zero.mpr hi)).symm
      _ ≤ _ := norm_le_pi_norm _ i
  exact ball_disjoint_ball (by linarith)
end Ricci5.Kummer
