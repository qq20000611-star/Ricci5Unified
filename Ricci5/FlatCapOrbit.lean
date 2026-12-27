import Ricci5.CapOrbit
import Mathlib.MeasureTheory.Group.Measure

/-! The cap integral hypotheses on T⁴/{±1}, with its pushed-forward invariant measure. -/
noncomputable section
open Set Function Metric MeasureTheory
namespace Ricci5.Kummer

theorem translate_zero (x : FlatQuotient) : translate 0 x = x := by
  induction x using Quotient.inductionOn with
  | _ y => change quotientPoint (halfPeriod 0+y) = quotientPoint y
           simp

private theorem tip_add_self (b : Tip) : b+b = 0 := by
  funext i
  exact (show ∀ z : ZMod 2, z+z = 0 by decide) (b i)

theorem translate_involutive (b : Tip) : Involutive (translate b) := by
  intro x
  rw [← translate_add,tip_add_self,translate_zero]

theorem measurable_quotientPoint : Measurable quotientPoint := measurable_quotient_mk''

theorem measurable_translate (b : Tip) : Measurable (translate b) := by
  apply measurable_from_quotient.mpr
  exact measurable_quotientPoint.comp ((measurable_const (a:=halfPeriod b)).add measurable_id)

def quotientTranslate (b : Tip) : FlatQuotient ≃ᵐ FlatQuotient where
  toFun := translate b
  invFun := translate b
  left_inv := translate_involutive b
  right_inv := translate_involutive b
  measurable_toFun := measurable_translate b
  measurable_invFun := measurable_translate b

def quotientMeasure (μ : Measure Torus) : Measure FlatQuotient := μ.map quotientPoint

theorem quotientTranslate_preserving (μ : Measure Torus) [μ.IsAddLeftInvariant] (b : Tip) :
    MeasurePreserving (quotientTranslate b) (quotientMeasure μ) (quotientMeasure μ) := by
  refine ⟨measurable_translate b, ?_⟩
  unfold quotientMeasure
  change Measure.map (translate b) (Measure.map quotientPoint μ) = _
  rw [Measure.map_map (measurable_translate b) measurable_quotientPoint]
  change Measure.map (quotientPoint ∘ (fun x : Torus => halfPeriod b+x)) μ = _
  have hs : Measurable (fun x : Torus => halfPeriod b+x) := (measurable_const (a:=halfPeriod b)).add measurable_id
  rw [← Measure.map_map measurable_quotientPoint hs]
  exact congrArg (Measure.map quotientPoint) (measurePreserving_add_left μ (halfPeriod b)).map_eq

def tipBall (b : Tip) : Set FlatQuotient := quotientPoint '' ball (halfPeriod b) (1/4 : ℝ)

theorem preimage_tipBall (b : Tip) : quotientPoint ⁻¹' tipBall b = ball (halfPeriod b) (1/4 : ℝ) := by
  ext x
  constructor
  · rintro ⟨y,hy,he⟩
    rcases (Quotient.exact he : signSetoid.r y x) with h|h
    · simpa only [h] using hy
    · have hd : dist y (halfPeriod b) = dist x (halfPeriod b) := calc
        _ = dist (-x) (-(halfPeriod b)) := congrArg₂ dist h (neg_halfPeriod b).symm
        _ = _ := dist_neg_neg _ _
      change dist x (halfPeriod b) < 1/4
      rw [← hd]
      exact hy
  · intro hx
    exact ⟨x,hx,rfl⟩

theorem measurableSet_tipBall (b : Tip) : MeasurableSet (tipBall b) := by
  apply measurableSet_quotient.mpr
  change MeasurableSet (quotientPoint ⁻¹' tipBall b)
  rw [preimage_tipBall]
  exact measurableSet_ball

theorem quotient_balls_disjoint : Pairwise (Disjoint on tipBall) := by
  intro b c h
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ hc
  have : x ∈ quotientPoint ⁻¹' tipBall c := hc
  rw [preimage_tipBall] at this
  exact disjoint_left.mp (tip_balls_disjoint h) hx this

theorem translate_tipBall (b c : Tip) : quotientTranslate b '' tipBall c = tipBall (b+c) := by
  have move (b c : Tip) {z : FlatQuotient} (hz : z ∈ tipBall c) :
      translate b z ∈ tipBall (b+c) := by
    obtain ⟨x,hx,rfl⟩ := hz
    refine ⟨halfPeriod b+x, ?_, rfl⟩
    simpa only [mem_ball, map_add, dist_add_left] using hx
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact move b c hy
  · intro hz
    refine ⟨translate b z, ?_, translate_involutive b z⟩
    simpa only [← add_assoc,tip_add_self,zero_add] using move b (b+c) hz

/-- A concrete measured orbit. Scaling the torus Haar measure is allowed. -/
def flatCapOrbit (μ : Measure Torus) [μ.IsAddLeftInvariant] : CapOrbit (quotientMeasure μ) where
  prototype := tipBall 0
  measurable := measurableSet_tipBall 0
  translate := quotientTranslate
  preserving := quotientTranslate_preserving μ
  disjoint := by
    simpa only [translate_tipBall, add_zero] using quotient_balls_disjoint

def standardFlatCapOrbit : CapOrbit (quotientMeasure (volume : Measure Torus)) :=
  flatCapOrbit volume

end Ricci5.Kummer
