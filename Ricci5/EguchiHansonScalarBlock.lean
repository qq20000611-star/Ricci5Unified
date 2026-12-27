import Ricci5.EguchiHansonScalarAncient
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Polynomial transverse decay supplies both hypotheses at infinity.
The exponent is measured on 1+fibreSquare and may be arbitrarily small. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer.EHMaximum
open CanonicalForm CapMetric

variable {a c T : ℝ} {f : Quantity}

structure EndPower (T : ℝ) (f : Quantity) where
  exponent : ℝ
  C : ℝ
  positive : 0<exponent
  nonneg : 0≤C
  bound : ∀ t≤T, ∀ z i x, f t z i x≤C*(1+fibreSquare x)^(-exponent)

theorem EndPower.upper (h : EndPower T f) : UpperBound T f := by
  refine ⟨h.C,fun t ht z i x => (h.bound t ht z i x).trans ?_⟩
  exact mul_le_of_le_one_right h.nonneg
    (Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (fibreSquare_nonneg x))
      (neg_nonpos.mpr h.positive.le))

theorem EndPower.vanish (h : EndPower T f) : VanishingEnd T f := by
  have e : Tendsto (fun u : ℝ => h.C*(1+u)^(-h.exponent)) atTop (𝓝 0) := by
    have r : Tendsto (fun u : ℝ => 1+u) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
    simpa [Function.comp_def] using! ((tendsto_rpow_neg_atTop h.positive).comp r).const_mul h.C
  intro ε he
  obtain ⟨R,v⟩ := eventually_atTop.mp (e.eventually_lt_const he)
  exact ⟨R,fun t ht z i x hx => (h.bound t ht z i x).trans (v _ hx).le⟩

structure ScalarBlock (a c T : ℝ) (f : Quantity) where
  heat : AncientSubheat a c T f
  equation : ∀ t≤T, ∀ z i p, heat.ft t z i p=c*heat.fzz t z i p+lap a (f t z i) p
  decay : EndPower T (fun t z i p => |f t z i p|)

theorem ScalarBlock.zero (h : ScalarBlock a c T f) (ha : 0<a) (hc : 0≤c) :
    ∀ t≤T, ∀ z i p, f t z i p=0 :=
  ancient_scalar_zero ha hc h.heat h.equation h.decay.upper h.decay.vanish

end Ricci5.Kummer.EHMaximum
