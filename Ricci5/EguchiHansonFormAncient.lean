import Ricci5.EguchiHansonFormCoordinates
import Ricci5.EguchiHansonParabolicBochner
import Ricci5.EguchiHansonScalarAncient

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Rigidity for the one-form block on the product. The hypothesis is
a component equation, not an assumed inequality for the norm. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer.EHMaximum
open CanonicalForm CapMetric

open Wirtinger
variable {a c T : ℝ} {ha : 0<a}

abbrev FormField := ℝ → ℝ → Bool → Vec

def height (ha : 0<a) (f : FormField) : Quantity :=
  fun t z i => realPair (inverse a ha) (f t z i) (f t z i)

structure AncientForm (ha : 0<a) (c T : ℝ) (f : FormField) where
  ft : FormField
  fz : FormField
  fzz : FormField
  continuous : ∀ i j, ContinuousOn
    (fun q : HeatPoint => (f q.1 q.2.1 i j).val q.2.2) (pastSet T)
  glue : ∀ t≤T, ∀ z, CoordinateAgreement (f t z)
  dt : ∀ t≤T, ∀ z i, FormDeriv (fun r => f r z i) (ft t z i) (Iic T) t
  dz : ∀ t≤T, ∀ z i, FormDeriv (fun y => f t y i) (fz t z i) univ z
  dzz : ∀ t≤T, ∀ z i, FormDeriv (fun y => fz t y i) (fzz t z i) univ z
  equation : ∀ t≤T, ∀ z i, RowEquation (inverse a ha) c (f t z i) (ft t z i) (fzz t z i)

variable {f : FormField}

theorem AncientForm.height_cont (h : AncientForm ha c T f) (i : Bool) :
    ContinuousOn (fun q : HeatPoint => height ha f q.1 q.2.1 i q.2.2) (pastSet T) := by
  have r (j k) : ContinuousOn
      (fun q : HeatPoint => (inverse a ha j k).val q.2.2) (pastSet T) :=
    ((smooth _).continuous.comp continuous_snd.snd).continuousOn
  have e (j) : ContinuousOn
      (fun q : HeatPoint => (raise (inverse a ha) (f q.1 q.2.1 i) j).val q.2.2) (pastSet T) := by
    simp only [raise,Fin.sum_univ_two,add_apply,mul_apply]
    exact ((r 0 j).mul (h.continuous i 0)).add ((r 1 j).mul (h.continuous i 1))
  simp only [height,realPair,pair,Fin.sum_univ_two,add_apply,mul_apply,cj_apply]
  exact Complex.continuous_re.comp_continuousOn
    (((e 0).mul (h.continuous i 0).star).add ((e 1).mul (h.continuous i 1).star))

def AncientForm.subheat (h : AncientForm ha c T f) (hc : 0≤c) :
    AncientSubheat a c T (height ha f) where
  ft t z i p := 2*realPair (inverse a ha) (h.ft t z i) (f t z i) p
  fz t z i p := 2*realPair (inverse a ha) (h.fz t z i) (f t z i) p
  fzz t z i p := 2*(realPair (inverse a ha) (h.fzz t z i) (f t z i) p+
    realPair (inverse a ha) (h.fz t z i) (h.fz t z i) p)
  continuous := h.height_cont
  glue t ht z := metric_glue ha (h.glue t ht z)
  dt t ht z i p := (h.dt t ht z i).square (inverse_volume ha) p
  dz t ht z i p := hasDerivWithinAt_univ.mp ((h.dz t ht z i).square (inverse_volume ha) p)
  dzz t ht z i p := hasDerivWithinAt_univ.mp
    (((h.dzz t ht z i).real (h.dz t ht z i) (inverse a ha) p).const_mul 2)
  smooth t _ z i := by
    have d := smooth (pair (inverse a ha) (f t z i) (f t z i))
    exact (Complex.reCLM.contDiff.comp d).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))
  pde t ht z i p := row_subheat ha hc (h.equation t ht z i) (h.fz t z i) p

theorem AncientForm.zero (h : AncientForm ha c T f) (hc : 0≤c)
    (b : UpperBound T (height ha f)) (d : VanishingEnd T (height ha f)) :
    ∀ t≤T, ∀ z i, f t z i=0 := by
  intro t ht z i
  funext j
  apply Wirtinger.ext
  intro p
  exact metric_definite ha (f t z i) p
    (le_antisymm ((h.subheat hc).nonpos ha hc b d t ht z i p)
      (metric_nonneg ha (f t z i) p)) j

end Ricci5.Kummer.EHMaximum
