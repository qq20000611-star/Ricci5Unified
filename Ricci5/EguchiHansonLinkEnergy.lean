import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic

/-! A finite-cylinder identity for a closed two-form ds ∧ u + β.
The pairing is B(s,t)=∫ u(s) ∧ β(t). Stokes on the link makes its
derivative in the second argument a symmetric kernel. -/
noncomputable section
open Set MeasureTheory Function
namespace Ricci5.EguchiHanson.Link

abbrev unitSegment := Icc (0:ℝ) 1

private theorem ftc {g f : ℝ → ℝ} {a b : ℝ} (ha : 0≤a) (hb : b≤1) (hab : a≤b)
    (cg : ContinuousOn g unitSegment) (cf : ContinuousOn f unitSegment)
    (d : ∀ t∈Ioo (0:ℝ) 1, HasDerivAt g (f t) t) :
    ∫ y in Icc a b, f y=g b-g a := by
  have sub : Icc a b ⊆ unitSegment := Icc_subset_Icc ha hb
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hab]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (cg.mono sub)
    (fun _ h => d _ (Ioo_subset_Ioo ha hb h))
  exact (cf.mono sub).intervalIntegrable_of_Icc hab

theorem transfer {B K : ℝ → ℝ → ℝ}
    (cB : ContinuousOn (uncurry B) (unitSegment ×ˢ unitSegment))
    (cK : ContinuousOn (uncurry K) (unitSegment ×ˢ unitSegment))
    (symm : ∀ s∈unitSegment, ∀ t∈unitSegment, K s t=K t s)
    (der : ∀ s∈unitSegment, ∀ t∈Ioo (0:ℝ) 1, HasDerivAt (B s) (K s t) t) :
    2*(∫ s in unitSegment, B s s)=(∫ s in unitSegment, B s 0)+(∫ s in unitSegment, B s 1) := by
  let L := fun s t : ℝ => if t≤s then K s t else 0
  have ik : Integrable (uncurry K) ((volume.restrict unitSegment).prod (volume.restrict unitSegment)) := by
    rw [Measure.prod_restrict]
    exact cK.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have il : Integrable (uncurry L) ((volume.restrict unitSegment).prod (volume.restrict unitSegment)) :=
    ik.indicator (measurableSet_le measurable_snd measurable_fst)
  have b (s) (hs : s∈unitSegment) : ContinuousOn (B s) unitSegment :=
    cB.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ h => ⟨hs,h⟩)
  have k (s) (hs : s∈unitSegment) : ContinuousOn (K s) unitSegment :=
    cK.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ h => ⟨hs,h⟩)
  have left (s) (hs : s∈unitSegment) : (∫ t in unitSegment, L s t)=B s s-B s 0 := by
    have eq : L s=(Iic s).indicator (K s) := rfl
    have sub : unitSegment ∩ Iic s=Icc 0 s := by ext; simp [unitSegment]; grind
    rw [eq,integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,inter_comm,sub]
    exact ftc le_rfl hs.2 hs.1 (b s hs) (k s hs) (der s hs)
  have right (t) (ht : t∈unitSegment) : (∫ s in unitSegment, L s t)=B t 1-B t t := by
    have eq : (fun s => L s t)=(Ici t).indicator (fun s => K s t) := rfl
    have sub : unitSegment ∩ Ici t=Icc t 1 := by ext; simp [unitSegment]; grind
    rw [eq,integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,inter_comm,sub]
    apply Eq.trans _ (ftc ht.1 le_rfl ht.2 (b t ht) (k t ht) (der t ht))
    exact setIntegral_congr_fun measurableSet_Icc (fun s h => symm s ⟨ht.1.trans h.1,h.2⟩ t ht)
  have eq := integral_integral_swap (f:=L) il
  rw [setIntegral_congr_fun measurableSet_Icc left,setIntegral_congr_fun measurableSet_Icc right] at eq
  have di : IntegrableOn (fun s => B s s) unitSegment :=
    (cB.comp (continuous_id.prodMk continuous_id).continuousOn (fun _ h => ⟨h,h⟩)).integrableOn_compact isCompact_Icc
  have bi (x) (hx : x∈unitSegment) : IntegrableOn (fun s => B s x) unitSegment :=
    (cB.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ h => ⟨h,hx⟩)).integrableOn_compact isCompact_Icc
  rw [integral_sub di (bi 0 ⟨le_rfl,zero_le_one⟩),integral_sub (bi 1 ⟨zero_le_one,le_rfl⟩) di] at eq
  linarith

end Ricci5.EguchiHanson.Link
