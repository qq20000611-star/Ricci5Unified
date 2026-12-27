import Ricci5.KummerRoundCriterion

variable [flatShapeData : Ricci5.Kummer.FlatShape]

noncomputable section
open Set MeasureTheory Real Filter Topology
namespace Ricci5.EguchiHanson.Link.Mode
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

/-! Integrate the polar derivative first. A constant extension of the derivative gives a
two-sided derivative of the coefficient even at the two ends of the angular box. -/

theorem average_cont {f : Angle → ℝ} (h : ContinuousOn f box) :
    ContinuousOn (fun x => ∫ y in square, f (x,y)) polar := by
  obtain ⟨C,hC⟩ := compact_box.exists_bound_of_continuousOn h
  have mi : MeasurableSet square := measurableSet_Icc.prod measurableSet_Icc
  refine continuousOn_of_dominated (F:=fun x y => f (x,y)) (bound:=fun _ => C)
    (fun x hx => (tor_int (tor_cont h hx)).aestronglyMeasurable)
    (fun x hx => ?_) (tor_int continuousOn_const) ?_
  · filter_upwards [ae_restrict_mem mi] with y hy
    exact hC _ ⟨hx,hy⟩
  · filter_upwards [ae_restrict_mem mi] with y hy
    exact h.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx,hy⟩)

def prolong (f g : ℝ → ℝ) (x : ℝ) :=
  f 0 + ∫ t in (0:ℝ)..x, g (projIcc 0 π pi_pos.le t)

theorem prolong_deriv (f : ℝ → ℝ) {g : ℝ → ℝ} (hg : ContinuousOn g polar)
    {x : ℝ} (hx : x ∈ polar) : HasDerivAt (prolong f g) (g x) x := by
  let G := fun t => g (projIcc 0 π pi_pos.le t)
  have c : Continuous G := hg.domRestrict.comp continuous_projIcc
  have d := (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 x)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt).const_add (f 0)
  have eq : G x = g x := by simp [G,projIcc_of_mem _ hx]
  rw [eq] at d
  exact d

theorem prolong_match {f g : Angle → ℝ} (hf : ContinuousOn f box) (hg : ContinuousOn g box)
    (d : ∀ z ∈ box, HasDerivAt (fun t => f (t,z.2)) (g z) z.1) {x : ℝ} (hx : x ∈ polar) :
    prolong (fun t => ∫ y in square, f (t,y)) (fun t => ∫ y in square, g (t,y)) x =
      ∫ y in square, f (x,y) := by
  have sub : Icc 0 x ⊆ polar := Icc_subset_Icc_right hx.2
  have hi : Integrable g ((volume.restrict (Icc 0 x)).prod (volume.restrict square)) := by
    rw [Measure.prod_restrict]
    exact (hg.mono (Set.prod_mono sub Subset.rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have e : (∫ t in Icc 0 x, ∫ y in square, g (t,y)) =
      ∫ y in square, ∫ t in Icc 0 x, g (t,y) :=
    integral_integral_swap (f:=fun t y => g (t,y)) hi
  have he (y : Tor) (hy : y ∈ square) :
      (∫ t in Icc 0 x, g (t,y)) = f (x,y) - f (0,y) := by
    have cg : ContinuousOn (fun t => g (t,y)) (Icc 0 x) :=
      hg.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨sub ht,hy⟩)
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hx.1]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t => f (t,y))
      _ (cg.intervalIntegrable_of_Icc hx.1)
    rw [uIcc_of_le hx.1]
    exact fun t ht => d (t,y) ⟨sub ht,hy⟩
  rw [prolong,intervalIntegral.integral_of_le hx.1,←integral_Icc_eq_integral_Ioc]
  have un : (∫ t in Icc 0 x, ∫ y in square, g ((projIcc 0 π pi_pos.le t : ℝ),y)) =
      ∫ t in Icc 0 x, ∫ y in square, g (t,y) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    simp [projIcc_of_mem _ (sub ht)]
  rw [un,e,setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) he,
    integral_sub (tor_int (tor_cont hf hx)) (tor_int (tor_cont hf (left_mem_Icc.mpr pi_pos.le))),
    add_sub_cancel]

end Ricci5.EguchiHanson.Link.Mode
