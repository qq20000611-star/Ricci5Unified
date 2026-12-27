import Ricci5.KummerA5Endpoint

/-! # A periodic representative for arbitrary integrable data on a single fundamental interval -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

/-- On the circle only the restriction to one fundamental interval matters.
Both hypotheses on the source are invariant under changes on null sets. -/
structure CircleL1 (p : Params) (ε : ℝ) (f : Fn) (M : ℝ) : Prop where
  int : IntegrableOn f (cell p)
  nn : 0 ≤ M
  growth : ∀ᵐ v ∂volume.restrict (cell p),
    v.1 < p.T → p.ρ 0 v ≤ ε → |f v| ≤ M * p.ρ 0 v ^ p.γ

def wrap (u : Point) : Point := (u.1,toIcoMod period_pos (-Real.pi) u.2)

theorem wrap_meas : Measurable wrap := by
  have d : Measurable (fun v : Point => toIcoDiv period_pos (-Real.pi) v.2) :=
    measurable_to_countable' fun i => tile_meas i
  have s := (measurable_of_countable fun i : ℤ => i • period).comp d
  have h : wrap = (fun v => (v.1,v.2-(toIcoDiv period_pos (-Real.pi) v.2) • period)) := by
    ext v
    · rfl
    exact eq_sub_of_add_eq (toIcoMod_add_toIcoDiv_zsmul _ _ _)
  rw [h]
  exact measurable_fst.prodMk (measurable_snd.sub s)

theorem wrap_eq {v : Point} (h : v.2 ∈ Ico (-Real.pi) Real.pi) : wrap v = v := by
  have l := (toIcoMod_eq_self period_pos (a:=-Real.pi) (b:=v.2)).mpr (by
    rw [show -Real.pi+period = Real.pi by unfold period; ring]; exact h)
  exact Prod.ext rfl l

theorem cell_wrap (p : Params) : ∀ᵐ v ∂volume.restrict (cell p), wrap v = v := by
  have l : volume.restrict (cell p) = volume.restrict (turn p.I) := by
    rw [Measure.volume_eq_prod ℝ ℝ,cell,turn,←Measure.prod_restrict,←Measure.prod_restrict,
      Measure.restrict_congr_set (Ico_ae_eq_Icc (a:=-Real.pi) (b:=Real.pi))]
  rw [l]
  filter_upwards [ae_restrict_mem (turn_meas (H:=p.I) measurableSet_Icc)] with v h
  exact wrap_eq h.2

variable {p : Params} {ε M : ℝ} {f : Fn}

theorem CircleL1.measurable (a : CircleL1 p ε f M) :
    ∃ g : Fn, Measurable g ∧ f =ᵐ[volume.restrict (cell p)] g ∧
      ∀ v : Point, v.1 < p.T → p.ρ 0 v ≤ ε → |g v| ≤ M * p.ρ 0 v ^ p.γ := by
  let w := a.int.aestronglyMeasurable
  let g := w.mk f
  let S := {v : Point | v.1 < p.T ∧ p.ρ 0 v ≤ ε ∧ M * p.ρ 0 v ^ p.γ < |g v|}
  have z : Measurable (p.ρ 0) := by unfold Params.ρ; fun_prop
  have y : Measurable (fun v => |g v|) := by simpa only [Real.norm_eq_abs] using! w.measurable_mk.norm
  have m : MeasurableSet S := (measurableSet_lt measurable_fst measurable_const).inter
    ((measurableSet_le z measurable_const).inter
      (measurableSet_lt (measurable_const.mul (z.pow_const _)) y))
  refine ⟨Sᶜ.indicator g,w.measurable_mk.indicator m.compl,?_,?_⟩
  · filter_upwards [w.ae_eq_mk,a.growth] with v l q
    have i : v ∈ Sᶜ := fun e => e.2.2.not_ge (by rw [show g v = f v from l.symm]; exact q e.1 e.2.1)
    rw [indicator_of_mem i]; exact l
  intro v h e
  by_cases i : v ∈ Sᶜ
  · rw [indicator_of_mem i]
    exact le_of_not_gt fun b => i ⟨h,e,b⟩
  rw [indicator_of_notMem i,abs_zero]
  exact mul_nonneg a.nn (Real.rpow_nonneg (p.ρ_nn _ _) _)

theorem CircleL1.representative (a : CircleL1 p ε f M) :
    ∃ g, WeightedL1 p 0 (min ε 1) g M ∧ f =ᵐ[volume.restrict (cell p)] g := by
  obtain ⟨w,m,l,s⟩ := a.measurable
  have t : f =ᵐ[volume.restrict (cell p)] w ∘ wrap := by
    filter_upwards [l,cell_wrap p] with v j e
    rw [Function.comp_apply,e]; exact j
  refine ⟨w ∘ wrap,⟨⟨m.comp wrap_meas,?_,a.int.integrable.congr t⟩,a.nn,?_⟩,t⟩
  · intro t _ x
    change w (t,toIcoMod period_pos (-Real.pi) (x+period)) = _
    rw [toIcoMod_add_right]; rfl
  intro v i e h
  have q := (Params.dx 0 i).trans (h.trans (min_le_right _ _))
  rw [sub_zero] at q
  have k : v.2 ∈ Ico (-Real.pi) Real.pi :=
    ⟨by linarith [Real.pi_gt_three,(abs_le.mp q).1],
      by linarith [Real.pi_gt_three,(abs_le.mp q).2]⟩
  rw [Function.comp_apply,wrap_eq k]
  exact s v e (h.trans (min_le_left _ _))

end Ricci5.Kummer.Terminal
