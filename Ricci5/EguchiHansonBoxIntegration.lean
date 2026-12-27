import Ricci5.EguchiHansonEulerSupport
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Integration on the open Euler box. Endpoint values in the angular
directions are one-sided limits. No differentiability at a pole or
at the bolt is used. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
namespace Ricci5.EguchiHanson.AngularForms.FrameJet
open LocalMetric PeriodForm

def Balanced (l : ℝ) (f : ℝ → ℝ) :=
  ∃ c, Tendsto f (𝓝[>] 0) (𝓝 c) ∧ Tendsto f (𝓝[<] l) (𝓝 c)

theorem angular_line {g f : ℝ → ℝ} {l : ℝ} (hl : 0<l)
    (h : Balanced l g) (d : ∀ s∈Ioo 0 l, HasDerivAt g (f s) s)
    (i : IntegrableOn f (Ioo 0 l)) : (∫ s in Ioo 0 l, f s)=0 := by
  obtain ⟨c,u,v⟩ := h
  have b : IntervalIntegrable f volume 0 l := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hl.le]
    simpa only [IntegrableOn,Measure.restrict_congr_set Ioo_ae_eq_Ioc] using i
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,←intervalIntegral.integral_of_le hl.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hl d b u v,sub_self]

theorem radial_line {g f : ℝ → ℝ} {a : ℝ}
    (u : Tendsto g (𝓝[>] a) (𝓝 0)) (v : Tendsto g atTop (𝓝 0))
    (d : ∀ s∈Ioi a, HasDerivAt g (f s) s)
    (i : IntegrableOn f (Ioi a)) : (∫ s in Ioi a, f s)=0 := by
  let G : ℝ → ℝ := fun t => if t=a then 0 else g t
  have e (s) (m : s∈Ioi a) : G=ᶠ[𝓝 s]g := by
    filter_upwards [isOpen_Ioi.mem_nhds m] with y hy
    exact if_neg (ne_of_gt hy)
  have dG : ∀ s∈Ioi a, HasDerivAt G (f s) s :=
    fun s m => (d s m).congr_of_eventuallyEq (e s m)
  have hv : Tendsto G atTop (𝓝 0) := v.congr' (by
    filter_upwards [eventually_gt_atTop a] with t ht
    exact (e t ht).eq_of_nhds.symm)
  have c : ContinuousWithinAt G (Ici a) a := by
    rw [←continuousWithinAt_Ioi_iff_Ici]
    unfold ContinuousWithinAt
    rw [show G a=0 from if_pos rfl]
    exact u.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (e t ht).eq_of_nhds.symm)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto c dG i hv,show G a=0 from if_pos rfl,sub_self]

section
variable {X Y : Type*} [MeasureSpace X] [MeasureSpace Y]
  [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure Y)]
  {A : Set X} {B : Set Y} {f : X × Y → ℝ}

theorem first_axis (mb : MeasurableSet B) (i : IntegrableOn f (A ×ˢ B))
    (h : ∀ y∈B, IntegrableOn (fun x => f (x,y)) A → (∫ x in A, f (x,y))=0) :
    (∫ xy in A ×ˢ B, f xy)=0 := by
  rw [IntegrableOn,Measure.volume_eq_prod,←Measure.prod_restrict] at i
  rw [Measure.volume_eq_prod,←Measure.prod_restrict,integral_prod_symm f i]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem mb,i.prod_left_ae] with y hy iy
  exact h y hy iy

theorem other_axes (ma : MeasurableSet A) (i : IntegrableOn f (A ×ˢ B))
    (h : ∀ x∈A, IntegrableOn (fun y => f (x,y)) B → (∫ y in B, f (x,y))=0) :
    (∫ xy in A ×ˢ B, f xy)=0 := by
  rw [IntegrableOn,Measure.volume_eq_prod,←Measure.prod_restrict] at i
  rw [Measure.volume_eq_prod,←Measure.prod_restrict,integral_prod f i]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem ma,i.prod_right_ae] with x hx ix
  exact h x hx ix

end

end Ricci5.EguchiHanson.AngularForms.FrameJet
