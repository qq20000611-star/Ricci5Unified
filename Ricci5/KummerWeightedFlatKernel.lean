import Ricci5.KummerPuncturedHodge
import Ricci5.KummerRadialCapacity

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The O(r^δ) hypothesis gives an L² representative directly. The flat-limit
vanishing is pointwise at every regular point, with arbitrary values at the punctures. -/
noncomputable section
open Set Function MeasureTheory Filter Topology Metric
namespace Ricci5.Kummer.FlatHodge

/-- Independent constants and neighbourhoods are allowed at each of the sixteen points. -/
def TipGrowth (f : Torus → ℂ) (δ : ℝ) : Prop :=
  ∀ b : Tip, ∃ r : ℝ, 0<r ∧ ∃ C : ℝ, 0≤C ∧
    ∀ x∈ball (halfPeriod b) r, x≠halfPeriod b → ‖f x‖≤C*(dist x (halfPeriod b))^δ

theorem growth_memLp {f : Torus → ℂ} {δ : ℝ} (hδ : -2<δ)
    (hc : ContinuousOn f (range halfPeriod)ᶜ) (hg : TipGrowth f δ) : MemLp f 2 flatVolume := by
  have hfinite : (range (halfPeriod : Tip → Torus)).Finite := finite_range _
  have hm : Measurable f := measurable_of_measurable_on_compl_finite _ hfinite
    (continuousOn_iff_continuous_restrict.mp hc).measurable
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  suffices h : LocallyIntegrable (fun x => ‖f x‖^2) flatVolume by
    simpa using h.integrableOn_isCompact isCompact_univ
  intro x
  by_cases hx : x∈range halfPeriod
  · obtain ⟨b,rfl⟩ := hx
    obtain ⟨r,hr,C,hC,H⟩ := hg b
    let p := halfPeriod b
    let U := ball p r
    have hb := ((radial_weight_memLp p hδ).const_mul C).add (memLp_const (‖f p‖))
    have hf : MemLp f 2 (flatVolume.restrict U) := by
      apply (hb.restrict U).of_le hm.aestronglyMeasurable
      filter_upwards [ae_restrict_mem (μ:=flatVolume) (s:=U) measurableSet_ball] with y hy
      change ‖f y‖≤‖C*dist y p^δ+‖f p‖‖
      have hnn := mul_nonneg hC (Real.rpow_nonneg (dist_nonneg (x:=y) (y:=p)) δ)
      rw [Real.norm_eq_abs,abs_of_nonneg (add_nonneg hnn (norm_nonneg _))]
      by_cases he : y=p
      · subst y; linarith
      · exact (H y hy he).trans (le_add_of_nonneg_right (norm_nonneg _))
    exact ⟨U,ball_mem_nhds p hr,(memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hf⟩
  · have hxc := hc.continuousAt (hfinite.isClosed.isOpen_compl.mem_nhds hx)
    have hbound : ∀ᶠ y in 𝓝 x, ‖f y‖<‖f x‖+1 :=
      hxc.norm.eventually_lt continuousAt_const (by linarith)
    obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hbound
    let U := ball x r
    have hf : MemLp f 2 (flatVolume.restrict U) :=
      MemLp.of_bound hm.aestronglyMeasurable (‖f x‖+1)
        ((ae_restrict_mem (μ:=flatVolume) (s:=U) measurableSet_ball).mono fun y hy => (hsub hy).le)
    exact ⟨U,ball_mem_nhds x hr,(memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hf⟩

/-- The kernel on the punctured flat quotient vanishes under the original local
weight (and, more generally, for δ > -2). Only tests away from the tips are used. -/
theorem weighted_flat_limit_zero {f : Fin 4 → Torus → ℂ} {δ : ℝ} (hδ : -2<δ)
    (hc : ∀ j, ContinuousOn (f j) (range halfPeriod)ᶜ) (hg : ∀ j, TipGrowth (f j) δ)
    (hw : ∀ φ : Test, (∀ b : Tip, (φ.val : Torus → ℂ) =ᶠ[𝓝 (halfPeriod b)] 0) →
      equations (fun i j => ∫ x, φ.grad i x*f j x ∂flatVolume)=0)
    (hodd : ∀ j, (fun x : Torus => f j (-x)) =ᵐ[flatVolume] fun x => -f j x) :
    ∀ j, EqOn (f j) 0 (range halfPeriod)ᶜ := by
  let hm j := growth_memLp hδ (hc j) (hg j)
  let u : OneForm := fun j => (hm j).toLp (f j)
  have he (j : Fin 4) : ((u j) : Torus → ℂ) =ᵐ[flatVolume] f j := (hm j).coeFn_toLp
  have hneg : MeasurePreserving (Neg.neg : Torus → Torus) flatVolume flatVolume := by
    rw [flatVolume_eq_volume]
    exact Measure.measurePreserving_neg _
  have hu : u=0 := by
    apply odd_punctured_kernel_zero
    · intro φ hφ
      have hE (i j : Fin 4) : testEntries φ u i j=∫ x, φ.grad i x*f j x ∂flatVolume := by
        apply integral_congr_ae
        filter_upwards [he j] with x hx
        rw [hx]
      simp_rw [show testEntries φ u=(fun i j => ∫ x, φ.grad i x*f j x ∂flatVolume) from funext fun i => funext (hE i)]
      exact hw φ (fun b => hφ _ ⟨b,rfl⟩)
    · intro j
      exact (hneg.quasiMeasurePreserving.ae_eq_comp (he j)).trans ((hodd j).trans (he j).neg.symm)
  intro j
  have hae : f j =ᵐ[flatVolume] 0 := by
    apply (he j).symm.trans
    rw [hu]
    exact Lp.coeFn_zero _ _ _
  have hopen := (finite_range (halfPeriod : Tip → Torus)).isClosed.isOpen_compl
  exact Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hae) hopen (hc j) continuousOn_const

end Ricci5.Kummer.FlatHodge
