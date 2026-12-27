import Ricci5.KummerMongePolarization

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Localization of the polarized determinant. Its dependence on a
potential is local and linear after polarization. -/
noncomputable section
open Set Function Filter Topology
open scoped Manifold
namespace Ricci5.Kummer.Forms
open CanonicalForm CapMetric RadialHodge RealGeometry

theorem mixed_in_frame (P : BackgroundScale) {f g : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) f) (hg : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) g)
    {y : Resolved} (F : SurfaceFrame y) (ha : y∈F.index.active P.S) :
    mixedDensity P f g y=formPfCross (exactKahlerChart F f) (exactKahlerChart F g)/
      (P.chartMatrix F.index F.parameter).determinant := by
  have hs : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) (fun x => f x+g x) := hf.add hg
  rw [mixedDensity,mongeDensity_in_frame P hs 0 F ha,mongeDensity_in_frame P hf 0 F ha,
    mongeDensity_in_frame P hg 0 F ha]
  simp only [densityInFrame,zero_smul,zero_add,exactKahler_add hf hg,baseForm_pf,formPfCross]; ring

theorem mixed_add_left (P : BackgroundScale) {f g v : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) f) (hg : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) g)
    (hv : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) v) (y : Resolved) :
    mixedDensity P (fun x => f x+g x) v y=mixedDensity P f v y+mixedDensity P g v y := by
  let F := P.frame y
  have hs : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) (fun x => f x+g x) := hf.add hg
  rw [mixed_in_frame P hs hv F (P.frame_active y),mixed_in_frame P hf hv F (P.frame_active y),
    mixed_in_frame P hg hv F (P.frame_active y),exactKahler_add hf hg,←add_div]
  congr 1
  simp only [formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply]; ring

theorem mixed_self (P : BackgroundScale) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) f) (y : Resolved) :
    mixedDensity P f f y=2*mongeDensity P f 0 y := by
  let F := P.frame y
  rw [mixed_in_frame P hf hf F (P.frame_active y),mongeDensity_in_frame P hf 0 F (P.frame_active y)]
  simp only [densityInFrame,zero_smul,zero_add,baseForm_pf]
  simp only [formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply]; ring

theorem ddc_eval_germ {u v : C2 → ℝ} {p : C2} (eqn : u=ᶠ[𝓝 p] v) :
    dOne (dc u) p=dOne (dc v) p := by
  apply Filter.EventuallyEq.extDeriv_eq
  filter_upwards [eqn.fderiv (𝕜:=ℝ)] with q hq
  change (asOne (dc u)) q=(asOne (dc v)) q
  simp only [asOne,dc,hq]

theorem ddc_zero_of_germ {u : C2 → ℝ} {p : C2} (h : u=ᶠ[𝓝 p] (fun _ => 0)) :
    dOne (dc u) p=0 := by
  rw [ddc_eval_germ h]
  apply ContinuousAlternatingMap.ext
  intro w
  rw [show w=![w 0,w 1] by funext k; fin_cases k <;> rfl,ddc_at contDiffAt_const]
  simp

theorem exact_zero_off_support {f : Resolved → ℝ} {y : Resolved} (F : SurfaceFrame y)
    (h : y∉tsupport f) : exactKahlerChart F f=0 := by
  have ht : Tendsto F.chart.symm (𝓝 F.parameter.val) (𝓝 y) := by
    simpa only [frame_inverse_parameter] using (F.chart.symm.continuousAt (frame_parameter_mem_target F)).tendsto
  have zero := (notMem_tsupport_iff_eventuallyEq.mp h).comp_tendsto ht
  change dOne (dc (inCoordinates F f)) F.parameter.val=0
  have germ : inCoordinates F f=ᶠ[𝓝 F.parameter.val] (fun _ => 0) := zero
  exact ddc_zero_of_germ germ

theorem mixed_zero_off_support (P : BackgroundScale) {f g : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) f) (hg : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) g)
    {y : Resolved} (h : y∉tsupport f) : mixedDensity P f g y=0 := by
  rw [mixed_in_frame P hf hg (P.frame y) (P.frame_active y),exact_zero_off_support _ h]
  simp [formPfCross,formPf,pf]

end Ricci5.Kummer.Forms
