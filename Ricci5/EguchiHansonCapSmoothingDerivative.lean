import Ricci5.EguchiHansonCapSmoothing

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Directional derivatives of the affine averaging operator, computed on
either factor. The differentiated input only needs to be continuously
differentiable, and the kernel derivative acts on continuous inputs. -/
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped Convolution
namespace Ricci5.Kummer.CapSmoothing
open CanonicalForm

def kernelDir (v y : C2) : ℝ := fderiv ℝ kernel y v

theorem kernelDir_continuous (v : C2) : Continuous (kernelDir v) :=
  (kernel_smooth.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem kernelDir_compact (v : C2) : HasCompactSupport (kernelDir v) :=
  (kernel_compact.fderiv ℝ).comp_left (g := fun A : C2 →L[ℝ] ℝ => A v) rfl

theorem integrable_weight {k : C2 → ℝ} (hk : Continuous k) (hs : HasCompactSupport k)
    {g : C2 → ℂ} (hg : Continuous g) :
    Integrable (fun y => k y • g y) coordinateMeasure :=
  (hk.smul hg).integrable_of_hasCompactSupport (hs.smul_right)

theorem fderiv_average_kernel {g : C2 → ℂ} (hg : Continuous g) {r : ℝ} (hr : r ≠ 0)
    (x v : C2) : fderiv ℝ (average kernel g r) x v =
      r⁻¹ • average (kernelDir v) g r x := by
  let L := lsmul ℝ ℝ (E := ℂ)
  let G := fun z : C2 => g (r • z)
  have hG : LocallyIntegrable G coordinateMeasure :=
    (show Continuous G from hg.comp (show Continuous (fun z : C2 => r • z) by fun_prop)).locallyIntegrable
  have hk : ContDiff ℝ 1 kernel := kernel_smooth.of_le (by norm_num)
  have H := kernel_compact.hasFDerivAt_convolution_left L hk hG (r⁻¹ • x)
  have hd : HasFDerivAt (fun z : C2 => r⁻¹ • z) (r⁻¹ • ContinuousLinearMap.id ℝ C2) x :=
    by simpa only [Pi.smul_def, id_eq] using (hasFDerivAt_id (𝕜:=ℝ) x).const_smul r⁻¹
  rw [funext (average_eq_convolution hr kernel g)]
  change fderiv ℝ ((kernel ⋆[L,coordinateMeasure] G) ∘ (fun z : C2 => r⁻¹ • z)) x v = _
  rw [(H.comp x hd).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, map_smul]
  congr 1
  have hi := (kernel_compact.fderiv ℝ).convolutionExists_left (L.precompL C2)
    (hk.continuous_fderiv (by norm_num)) hG (r⁻¹ • x)
  rw [MeasureTheory.convolution_def, ContinuousLinearMap.integral_apply hi]
  simp [average, kernelDir, L, G, smul_sub, smul_smul, hr]

@[simp] theorem slope_zero (g : C2 → ℂ) (x v : C2) :
    slope g 0 x v = fderiv ℝ g x v := by simp [slope]

theorem fderiv_average_input {g : C2 → ℂ} (hg : ContDiff ℝ 1 g) {r : ℝ} (hr : r ≠ 0)
    (x v : C2) : fderiv ℝ (average kernel g r) x v =
      average kernel (fun z => fderiv ℝ g z v) r x := by
  let b := fun (t : ℝ) (y : C2) => kernel y • slope g t (x+t • v-r • y) v
  have hb : Continuous (fun t => ∫ y, b t y ∂coordinateMeasure) := by
    apply continuous_integral_fixed (K := tsupport kernel)
    · have hs := slope_continuous hg
      change Continuous (fun z : ℝ × C2 => kernel z.2 • slope g z.1 (x+z.1 • v-r • z.2) v)
      exact (kernel_smooth.continuous.comp continuous_snd).smul (hs.comp (show Continuous (fun z : ℝ × C2 => ((z.1,x+z.1 • v-r • z.2),v)) by fun_prop))
    · exact kernel_compact
    · intro t y hy
      simp [b, image_eq_zero_of_notMem_tsupport hy]
  have zero : (∫ y, b 0 y ∂coordinateMeasure) = average kernel (fun z => fderiv ℝ g z v) r x := by
    simp [b, average]
  have diff (t : ℝ) : average kernel g r (x+t • v) - average kernel g r x =
      t • ∫ y, b t y ∂coordinateMeasure := by
    have int (z : C2) := integrable_weight kernel_smooth.continuous kernel_compact
      (g := fun y => g (z-r • y)) (hg.continuous.comp (by fun_prop))
    rw [average, average, ←integral_sub (int _) (int _), ←integral_smul]
    apply integral_congr_ae
    filter_upwards with y
    rw [← smul_sub]
    have e := sub_eq_smul_slope hg t (x+t • v-r • y) v
    rw [show x+t • v-r • y-t • v = x-r • y by abel] at e
    rw [e]
    exact smul_comm _ _ _
  have hline : HasDerivAt (fun t : ℝ => average kernel g r (x+t • v))
      (average kernel (fun z => fderiv ℝ g z v) r x) 0 := by
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    have lim := (hb.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    rw [←zero]
    apply lim.congr'
    filter_upwards [self_mem_nhdsWithin] with t (ht : t≠0)
    simp [diff t, ht]
  have hd := (average_smooth kernel_smooth kernel_compact hg.continuous hr).differentiable
    (by norm_num) x
  have hpath : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa only [Pi.add_apply, Pi.add_def, id_eq, zero_add, one_smul] using
      (hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id (0:ℝ)).smul_const v)
  have eq := (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hpath (by simp)).unique hline
  exact eq

end Ricci5.Kummer.CapSmoothing
