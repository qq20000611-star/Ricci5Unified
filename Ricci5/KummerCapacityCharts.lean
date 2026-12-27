import Ricci5.KummerAffineParam
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Compactly supported smooth profiles in the flat coordinates of the covering torus.
The lift formula controls derivatives at the chart boundary as well as at the centre. -/
noncomputable section
open Set Function Filter Topology Metric
namespace Ricci5.Kummer.FlatHodge
open Hopf

@[simp] theorem wrap_zero : wrap 0=0 := wrap_origin_eq

theorem wrap_add (v w : Source) : wrap (v+w)=wrap v+wrap w := by
  rw [wrap,map_add,basisWrap_add];rfl

theorem wrap_sub (v w : Source) : wrap (v-w)=wrap v-wrap w := by
  rw [sub_eq_add_neg,wrap_add,wrap_neg,sub_eq_add_neg]

theorem norm_wrap_le (v : Source) : ‖wrap v‖≤ shapeBound*‖v‖ := wrap_bound _

theorem centered_wrap_quarter {v : Source} (hv : ‖v‖≤coreRadius) : centered (wrap v)=v :=
  centered_small ((basis_small hv).trans gate_le_quarter)

theorem wrap_centered_quarter {x : Torus} (hx : ‖x‖≤1/4) : wrap (centered x)=x :=
  wrap_centered_small hx

theorem basisWrap_sub (x y : Source) : basisWrap (x-y) = basisWrap x - basisWrap y :=
  funext fun _ => AddCircle.coe_sub _ _ _

private theorem signedCoord_bound (x : UnitAddCircle) : |signedCoord x|≤‖x‖ := by
  let a : UnitAddCircle := ((1:ℝ)/4:ℝ)
  have h₁ := abs_le.mp (abs_dist_sub_le x 0 (-a))
  have h₂ := abs_le.mp (abs_dist_sub_le x 0 a)
  simp only [dist_zero_right,dist_zero_left,norm_neg] at h₁ h₂
  change |(dist x (-a)-dist x a)/2|≤‖x‖
  exact abs_le.mpr ⟨by linarith [h₁.1,h₂.2],by linarith [h₁.2,h₂.1]⟩

theorem norm_latticeLift_le (x : Torus) : ‖latticeLift x‖≤‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (signedCoord_bound (x i)).trans (norm_le_pi_norm x i)

theorem norm_latticeLift_quarter {x : Torus} (hx : ‖x‖≤1/4) : ‖latticeLift x‖=‖x‖ :=
  le_antisymm (norm_latticeLift_le x) (by simpa only [basisWrap_lift hx] using norm_basisWrap (latticeLift x))

/-- Extend a compactly supported Euclidean profile by zero in the centred chart. -/
def chartProfile (p : Torus) (f : Source → ℂ) (x : Torus) : ℂ :=
  if ‖x-p‖<1/4 then f (latticeLift (x-p)) else 0

theorem chartProfile_zero {p x : Torus} {f : Source → ℂ} {R : ℝ}
    (hf : ∀ v, R<‖v‖ → f v=0) (hx : R<‖x-p‖) : chartProfile p f x=0 := by
  unfold chartProfile
  split_ifs with h
  · exact hf _ ((norm_latticeLift_quarter h.le).symm ▸ hx)
  · rfl

theorem chartProfile_zero_near {p x : Torus} {f : Source → ℂ} {R : ℝ}
    (hf : ∀ v, R<‖v‖ → f v=0) (hx : R<‖x-p‖) : chartProfile p f =ᶠ[𝓝 x] 0 := by
  filter_upwards [((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds hx)] with y hy
  exact chartProfile_zero hf hy

theorem chartProfile_continuous {p : Torus} {f : Source → ℂ} {R : ℝ}
    (hf : Continuous f) (hR : R<1/4) (ho : ∀ v, R<‖v‖ → f v=0) : Continuous (chartProfile p f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : ‖x-p‖<1/4
  · have h : ∀ᶠ y in 𝓝 x, ‖y-p‖<1/4 :=
      (isOpen_lt (continuous_id.sub (continuous_const (y:=p))).norm continuous_const).mem_nhds hx
    exact ((hf.comp (continuous_latticeLift.comp (continuous_id.sub continuous_const))).continuousAt).congr
      (h.mono fun y hy => (if_pos hy : chartProfile p f y=_).symm)
  · exact continuousAt_const.congr (chartProfile_zero_near ho (hR.trans_le (le_of_not_gt hx))).symm

/-- In a sufficiently small translation around x the signed lift is the ordinary affine lift. -/
theorem chartProfile_germ (p : Torus) (f : Source → ℂ) {x : Torus} (hx : ‖x-p‖<1/4) :
    (fun v => chartProfile p f (x+basisWrap v)) =ᶠ[𝓝 (0:Source)] (fun v => f (latticeLift (x-p)+v)) := by
  have h0 : ‖latticeLift (x-p)+(0:Source)‖<1/4 := by simpa using (norm_latticeLift_le _).trans_lt hx
  filter_upwards [(isOpen_lt (continuous_const.add continuous_id).norm continuous_const).mem_nhds h0] with v hv
  change ‖latticeLift (x-p)+v‖<1/4 at hv
  have he : x+basisWrap v-p=basisWrap (latticeLift (x-p)+v) := by
    rw [basisWrap_add,basisWrap_lift hx.le]; abel
  simp only [chartProfile,he,if_pos ((norm_basisWrap _).trans_lt hv),lift_basisWrap hv.le]

theorem chartProfile_basis_smooth {p : Torus} {f : Source → ℂ} {R : ℝ} (hR : R<1/4)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (ho : ∀ v, R<‖v‖ → f v=0) :
    ContDiff ℝ (⊤ : ℕ∞) (fun v => chartProfile p f (basisWrap v)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro v
  by_cases hx : ‖basisWrap v-p‖<1/4
  · have ht : Tendsto (fun y : Source => y-v) (𝓝 v) (𝓝 0) := by
      simpa [Pi.sub_def] using ((continuous_id.sub (continuous_const (y:=v))).continuousAt (x:=v)).tendsto
    have he := (chartProfile_germ p f hx).comp_tendsto ht
    apply ContDiffAt.congr_of_eventuallyEq (f:=fun y : Source => f (latticeLift (basisWrap v-p)+(y-v))) _ _
    · exact hf.contDiffAt.comp v (contDiffAt_const.add (contDiffAt_id.sub contDiffAt_const))
    · have hadd (a b : Torus) : a+(b-a)=b := by abel
      simpa only [comp_def,basisWrap_sub,hadd] using he
  · have he := (chartProfile_zero_near ho (hR.trans_le (le_of_not_gt hx))).comp_tendsto
        (continuous_basisWrap.continuousAt (x:=v))
    exact contDiffAt_const.congr_of_eventuallyEq he


theorem norm_centered_le (x : Torus) : ‖centered x‖ ≤ shapeBound*‖x‖ :=
  (basis_inv_bound _).trans (mul_le_mul_of_nonneg_left (norm_latticeLift_le x) shape_pos.le)

theorem norm_centered_quarter {x : Torus} (hx : ‖x‖≤1/4) :
    ‖x‖ ≤ shapeBound*‖centered x‖ := by
  simpa only [wrap_centered_quarter hx] using! norm_wrap_le (centered x)

theorem chartProfile_smooth {p : Torus} {f : Source → ℂ} {R : ℝ} (hR : R<1/4)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (ho : ∀ v, R<‖v‖ → f v=0) :
    ContDiff ℝ (⊤ : ℕ∞) (fun v => chartProfile p f (wrap v)) :=
  (chartProfile_basis_smooth (p:=p) hR hf ho).comp toBasis.contDiff

def flatPartial (f : Source → ℂ) (i : Fin 4) (v : Source) : ℂ :=
  fderiv ℝ f v (toBasis (Pi.single i 1))

private theorem wrap_line (i : Fin 4) (t : ℝ) :
    basisWrap (t • toBasis (Pi.single i 1))=wrap (t • (Pi.single i 1 : Source)) := by
  rw [wrap,map_smul]

theorem chartProfile_axis {p x : Torus} {f : Source → ℂ} {R : ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hR : R<1/4) (ho : ∀ v, R<‖v‖ → f v=0)
    (hd : ∀ (i : Fin 4) v, R<‖v‖ → flatPartial f i v=0) (i : Fin 4) :
    HasDerivAt (fun t : ℝ => chartProfile p f (x+wrap (t • (Pi.single i 1 : Source))))
      (chartProfile p (flatPartial f i) x) 0 := by
  by_cases hx : ‖x-p‖<1/4
  · let v : Source := toBasis (Pi.single i 1)
    have hline : HasDerivAt (fun t : ℝ => t • v) v 0 := by simpa using (hasDerivAt_id (0:ℝ)).smul_const v
    have h0 : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by simpa using hline.continuousAt.tendsto
    have he := (chartProfile_germ p f hx).comp_tendsto h0
    have h := (hf.differentiable (by norm_num) (latticeLift (x-p)+(0:ℝ) • v)).hasFDerivAt.comp_hasDerivAt
        0 (hline.const_add (latticeLift (x-p)))
    apply HasDerivAt.congr_of_eventuallyEq _ (by simpa only [comp_def,v,wrap_line] using he)
    simpa only [chartProfile,if_pos hx,flatPartial,zero_smul,add_zero,v,comp_def] using h
  · have hz := hR.trans_le (le_of_not_gt hx)
    have hc : Continuous (fun t : ℝ => x+wrap (t • (Pi.single i 1 : Source))) :=
      continuous_const.add (continuous_wrap.comp (continuous_id.smul continuous_const))
    have ht : Tendsto (fun t : ℝ => x+wrap (t • (Pi.single i 1 : Source))) (𝓝 0) (𝓝 x) := by
      simpa only [zero_smul,wrap_zero,add_zero] using (hc.continuousAt (x:=0)).tendsto
    have he := (chartProfile_zero_near ho hz).comp_tendsto ht
    rw [chartProfile_zero (hd i) hz]
    apply (hasDerivAt_const (0:ℝ) (0:ℂ)).congr_of_eventuallyEq
    simpa only [comp_def,Pi.zero_apply] using he

end Ricci5.Kummer.FlatHodge
