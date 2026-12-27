import Ricci5.KummerWeightedFlatKernel
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Shift

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Integration by parts on the actual punctured torus. A classical solution
on the regular set, with the Euclidean radial weight in the lifted flat charts,
meets the hypotheses of the distributional removal theorem. -/
noncomputable section
open Set Filter Topology Function MeasureTheory Metric
namespace Ricci5.Kummer.FlatHodge
open Hopf

def shift (i : Fin 4) (t : ℝ) (x : Torus) : Torus := x+wrap (t • (Pi.single i 1 : Source))

@[simp] theorem shift_zero (i : Fin 4) (x : Torus) : shift i 0 x=x := by simp [shift]

theorem shift_add (i : Fin 4) (s t : ℝ) (x : Torus) : shift i (s+t) x=shift i t (shift i s x) := by
  simp [shift,add_smul,wrap_add,add_assoc]

private theorem shift_time (i : Fin 4) (x : Torus) : Continuous (fun t : ℝ => shift i t x) := by
  exact continuous_const.add (continuous_wrap.comp (continuous_id.smul continuous_const))

private theorem shift_space (i : Fin 4) (t : ℝ) : Continuous (shift i t) := continuous_id.add continuous_const

private theorem circle_integrable {f : Torus → ℂ} (hf : Continuous f) : Integrable f flatVolume :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- A coordinate derivative of a globally C¹ periodic scalar has mean zero. -/
theorem integral_axis_zero (i : Fin 4) {f g : Torus → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ x, HasDerivAt (fun t : ℝ => f (shift i t x)) (g x) 0) : (∫ x, g x ∂flatVolume)=0 := by
  let F (t : ℝ) (x : Torus) := f (shift i t x)
  let G (t : ℝ) (x : Torus) := g (shift i t x)
  let B : C(Torus,ℂ) := ⟨g,hg⟩
  have hD (x : Torus) (t : ℝ) : HasDerivAt (fun s => F s x) (G t x) t := by
    have h : HasDerivAt (fun s : ℝ => f (shift i s (shift i t x))) (G t x) (t-t) := by
      simpa only [sub_self] using hd (shift i t x)
    have he (s : ℝ) : shift i (s-t) (shift i t x)=shift i s x := by
      rw [←shift_add]; congr 1; ring
    simpa only [F,he] using h.comp_sub_const t t
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=flatVolume) (x₀:=(0:ℝ))
    (F:=F) (F':=G) (bound:=fun _ => ‖B‖) (s:=Metric.ball (0:ℝ) 1) (Metric.ball_mem_nhds _ zero_lt_one)
    (Eventually.of_forall fun t => (hf.comp (shift_space i t)).aestronglyMeasurable)
    (circle_integrable (hf.comp (shift_space i 0))) (hg.comp (shift_space i 0)).aestronglyMeasurable
    (Eventually.of_forall fun x t _ => B.norm_coe_le_norm (shift i t x)) (integrable_const _)
    (Eventually.of_forall fun x t _ => hD x t)).2
  have hi : (fun t => ∫ x, F t x ∂flatVolume)=fun _ : ℝ => ∫ x, f x ∂flatVolume := by
    funext t
    rw [flatVolume_eq_volume]
    exact integral_add_right_eq_self f _
  rw [hi] at h
  simpa [G] using h.unique (hasDerivAt_const 0 _)

private theorem cut_continuous {P : Set Torus} (hP : IsClosed P) {g c : Torus → ℂ}
    (hg : ContinuousOn g Pᶜ) (hc : Continuous c) (hz : ∀ x∈P, c =ᶠ[𝓝 x] 0) :
    Continuous (fun y => c y*g y) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases h : x∈P
  · apply (continuousAt_congr _).mpr (continuousAt_const (y:=(0:ℂ)))
    filter_upwards [hz x h] with y hy
    rw [show c y=0 from hy,zero_mul]
  · exact hc.continuousAt.mul (hg.continuousAt (hP.isOpen_compl.mem_nhds h))

private theorem grad_zero_near {φ : Test} {x : Torus} (h : (φ.val : Torus → ℂ) =ᶠ[𝓝 x] 0) (i : Fin 4) :
    (φ.grad i : Torus → ℂ) =ᶠ[𝓝 x] 0 := by
  filter_upwards [eventually_eventually_nhds.mpr h] with y hy
  have ht : Tendsto (fun t => shift i t y) (𝓝 0) (𝓝 y) := by simpa using (shift_time i y).continuousAt.tendsto (x:=0)
  have he : (fun t => φ.val (shift i t y)) =ᶠ[𝓝 0] fun _ => 0 := (show (φ.val : Torus → ℂ) =ᶠ[𝓝 y] 0 from hy).comp_tendsto ht
  exact (φ.axis i y).unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq he)

private theorem integrate_rows (v : Fin 4 → Fin 4 → Torus → ℂ) (h : ∀ i j, Integrable (v i j) flatVolume)
    (r : Fin 4) : equations (fun i j => ∫ x, v i j x ∂flatVolume) r=
      ∫ x, equations (fun i j => v i j x) r ∂flatVolume := by
  fin_cases r <;> simp (disch := fun_prop) [equations,integral_add,integral_sub]

/-- The classical first-order equations on the smooth part imply the tested
equations for all smooth periodic test functions supported off the punctures. -/
theorem classical_weak_off {P : Set Torus} (hP : IsClosed P) {f : Fin 4 → Torus → ℂ}
    {g : Fin 4 → Fin 4 → Torus → ℂ} (hf : ∀ j, ContinuousOn (f j) Pᶜ)
    (hg : ∀ i j, ContinuousOn (g i j) Pᶜ)
    (hd : ∀ i j x, x∉P → HasDerivAt (fun t : ℝ => f j (shift i t x)) (g i j x) 0)
    (he : ∀ x, x∉P → equations (fun i j => g i j x)=0)
    (φ : Test) (hφ : ∀ x∈P, (φ.val : Torus → ℂ) =ᶠ[𝓝 x] 0) :
    equations (fun i j => ∫ x, φ.grad i x*f j x ∂flatVolume)=0 := by
  let U i j x := φ.grad i x*f j x
  let V i j x := φ.val x*g i j x
  have hU i j : Continuous (U i j) := cut_continuous hP (hf j) (φ.grad i).continuous
    (fun x hx => grad_zero_near (hφ x hx) i)
  have hV i j : Continuous (V i j) := cut_continuous hP (hg i j) φ.val.continuous hφ
  have hi i j : (∫ x, U i j x ∂flatVolume) = -(∫ x, V i j x ∂flatVolume) := by
    have hm := cut_continuous hP (hf j) φ.val.continuous hφ
    have hsum := integral_axis_zero i hm ((hU i j).add (hV i j)) (by
      intro x
      by_cases hx : x∈P
      · have ht : Tendsto (fun t => shift i t x) (𝓝 0) (𝓝 x) := by simpa using (shift_time i x).continuousAt.tendsto (x:=0)
        have hz := hφ x hx
        have heq : (fun t => φ.val (shift i t x)*f j (shift i t x)) =ᶠ[𝓝 0] fun _ => 0 := by
          filter_upwards [hz.comp_tendsto ht] with t ht'
          rw [show φ.val (shift i t x)=0 from ht',zero_mul]
        have ha : U i j x+V i j x=0 := by
          change φ.grad i x*f j x+φ.val x*g i j x=0
          rw [show φ.grad i x=0 from (grad_zero_near hz i).self_of_nhds,
            show φ.val x=0 from hz.self_of_nhds]; ring
        change HasDerivAt _ (U i j x+V i j x) 0
        rw [ha]; exact (hasDerivAt_const 0 0).congr_of_eventuallyEq heq
      · simpa [U,V,shift,Pi.mul_def,Pi.add_apply] using (φ.axis i x).mul (hd i j x hx))
    change (∫ x : Torus, U i j x+V i j x ∂flatVolume)=0 at hsum
    rw [integral_add (circle_integrable (hU i j)) (circle_integrable (hV i j))] at hsum
    exact eq_neg_of_add_eq_zero_left hsum
  have zeroRows (x : Torus) : equations (fun i j => V i j x)=0 := by
    by_cases hx : x∈P
    · have hz : φ.val x=0 := (hφ x hx).self_of_nhds
      funext r; fin_cases r <;> simp [V,hz,equations]
    · funext r
      have hb := congrFun (he x hx) r
      have hfact : equations (fun i j => V i j x) r=φ.val x*equations (fun i j => g i j x) r := by
        fin_cases r <;> simp [V,equations] <;> ring
      rw [hfact,hb]; simp
  funext r
  change equations (fun i j => ∫ x, U i j x ∂flatVolume) r=0
  simp_rw [hi]
  have hneg : equations (fun i j => -(∫ x, V i j x ∂flatVolume)) r =
      -equations (fun i j => ∫ x, V i j x ∂flatVolume) r := by
    fin_cases r <;> simp [equations] <;> ring
  rw [hneg,integrate_rows V (fun i j => circle_integrable (hV i j)),show
    (fun x => equations (fun i j => V i j x) r) = fun _ => 0 from funext fun x => congrFun (zeroRows x) r]
  simp

/-- Euclidean radius in the same centred covering coordinates used by the K3 charts. -/
def euclideanRadius (p x : Torus) : ℝ := Real.sqrt (Hopf.mass (centered (x-p)))

theorem euclideanRadius_compare {p x : Torus} (hr : dist x p≤1/4) :
    dist x p / shapeBound ≤ euclideanRadius p x ∧
      euclideanRadius p x ≤ (2*shapeBound) * dist x p := by
  let z := centered (x-p)
  have hnorm : dist x p / shapeBound ≤ ‖z‖ ∧ ‖z‖ ≤ shapeBound * dist x p := by
    rw [dist_eq_norm] at hr ⊢
    exact ⟨(div_le_iff₀ shape_pos).mpr ((norm_centered_quarter hr).trans_eq (mul_comm _ _)),
      norm_centered_le _⟩
  have hs := Real.sq_sqrt (Hopf.mass_nonneg z)
  have hpos := Real.sqrt_nonneg (Hopf.mass z)
  suffices h : ‖z‖ ≤ Real.sqrt (Hopf.mass z) ∧ Real.sqrt (Hopf.mass z) ≤ 2*‖z‖ from
    ⟨hnorm.1.trans h.1,h.2.trans ((mul_le_mul_of_nonneg_left hnorm.2 (by norm_num :
      (0:ℝ) ≤ 2)).trans_eq (mul_assoc _ _ _).symm)⟩
  constructor
  · apply (pi_norm_le_iff_of_nonneg hpos).mpr
    intro i
    rw [Real.norm_eq_abs,abs_le]
    have h := Hopf.component_le_mass z i
    constructor <;> nlinarith
  · have hb (i : Fin 4) : z i^2≤‖z‖^2 := by
      rw [←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm z i) 2
    have hmass : Hopf.mass z≤4*‖z‖^2 := by
      unfold Hopf.mass; linarith [hb 0,hb 1,hb 2,hb 3]
    nlinarith [norm_nonneg z]

/-- Classical limit theorem in the original negative weight, with Euclidean
neighbourhoods and growth constants chosen independently at all sixteen points. -/
theorem classical_flat_limit_zero {f : Fin 4 → Torus → ℂ} {g : Fin 4 → Fin 4 → Torus → ℂ}
    {δ : ℝ} (hδ : -2<δ) (hδ' : δ≤0)
    (hf : ∀ j, ContinuousOn (f j) (range halfPeriod)ᶜ)
    (hg : ∀ i j, ContinuousOn (g i j) (range halfPeriod)ᶜ)
    (hd : ∀ i j x, x∉range halfPeriod → HasDerivAt (fun t => f j (shift i t x)) (g i j x) 0)
    (he : ∀ x, x∉range halfPeriod → equations (fun i j => g i j x)=0)
    (hweight : ∀ j (b : Tip), ∃ r : ℝ, 0<r ∧ ∃ C : ℝ, 0≤C ∧ ∀ x∈ball (halfPeriod b) (1/4), x≠halfPeriod b →
      euclideanRadius (halfPeriod b) x<r → ‖f j x‖≤C*euclideanRadius (halfPeriod b) x^δ)
    (hodd : ∀ j, (fun x : Torus => f j (-x)) =ᵐ[flatVolume] fun x => -f j x) :
    ∀ j, EqOn (f j) 0 (range halfPeriod)ᶜ := by
  apply weighted_flat_limit_zero hδ hf _ _ hodd
  · intro j b
    obtain ⟨r,hr,C,hC,H⟩ := hweight j b
    have sp := shape_pos
    refine ⟨min (r/(2*shapeBound)) (1/4),lt_min (by positivity) (by norm_num),
      C / shapeBound^δ,by positivity,?_⟩
    intro x hx hne
    have hd := lt_min_iff.mp (mem_ball.mp hx)
    have he := euclideanRadius_compare hd.2.le
    have ne := dist_pos.mpr hne
    have g := H x (mem_ball.mpr hd.2) hne
      (he.2.trans_lt (by rw [mul_comm];exact (lt_div_iff₀ (by positivity)).mp hd.1))
    apply g.trans
    apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (div_pos ne sp) he.1 hδ') hC).trans_eq
    rw [Real.div_rpow ne.le sp.le]
    ring
  · intro φ hφ
    exact classical_weak_off (finite_range (halfPeriod : Tip → Torus)).isClosed hf hg hd he φ
      (fun _ ⟨b,hb⟩ => hb ▸ hφ b)

end Ricci5.Kummer.FlatHodge
