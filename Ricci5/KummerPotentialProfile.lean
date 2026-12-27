import Ricci5.KummerRadialProfile

/-! A radial primitive in the square of the squared radius. Subtracting the
exceptional period before division removes the apparent pole on the bolt. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
namespace Ricci5.Kummer.Radial

def rootMomentum (a S t : ℝ) := Real.sqrt (t+a^4*cutoff (Real.sqrt t/S))
def boltSlope (a S t : ℝ) := (1+a^4*((cutoff (Real.sqrt t/S)-1)/t))/(2*(rootMomentum a S t+a^2))
def boltPrimitive (a S x : ℝ) := ∫ t in 0..x, boltSlope a S t

theorem rootMomentum_continuous (a S : ℝ) : Continuous (rootMomentum a S) :=
  Real.continuous_sqrt.comp (continuous_id.add (continuous_const.mul (cutoff_smooth.continuous.comp
    (Real.continuous_sqrt.div_const S))))

theorem rootMomentum_on_sq (a S x : ℝ) (hx : 0≤x) : rootMomentum a S (x^2)=momentum a S x := by
  simp [rootMomentum,momentum,Real.sqrt_sq hx]

private theorem inner_germ (a : ℝ) {S t : ℝ} (hS : 0<S) (ht : Real.sqrt t<S) :
    rootMomentum a S =ᶠ[𝓝 t] (fun y => Real.sqrt (y+a^4)) ∧
    boltSlope a S =ᶠ[𝓝 t] (fun y => 1/(2*(Real.sqrt (y+a^4)+a^2))) := by
  have h := Real.continuous_sqrt.continuousAt.eventually_lt continuousAt_const ht
  constructor <;> filter_upwards [h] with y hy <;>
    simp [boltSlope,rootMomentum,cutoff_inner ((div_lt_one hS).mpr hy).le]

private theorem root_arg_pos {a S t : ℝ} (ht : -(a^4)<t) :
    0<t+a^4*cutoff (Real.sqrt t/S) := by
  by_cases hp : 0<t
  · exact add_pos_of_pos_of_nonneg hp (mul_nonneg (by positivity) (cutoff_nonneg _))
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hp),zero_div,cutoff_inner (by norm_num),mul_one]
    linarith

theorem rootMomentum_smooth {a S t : ℝ} (hS : 0<S) (ht : -(a^4)<t) :
    ContDiffAt ℝ (⊤ : ℕ∞) (rootMomentum a S) t := by
  by_cases h : Real.sqrt t<S
  · apply ContDiffAt.congr_of_eventuallyEq _ (inner_germ a hS h).1
    exact (contDiffAt_id.add contDiffAt_const).sqrt (by dsimp; linarith)
  · have hn : 0<t := Real.sqrt_pos.mp (hS.trans_le (le_of_not_gt h))
    have harg : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => y+a^4*cutoff (Real.sqrt y/S)) t :=
      contDiffAt_id.add (contDiffAt_const.mul (cutoff_smooth.contDiffAt.comp t ((contDiffAt_id.sqrt hn.ne').div_const S)))
    exact harg.sqrt (root_arg_pos (S:=S) ht).ne'

theorem boltSlope_smooth {a S t : ℝ} (ha : 0<a) (hS : 0<S) (ht : -(a^4)<t) :
    ContDiffAt ℝ (⊤ : ℕ∞) (boltSlope a S) t := by
  by_cases h : Real.sqrt t<S
  · apply ContDiffAt.congr_of_eventuallyEq _ (inner_germ a hS h).2
    exact contDiffAt_const.div (contDiffAt_const.mul (((contDiffAt_id.add contDiffAt_const).sqrt
      (by dsimp; linarith)).add contDiffAt_const)) (by dsimp; positivity)
  · have hn : 0<t := Real.sqrt_pos.mp (hS.trans_le (le_of_not_gt h))
    have hc := cutoff_smooth.contDiffAt.comp t ((contDiffAt_id.sqrt hn.ne').div_const S)
    exact (contDiffAt_const.add (contDiffAt_const.mul ((hc.sub contDiffAt_const).div contDiffAt_id hn.ne'))).div
      (contDiffAt_const.mul ((rootMomentum_smooth hS ht).add contDiffAt_const))
      (by change 2*(Real.sqrt _+a^2)≠0; positivity)

theorem boltSlope_continuous {a S : ℝ} (ha : 0<a) (hS : 0<S) : Continuous (boltSlope a S) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases h : -(a^4)<t
  · exact (boltSlope_smooth ha hS h).continuousAt
  · have hn : t≤0 := (le_of_not_gt h).trans (neg_nonpos.mpr (by positivity : 0≤a^4))
    have hi : Real.sqrt t<S := by rwa [Real.sqrt_eq_zero_of_nonpos hn]
    apply ContinuousAt.congr_of_eventuallyEq _ (inner_germ a hS hi).2
    exact continuousAt_const.div (continuousAt_const.mul ((Real.continuous_sqrt.continuousAt.comp
      (continuousAt_id.add continuousAt_const)).add continuousAt_const)) (by dsimp; positivity)

theorem boltPrimitive_deriv {a S : ℝ} (ha : 0<a) (hS : 0<S) (t : ℝ) :
    HasDerivAt (boltPrimitive a S) (boltSlope a S t) t :=
  ((boltSlope_continuous ha hS).integral_hasStrictDerivAt 0 t).hasDerivAt

theorem boltPrimitive_smooth {a S t : ℝ} (ha : 0<a) (hS : 0<S) (ht : -(a^4)<t) :
    ContDiffAt ℝ (⊤ : ℕ∞) (boltPrimitive a S) t := by
  have h : ContDiffOn ℝ (⊤ : ℕ∞) (boltPrimitive a S) (Ioi (-(a^4))) := by
    apply (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).2
    refine ⟨fun x _ => (boltPrimitive_deriv ha hS x).differentiableAt.differentiableWithinAt,?_⟩
    rw [show deriv (boltPrimitive a S)=boltSlope a S by funext x; exact (boltPrimitive_deriv ha hS x).deriv]
    exact fun x hx => (boltSlope_smooth ha hS hx).contDiffWithinAt
  exact h.contDiffAt (isOpen_Ioi.mem_nhds ht)

theorem boltSlope_identity {a S t : ℝ} (ha : 0<a) (ht : -(a^4)<t) :
    a^2+2*t*boltSlope a S t=rootMomentum a S t := by
  by_cases hz : t=0
  · subst t
    simp [rootMomentum,cutoff_inner (by norm_num : (0:ℝ)≤1),show a^4=(a^2)^2 by ring,Real.sqrt_sq (sq_nonneg a)]
  have hh : rootMomentum a S t ^2=t+a^4*cutoff (Real.sqrt t/S) := Real.sq_sqrt (root_arg_pos (S:=S) ht).le
  have hn : 0<rootMomentum a S t+a^2 := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (sq_pos_of_pos ha)
  unfold boltSlope
  field_simp [hz,hn.ne']
  nlinarith [hh]

theorem rootMomentum_deriv {a S t : ℝ} (ha : 0<a) (hS : 0<S) (ht : 0≤t) :
    HasDerivAt (rootMomentum a S) (density a S (Real.sqrt t)/(2*rootMomentum a S t)) t := by
  rcases ht.eq_or_lt with eq|hp
  · subst t
    have hi : Real.sqrt 0<S := by simpa using hS
    have h := ((hasDerivAt_id (0:ℝ)).add_const (a^4)).sqrt (by dsimp; positivity)
    apply HasDerivAt.congr_of_eventuallyEq _ (inner_germ a hS hi).1
    simpa [rootMomentum,cutoff_inner (by norm_num : (0:ℝ)≤1),(inner_model a hS hS).2] using h
  · have hx := Real.sqrt_pos.mpr hp
    have he : rootMomentum a S =ᶠ[𝓝 t] fun x => momentum a S (Real.sqrt x) := by
      filter_upwards [lt_mem_nhds hp] with x h
      simp [rootMomentum,momentum,Real.sq_sqrt h.le]
    apply HasDerivAt.congr_of_eventuallyEq _ he
    convert (momentum_derivative a hS hx).comp t (Real.hasDerivAt_sqrt hp.ne') using 1
    · rfl
    rw [he.self_of_nhds]
    field_simp [hx.ne',(momentum_pos a S hx).ne']

theorem boltSlope_derivative_identity {a S t : ℝ} (ha : 0<a) (hS : 0<S) (ht : 0≤t) :
    boltSlope a S t+t*deriv (boltSlope a S) t=density a S (Real.sqrt t)/(4*rootMomentum a S t) := by
  have hi : -(a^4)<t := lt_of_lt_of_le (neg_lt_zero.mpr (pow_pos ha _)) ht
  have h := (boltSlope_smooth ha hS hi).differentiableAt (by simp)
  have hg : (fun x => a^2+2*x*boltSlope a S x) =ᶠ[𝓝 t] rootMomentum a S :=
    (lt_mem_nhds hi).mono (fun _ hx => boltSlope_identity ha hx)
  have lhs := ((((hasDerivAt_id t).const_mul 2).mul h.hasDerivAt).const_add (a^2))
  have eq := lhs.deriv.symm.trans (hg.deriv_eq.trans (rootMomentum_deriv ha hS ht).deriv)
  dsimp at eq
  rw [show density a S (Real.sqrt t)/(4*rootMomentum a S t)=
      (density a S (Real.sqrt t)/(2*rootMomentum a S t))/2 by ring,←eq]
  ring

end Ricci5.Kummer.Radial
