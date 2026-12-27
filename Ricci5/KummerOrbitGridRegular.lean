import Ricci5.KummerOrbitGridErrorMass

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 500000
local instance instGridRegularTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Labels → E} {S : Set Labels} {l : List ModeIncrement} {u : Labels}

/-- All normalized mixed differences are bounded, order by order. -/
def GridRegular (f : Labels → E) (S : Set Labels) : Prop :=
  ∀ n : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ l : List ModeIncrement, l.length = n →
    ∀ x, ModeGrid S l x → ‖modeDelta l f x‖ ≤ K

theorem grid_increment {x y : Labels} {r : ℝ} (rp : 0 < r) (h : dist y x ≤ r) :
    ∃ w : ModeIncrement, w.t = r ∧ ∀ z, w.move z = z+(y-x) := by
  have d : ‖r⁻¹ • (y-x)‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr rp).le,inv_mul_le_iff₀ rp,mul_one,←dist_eq_norm]
    exact h
  exact ⟨⟨_,d,r⟩,rfl,fun z => congrArg (z+·) (smul_inv_smul₀ rp.ne' (y-x))⟩

theorem GridRegular.continuous (h : GridRegular f S) : ContinuousOn f S := by
  obtain ⟨K,kp,bd⟩ := h 1
  suffices LipschitzOnWith ⟨K,kp⟩ f S from this.continuousOn
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy x hx
  by_cases e : y = x
  · simp [e]
  have rp := dist_pos.mpr e
  obtain ⟨w,a,b⟩ := grid_increment rp le_rfl
  have m : w.move x = y := by rw [b,add_sub_cancel]
  have g := bd [w] rfl x (show x ∈ w.domain S from ⟨hx,show w.move x ∈ S from m.symm ▸ hy⟩)
  change ‖w.t⁻¹ • (f (w.move x) - f x)‖ ≤ K at g
  rw [m,a,norm_smul,Real.norm_of_nonneg (inv_pos.mpr rp).le,inv_mul_le_iff₀ rp,mul_comm] at g
  rw [dist_eq_norm (f y)]
  exact g

theorem GridRegular.power (h : GridRegular f S) : ∃ K, ParallelPower f S 2 K := by
  obtain ⟨K,kp,bd⟩ := h 2
  refine ⟨4*K,?_⟩
  intro r hr x hx v hv vr w hw wr z hz zr t ht _ eq
  have rp : 0 < 2*r := mul_pos (by norm_num) hr.1
  obtain ⟨a,ea,ma⟩ := grid_increment rp ((dist_triangle_right w v x).trans
    (show dist w x + dist v x ≤ 2*r by linarith))
  obtain ⟨b,eb,mb⟩ := grid_increment rp ((dist_triangle_right v z x).trans
    (show dist v x + dist z x ≤ 2*r by linarith))
  have az : a.move z = t := by rw [ma,eq,add_sub_cancel]
  have av : a.move v = w := by rw [ma,add_sub_cancel]
  have bz : b.move z = v := by rw [mb,add_sub_cancel]
  have g : ModeGrid S [a,b] z := by
    change z ∈ b.domain (a.domain S)
    exact ⟨⟨hz,show a.move z ∈ S by rwa [az]⟩,show b.move z ∈ a.domain S by
      rw [bz]; exact ⟨hv,show a.move v ∈ S by rwa [av]⟩⟩
  have d := bd [a,b] rfl z g
  simp only [modeDelta,ModeIncrement.diff,bz,av,az,ea,eb,←smul_sub,norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr rp).le,inv_mul_le_iff₀ rp] at d
  rw [Real.rpow_two]
  exact d.trans_eq (by ring)


theorem ModeGrid.stable (grid : ModeGrid S l u) {T : ℝ → Set Labels}
    (h : ∀ x ∈ S, ∀ᶠ t in stepFilter, x ∈ T t) :
    ∀ᶠ t in stepFilter, ModeGrid (T t) l u := by
  induction l generalizing S T with
  | nil => exact h u grid.base
  | cons w l ih =>
    apply ih (S:=w.domain S) (T:=fun t => w.domain (T t)) grid
    intro x hx
    exact (h x hx.1).and (h (w.move x) hx.2)

theorem ModeGrid.limit (grid : ModeGrid S l u) {F : ℝ → Labels → E}
    (h : ∀ x ∈ S, Tendsto (fun t => F t x) stepFilter (𝓝 (f x))) :
    Tendsto (fun t => modeDelta l (F t) u) stepFilter (𝓝 (modeDelta l f u)) := by
  induction l generalizing S f F with
  | nil => exact h u grid.base
  | cons w l ih =>
    apply ih (S:=w.domain S) (F:=fun t => w.diff (F t)) (f:=w.diff f) grid
    intro x hx
    exact ((h _ hx.2).sub (h _ hx.1)).const_smul _

variable [CompleteSpace E]

theorem GridRegular.diff (h : GridRegular f S) (op : IsOpen S) (hu : u ∈ S) :
    DifferentiableAt ℝ f u := by
  obtain ⟨K,k⟩ := h.power
  exact (k.differentiable (by norm_num) (op.mem_nhds hu)
    (h.continuous.continuousAt (op.mem_nhds hu))).1

theorem GridRegular.direction (h : GridRegular f S) (op : IsOpen S)
    {p : Labels} (hp : ‖p‖ ≤ 1) :
    GridRegular (fun x => fderiv ℝ f x p) S := by
  intro n
  obtain ⟨K,kp,k⟩ := h (n+1)
  refine ⟨K,kp,?_⟩
  intro r len x grid
  let w := fun t : ℝ => ModeIncrement.mk p hp t
  have d (v) (hv : v ∈ S) :
      Tendsto (fun t => (w t).diff f v) stepFilter (𝓝 (fderiv ℝ f v p)) :=
    hasLineDerivAt_iff_tendsto_slope_zero.mp ((h.diff op hv).hasFDerivAt.hasLineDerivAt p)
  have g (v) (hv : v ∈ S) : ∀ᶠ t in stepFilter, v ∈ (w t).domain S := by
    have m : Tendsto (fun t : ℝ => v+t • p) stepFilter (𝓝 v) := by
      simpa using (tendsto_const_nhds (x:=v)).add
        ((tendsto_id (x:=stepFilter)).mono_right nhdsWithin_le_nhds |>.smul_const p)
    filter_upwards [m (op.mem_nhds hv)] with t ht using ⟨hv,ht⟩
  apply le_of_tendsto (grid.limit (F:=fun t => (w t).diff f) d).norm
  filter_upwards [grid.stable (T:=fun t => (w t).domain S) g] with t ht
  exact k (w t::r) (by simp [len]) x ht

theorem GridRegular.smooth (h : GridRegular f S) (op : IsOpen S) :
    ContDiffOn ℝ ∞ f S := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing f with
  | zero => rw [Nat.cast_zero,contDiffOn_zero]; exact h.continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen op]
    refine ⟨fun x hx => (h.diff op hx).differentiableWithinAt,by simp,contDiffOn_clm_apply.mpr ?_⟩
    intro p
    by_cases e : p = 0
    · simp only [e,map_zero]
      exact contDiffOn_const
    have ep := norm_ne_zero_iff.mpr e
    have a : ‖‖p‖⁻¹ • p‖ ≤ 1 := by
      rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ ep]
    apply ((ih (h.direction op a)).const_smul ‖p‖).congr
    intro x _
    simp only [map_smul,smul_inv_smul₀ ep]

end Ricci5.Kummer.Forms.IndependentMarking
