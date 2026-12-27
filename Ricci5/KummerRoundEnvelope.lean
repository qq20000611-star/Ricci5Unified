import Ricci5.KummerRoundRegular

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! A quadratic sine bound at both poles, uniform over the regular radii of the same cap. -/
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


open Hopf Metric EHBolt Ricci5.EguchiHanson

open Ricci5.EguchiHanson.AngularForms

open Ricci5.EguchiHanson.Link

def sineEnvelope (u : Link.Form) (C : ℝ) : Prop :=
  ∀ z ∈ Link.box, Link.Mode.numerator u z ≤ C * Real.sin z.1 ^ 2

theorem regular_numerator {u : Link.Form} (h : Link.Regular u) :
    ContinuousOn (Link.Mode.numerator u) Link.box := by
  have he := h.cext
  exact (((he 0).pow 2).add (((Real.continuous_sin.comp continuous_fst).continuousOn.pow 2).mul
    ((he 1).pow 2))).add (((he 2).add
      ((Real.continuous_cos.comp continuous_fst).continuousOn.mul (he 1))).pow 2)

theorem sineEnvelope.closed {u : Link.Form} {C : ℝ} (reg : Link.Regular u)
    (h : ∀ z : Link.Angle, z.1 ∈ Ioo (0:ℝ) Real.pi →
      Link.Mode.numerator u z ≤ C * Real.sin z.1 ^ 2) : sineEnvelope u C := by
  let U := Ioo (0:ℝ) Real.pi ×ˢ Link.az ×ˢ Link.az
  have e : closure U = Link.box := by
    unfold U
    rw [closure_prod_eq,closure_Ioo Real.pi_pos.ne,
      (isClosed_Icc.prod isClosed_Icc).closure_eq]
  intro z hz
  exact le_on_closure (s:=U) (f:=Link.Mode.numerator u) (g:=fun y => C * Real.sin y.1 ^ 2)
    (fun y hy => h y hy.1) (e.symm ▸ regular_numerator reg)
    (by fun_prop) (e.symm ▸ hz)

theorem round_envelope (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) {w : RealCovector} (hw : SmoothCovector w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : Tip, let P := (M.tip b).scale
      ∀ r ∈ radiiCell P.a P.S, sineEnvelope (smoothLink P.a r b w) (C*r^4/8) := by
  have ce : Continuous (M.exactEnergy w) := by
    have cp := M.positiveEnergy_continuous h hw
    have e : M.negativeEnergy w = M.positiveEnergy w - M.exactSquare w := by
      funext y
      rw [Pi.sub_apply,← M.energy_split h hw,sub_sub_cancel]
    exact cp.add (show Continuous (M.negativeEnergy w) by
      rw [e]; exact cp.sub (M.testMoment_continuous hw (M.exact_regular hw)))
  obtain ⟨C,bd⟩ := isCompact_univ.exists_bound_of_continuousOn ce.continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro b P r hr
  apply sineEnvelope.closed (smoothLink_regular P b hw hr)
  intro z hz
  have sp := Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2
  have rp := P.ha.trans hr.1
  let y := northInv b (eulerPoint P.a (coords r z))
  have hy : M.exactEnergy w y ≤ max C 0 :=
    (le_abs_self _).trans ((bd y (mem_univ _)).trans (le_max_left _ _))
  have e := (M.round_pointwise h hw b r z ⟨hr,hz⟩).trans
    (mul_le_mul_of_nonneg_left hy (show 0 ≤ r^3*Real.sin z.1/4 by positivity))
  change 2/r * (Link.Mode.numerator (linkPull P.a r (.cap b false) w) z / Real.sin z.1) ≤ _ at e
  have eq : Link.Mode.numerator (linkPull P.a r (.cap b false) w) z =
      Link.Mode.numerator (smoothLink P.a r b w) z := by
    simp only [Link.Mode.numerator,(smoothLink_eq P.a r b w (z:=z) hz.2).2]
  rw [eq] at e
  have g := mul_le_mul_of_nonneg_left e (show 0 ≤ r * Real.sin z.1 / 2 by positivity)
  convert g using 1 <;> field_simp
  ring

theorem sineEnvelope.poles {u : Link.Form} {C : ℝ} (h : sineEnvelope u C)
    {z : Link.Angle} (hz : z ∈ Link.box) (hs : Real.sin z.1 = 0) :
    Link.exterior u 0 z = 0 ∧ Link.exterior u 2 z + Real.cos z.1 * Link.exterior u 1 z = 0 := by
  have g := h z hz
  rw [Link.Mode.numerator,hs,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero,mul_zero] at g
  exact ⟨by nlinarith only [g,sq_nonneg (Link.exterior u 2 z + Real.cos z.1 * Link.exterior u 1 z)],
    by nlinarith only [g,sq_nonneg (Link.exterior u 0 z)]⟩

theorem sineEnvelope.continuous {u : Link.Form} {C : ℝ} (h : sineEnvelope u C)
    (reg : Link.Regular u) : ContinuousOn (Link.Mode.density u) Link.box := by
  intro z hz
  by_cases hs : Real.sin z.1 = 0
  · have zero : Link.Mode.density u z = 0 := by rw [Link.Mode.density,hs,div_zero]
    have top : Tendsto (fun y : Link.Angle => C * Real.sin y.1) (𝓝[Link.box] z) (𝓝 0) := by
      have c : Continuous (fun y : Link.Angle => C * Real.sin y.1) := by fun_prop
      simpa only [hs,mul_zero] using c.continuousWithinAt (x:=z) (s:=Link.box) |>.tendsto
    rw [ContinuousWithinAt,zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds top
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact Link.Mode.density_pos u y.1 hy.1 y.2
    · filter_upwards [self_mem_nhdsWithin] with y hy
      change Link.Mode.numerator u y / Real.sin y.1 ≤ C * Real.sin y.1
      rcases (Real.sin_nonneg_of_nonneg_of_le_pi hy.1.1 hy.1.2).eq_or_lt with e|e
      · simp [←e]
      exact (div_le_iff₀ e).mpr ((h y hy).trans_eq (by ring))
  · exact (regular_numerator reg z hz).div
      (Real.continuous_sin.comp continuous_fst).continuousWithinAt hs

end Ricci5.Kummer.Forms.IndependentMarking
