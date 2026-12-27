import Ricci5.KummerOrbitNormalMass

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
local instance instNormalCapTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

attribute [local instance] ScaleChart.inst

variable {d D : ℝ}

theorem ScaleChart.cap_width (z : ScaleChart d D) {b : Tip} {s : Bool}
    (eq : z.i = .cap b s) : z.width (1/64) := by
  rcases z with ⟨M,p,σ,A,h,det,hn,a,ha,strip,y,i,inst,o,r,t,e,rp,tp,dom,geom⟩
  change i = _ at eq
  subst i
  obtain ⟨_,_,_,rr,tt⟩ := geom
  change (1/64:ℝ)^4 * radiusAt a y ^ 4 ≤ (r*t)^2
  rw [rr,tt]
  exact le_of_eq (by ring)

theorem ModeSite.cap_comparison (s : ModeSite) {M : IndependentMarking} {b c : Tip}
    (hs : (M.tip b).scale.S < modeShell) {j : Bool} (eq : s.i = .cap c j)
    {x : C2} (hx : x ∈ modeBall) :
    s.read M (M.comparisonField b) x =
      if c = b then liftTwo s.r s.t (fixedMode (collarMark (M.tip b)) b j
        (M.tip b).scale.a (zoom s.o s.r s.t x)) else 0 := by
  have act : x ∈ M.collarAtlas.zoomDomain s.i s.o s.r s.t := by
    refine ⟨s.target hx,?_⟩
    have a : s.i.active M.collarAtlas.atlas.S = univ := by rw [eq];rfl
    rw [a]
    trivial
  rw [s.comparison_read M b hx]
  change M.collarAtlas.zoomField s.i s.o s.r s.t _ x = _
  rw [zoomField_test act (comparison_probe hs).1,zoomTest,eq]
  by_cases e : c = b <;> simp [comparisonTest,fixedTest,e]

def capGap (z : ScaleChart d D) (b : Tip) (j : Bool) (V : GlobalModeForm) (ρ : ℝ) :=
  ∫ x in closedBall (0:C2) ρ, ‖liftTwo z.r z.t
    (fixedMode (collarMark (z.M.tip b)) b j (z.M.tip b).scale.a (zoom z.o z.r z.t x)) -
    z.site.read z.M (z.M.inAtlas V) x‖^2 ∂windowHaar

theorem ScaleChart.cap_error (z : ScaleChart d D) {b c : Tip} {j : Bool}
    (hs : (z.M.tip b).scale.S < modeShell) (eq : z.i = .cap c j) (V : GlobalModeForm)
    {ρ : ℝ} (hp : ρ < 1/2) :
    (if c = b then capGap z b j V ρ else normalMass z V ρ) = normalErrorMass z b V ρ := by
  have e (x) (hx : x ∈ closedBall (0:C2) ρ) : z.site.read z.M (z.M.actualError b V) x =
      (if c = b then liftTwo z.r z.t (fixedMode (collarMark (z.M.tip b)) b j
        (z.M.tip b).scale.a (zoom z.o z.r z.t x)) else 0) - z.site.read z.M (z.M.inAtlas V) x := by
    erw [←z.site.cap_comparison hs (c:=c) (j:=j) eq (closedBall_subset_ball hp hx)]
    simp only [ModeSite.read,zoomField,actualError,Pi.sub_apply,map_sub]
  split <;> apply setIntegral_congr_fun measurableSet_closedBall <;> intro x hx <;>
    simp only [e x hx] <;> simp_all only [ite_true,ite_false,zero_sub,norm_neg]


theorem normal_cap_uniform {c : ℝ} (hc : 0 < c) (hd : 0 < d) (C D K : ℝ) :
    ∃ ε L : ℝ, 0 < ε ∧ 0 ≤ L ∧ ∀ R ∈ Ioo (0:ℝ) ε, ∀ {p v : Labels},
      (∀ b, magnitude (p b) ∈ Icc c C) → ‖v‖ ≤ c/4 →
      ∀ z : ScaleChart d D, z.p = relativePeriod (R^8) p v → z.a = R^8 →
      ∀ {q E H : ℝ} {u : ℕ → SmoothPotentialTriple},
      z.M.PointwiseSolution z.A (R^8) K q E H u →
      (∀ n, z.M.WeightedEnergyBall (R^8) K (u n)) →
      ∀ {g Z P Q}, z.M.GlobalModeData z.A u g Z P Q → ∀ i j, z.i = .cap i j →
      ∀ ρ < (1:ℝ)/2,
        capGap z i j (Q i) ρ ≤ L * (z.a^2 / (radiusAt z.a z.y)^2)^2 ∧
        (z.a^2)^2 * capGap z i j (Q i) ρ ≤ L * z.a^4 ∧
        ∀ b, i ≠ b → normalMass z (Q b) ρ ≤ L * (z.a^2 / (radiusAt z.a z.y)^2)^2 := by
  obtain ⟨δ,dp,cmp⟩ := comparison_uniform hc C
  obtain ⟨ε,L,ep,lp,err⟩ := normal_error_scale hc hd (by norm_num : (0:ℝ) < 1/64) C D K
  refine ⟨min δ ε,L,lt_min dp ep,lp,?_⟩
  intro R hr p v band hv z eq ea q E H u sol stay g Z P Q data i j h ρ hp
  have r := z.h
  rw [eq] at r
  have hs (b) := (cmp R ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩ band hv r b).1
  have a (b) := err R ⟨hr.1,hr.2.trans_le (min_le_right _ _)⟩ band hv z eq ea (z.cap_width h)
    sol stay data b ρ hp
  have own := a i
  rw [←z.cap_error (hs i) h _ hp] at own
  simp only [ite_true] at own
  refine ⟨own,?_,?_⟩
  · have al := radius_lower z.ha z.y
    have rp := z.ha.trans_le al
    have le := (div_le_one (sq_pos_of_pos rp)).mpr (pow_le_pow_left₀ z.ha.le al 2)
    have v := own.trans (mul_le_of_le_one_right lp (pow_le_one₀ (by positivity) le))
    exact (mul_le_mul_of_nonneg_left v (sq_nonneg _)).trans_eq (by ring)
  · intro b ne
    have k := a b
    rw [←z.cap_error (hs b) h _ hp] at k
    simpa only [ne,ite_false] using k

end Ricci5.Kummer.Forms.IndependentMarking
