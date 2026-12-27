import Ricci5.KummerOrbitRadialScale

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
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric


def shellCost (D J : ℝ) := (2*J)^2 * (6:ℝ)^(5/4:ℝ) * D^(117/16:ℝ)

theorem shell_power {a D J : ℝ} (ha : 0 < a) (hd : 0 < D)
    (P : BackgroundScale) (eq : P.S^4 = P.a) (le : P.a ≤ D*a)
    (y : Resolved) (hy : radiusAt a y ^ 2 ≤ 6*P.S) :
    (2*(P.S^14*J))^2 ≤ shellCost D J * localError a y := by
  have sp := P.hS
  have rp := ha.trans_le (radius_lower ha y)
  have pw : 0 < physicalWeight a y := Real.rpow_pos_of_pos rp _
  have h : physicalWeight a y ^ 2 ≤ (6:ℝ)^(5/4:ℝ)*P.S^(5/4:ℝ) := by
    rw [physicalWeight,← Real.rpow_mul_natCast rp.le,mul_comm (5/4:ℝ),Real.rpow_natCast_mul rp.le,
      ←Real.mul_rpow (by norm_num) sp.le]
    exact Real.rpow_le_rpow (sq_nonneg _) hy (by norm_num)
  have r : P.S^28 * P.S^(5/4:ℝ) ≤ D^(117/16:ℝ) * errorSize a^2 := by
    have t := Real.rpow_le_rpow P.ha.le le (by norm_num : (0:ℝ) ≤ 117/16)
    rw [←eq,←Real.rpow_natCast_mul sp.le,Real.mul_rpow hd.le ha.le] at t
    rw [errorSize,←Real.rpow_mul_natCast ha.le,mul_comm,←Real.rpow_add_natCast sp.ne']
    norm_num at t ⊢
    exact t
  rw [localError,←mul_div_assoc]
  apply (le_div_iff₀ (pow_pos pw 2)).mpr
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans ?_
  unfold shellCost
  have z := mul_le_mul_of_nonneg_left r
    (by positivity : 0 ≤ (2*J)^2*(6:ℝ)^(5/4:ℝ))
  linarith only [z]

theorem shell_source {D : ℝ} (hd : 0 < D) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ (M : IndependentMarking) {p : Labels} {s : Tip → Bool},
    M.Realizes p s → M.densityClose → ∀ {A : Mat}, A * intersection p * Aᵀ = 1 →
    ∀ {a : ℝ}, a ∈ Ioc (0:ℝ) coreRadius →
    ∀ (b : Tip) (u : Bool) [Nonempty (ChartIndex.cap b u).domain] (q : affineDomain),
    (M.tip b).scale.a ≤ D*a → a^2 ≤ (M.tip b).scale.S →
    radiusSq q.val < (3*coreRadius/4)^2 → ‖q.val.1‖ ≤ 1 → ∀ θ ∈ Ioc (0:ℝ) (1/64),
    let y := chartParam b u q
    SmallSource (M.zoomSeed (.cap b u) q.val θ (θ*radiusAt a y^2) A) (W*localError a y) := by
  obtain ⟨J,jp,bd⟩ := compact_zoom_jets (isCompact_closedBall (0:C2) 2)
    (show (0:ℝ) ≤ 1 from zero_le_one) 8 shellProfile_smooth
  refine ⟨shellCost D J,by unfold shellCost;positivity,?_⟩
  intro M p s h det A hn a ha b u inst q le hs sq slope θ ht y j x hx
  let P := (M.tip b).scale
  let t := θ * radiusAt a y^2
  have eq : P.S^4 = P.a := (h b).2.2.1
  obtain ⟨sm,jet⟩ := M.cap_seed_jet h det hn b u q.val θ t j
    ((M.cap_zoom_active ha b u q sq slope ht).1 hx)
  refine ⟨sm,?_⟩
  intro l ls ne len
  refine (pow_le_pow_left₀ (norm_nonneg _) (jet l ne) 2).trans ?_
  by_cases shell : radiusSq (zoom q.val θ t x) ∈ Icc P.S (2*P.S)
  · obtain ⟨rr,td,xm⟩ := shell_chart_location P q.val hs slope
      (cap_radius_bounds ha.1 b u q).2.2 ht hx shell.2
    have ht1 : |θ| ≤ 1 := by rw [abs_of_pos ht.1]; exact ht.2.trans (by norm_num)
    have z := bd _ ht1 td x xm l ls len
    change (2*‖jetList l (capRadial P q.val θ t) x‖)^2 ≤ _
    rw [cap_radial_profile P eq,jet_linear l _
      (shellProfile_smooth.comp (zoom_smooth _ _ _)).contDiffAt]
    refine le_trans ?_ (shell_power (J:=J) ha.1 hd P eq le y rr)
    apply pow_le_pow_left₀ (by positivity) _ 2
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have sp := P.hS
    simp only [_root_.smul_apply,ContinuousLinearMap.id_apply,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg (pow_pos sp 14).le]
    exact mul_le_mul_of_nonneg_left z (by positivity)
  · rw [cap_radial_off P q.val θ t shell l,norm_zero,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact mul_nonneg (by unfold shellCost;positivity) (localError_size ha.1 y).1

end Ricci5.Kummer.Forms.IndependentMarking
