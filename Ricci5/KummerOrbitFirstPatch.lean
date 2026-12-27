import Ricci5.KummerOrbitVariationSource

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
local instance instFirstPatchTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup


structure FirstPatch (d D B ε U : ℝ) (J : ℕ → ℝ) (c C r : ℝ) where
  z : ScalePatch d D B ε
  M : Labels → IndependentMarking
  P : BackgroundScale
  s : Tip → Bool
  R : ℝ
  hr : R ∈ Ioo (0:ℝ) r
  p : Labels
  u : Labels
  v : Labels
  hv : ‖v‖ ≤ 1
  atlas : ∀ w, (M w).atlas = P
  info : ∀ᶠ w in 𝓝 u, (M w).Realizes (relativePeriod (R^8) p w) s ∧
    ∀ b, magnitude ((p+w) b) ∈ Icc c C
  em : z.b.M = M u
  ea : z.b.a = R^8
  Y : C2 → ChartTriple
  V : C2 → ChartTriple
  cl : RowsClosed Y
  sm : ∀ x ∈ modeBall, ContDiffAt ℝ ∞ V x
  bd : ∀ n, ∀ x ∈ modeBall, ∀ l, Short l → l.length ≤ n → ‖jetList l V x‖ ≤ J n
  mass : ∀ t ∈ Ioo (0:ℝ) (1/2),
    (∫ x in closedBall (0:C2) t, ‖Y x‖^2 ∂windowHaar) ≤ U*z.b.weight^2
  eq : ∀ x ∈ modeBall, ∀ j, z.symbol x (Y x) j =
    -(crossRow j (z.X x) (V x) + Complex.normSq z.b.site.i.areaCoefficient •
      gramRate M (fun w => normalizer (R^8) (p+w)) v u (z.b.site.point x) j)

theorem first_patch_interior {d D U c : ℝ} (hd : 0 < d) (hD : 0 < D) (up : 0 ≤ U)
    (hc : 0 < c) (C B : ℝ) (J : ℕ → ℝ) :
    ∃ ε r : ℝ, 0 < ε ∧ 0 < r ∧ ∀ t ∈ Ioo (0:ℝ) (1/2), ∀ n,
      WeightedInterior (fun a : FirstPatch d D B ε U J c C r => a.z.b.weight) FirstPatch.Y t n := by
  obtain ⟨ε,ep,lin⟩ := linear_patch_orders hd hD B
  obtain ⟨η,hp,base⟩ := patch_normalized_sup hd hD B
  obtain ⟨r,rp,gram⟩ := scale_gram_rate (d:=d) hc hD C
  refine ⟨min ε η,r,lt_min ep hp,rp,?_⟩
  let I := FirstPatch d D B (min ε η) U J c C r
  let z : I → ScalePatch d D B ε := fun a =>
    ⟨a.z.b,a.z.seq,a.z.sol,a.z.small,a.z.size.trans (min_le_left _ _),a.z.reg,a.z.low⟩
  let w : I → ScalePatch d D B η := fun a =>
    ⟨a.z.b,a.z.seq,a.z.sol,a.z.small,a.z.size.trans (min_le_right _ _),a.z.reg,a.z.low⟩
  let δ : I → ℝ := fun a => a.z.b.weight
  let X : I → C2 → ChartTriple := fun a => a.z.X
  let G : I → C2 → Fin 3 → Period := fun a x =>
    gramRate a.M (fun w => normalizer (a.R^8) (a.p+w)) a.v a.u (a.z.b.site.point x)
  have dp (a : I) : 0 < δ a := a.z.b.weight_pos
  have src (n) : UniformMass (fun a => applyTriple (z a).symbol (removeWeight δ FirstPatch.Y a)) n := by
    obtain ⟨K,kp,est⟩ := gram n
    have bv : UniformJetSup (fun a : I => a.V) n := by
      intro t ht
      exact ⟨J n ^ 2,sq_nonneg _,fun a l ls len x hx => pow_le_pow_left₀ (norm_nonneg _)
        (a.bd n x (closedBall_subset_ball ht.2 hx) l ls len) 2⟩
    refine variation_source_mass δ dp X FirstPatch.V G _
      (fun a => Complex.normSq a.z.b.site.i.areaCoefficient)
      (fun a => ⟨Complex.normSq_nonneg _,a.z.b.site.area_bounds.2⟩)
      (fun a => a.z.reg) (fun a => a.sm) n ((base n).reindex w) bv kp ?_ ?_
    · intro a j x hx l ls len
      exact est a.R a.hr a.M a.P a.s a.p a.u a.atlas a.info a.v a.hv a.z.b a.em a.ea
        a.z.small j x (closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 2)
          (ball_subset_closedBall hx)) l ls len
    · intro a x hx j
      change a.z.symbol x ((δ a)⁻¹ • a.Y x) j = _
      rw [map_smul,Pi.smul_apply,a.eq x hx j]
  exact lin z FirstPatch.Y δ dp (fun a => a.cl)
    (fun t ht => ⟨U,up,fun a => a.mass t ht⟩) src

theorem first_patch_orders {d D U c : ℝ} (hd : 0 < d) (hD : 0 < D) (up : 0 ≤ U)
    (hc : 0 < c) (C B : ℝ) (J : ℕ → ℝ) :
    ∃ ε r : ℝ, 0 < ε ∧ 0 < r ∧ ∃ K : ℕ → ℝ, (∀ n, 0 ≤ K n) ∧
    ∀ a : FirstPatch d D B ε U J c C r, WeightedSpatialOrders a.Y K a.z.b.a a.z.b.y := by
  obtain ⟨ε,r,ep,rp,est⟩ := first_patch_interior hd hD up hc C B J
  refine ⟨ε,r,ep,rp,?_⟩
  let δ := fun a : FirstPatch d D B ε U J c C r => a.z.b.weight
  have all := est (1/4) (by constructor <;> norm_num)
  choose K kp bd using all
  refine ⟨K,kp,?_⟩
  intro a n x hx L
  have e : L = K n * δ a := by unfold L;rw [mul_div_assoc];rfl
  rw [e]
  exact bd n a n le_rfl x hx

end Ricci5.Kummer.Forms.IndependentMarking
