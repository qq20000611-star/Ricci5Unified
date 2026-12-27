import Ricci5.KummerOrbitHolderDifference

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


def ParallelPower {E : Type} [NormedAddCommGroup E] (f : Labels → E)
    (S : Set Labels) (β L : ℝ) :=
  ∀ r ∈ Ioc (0:ℝ) 1, ∀ u ∈ S,
    ∀ v ∈ S, dist v u ≤ r → ∀ w ∈ S, dist w u ≤ r →
    ∀ z ∈ S, dist z u ≤ r → ∀ t ∈ S, dist t u ≤ r → w-v = t-z →
      ‖(f w-f v) - (f t-f z)‖ ≤ L * r^β

variable {b : ModeSite} {S : Set Labels} {f : Labels → C2 → ChartTriple}
    {X : Labels → b.Ltwo} {K : Set C2} {α : ℝ}

theorem CubicSite.parallel_power (a : CubicSite b S f X) (cp : IsCompact S)
    (hk : IsCompact K) (sub : K ⊆ modeBall) (rate : ParallelRate X S α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ParallelPower (fun v => f v x) S ((α+1)*(3/5)) C := by
  obtain ⟨D,dp,q⟩ := rate
  obtain ⟨R,L,rp,lp,h⟩ := a.bounds cp hk sub
  let B := (L+L)+(L+L)
  let H := cubicFactor B ((2*D)^2/b.massFactor)
  have bp : 0 ≤ B := by unfold B; positivity
  have le := le_max_right H (B/(R/3)^3)
  refine ⟨_,le_trans (by positivity) le,?_⟩
  intro x hx r hr u hu v hv dv w hw dw z hz dz t ht dt e
  have pr := hr.1
  let m := (r^(α+1:ℝ))^(1/5:ℝ)
  have mp : 0 < m := by unfold m; positivity
  obtain ⟨eq,pow⟩ := cubic_rate (by positivity : 0 < r^(α+1:ℝ))
  rw [Real.rpow_mul pr.le,←pow]
  obtain ⟨inside,p⟩ := h x hx
  obtain ⟨vb,vo⟩ := p v hv
  obtain ⟨wb,wo⟩ := p w hw
  obtain ⟨zb,zo⟩ := p z hz
  obtain ⟨tb,to'⟩ := p t ht
  by_cases small : 3*m ≤ R
  · have ct (i) (hi : i ∈ S) : ContinuousOn (f i) modeBall :=
      fun y hy => (a.regular i hi y hy).continuousAt.continuousWithinAt
    have d : ‖(X w-X v)-(X t-X z)‖ ≤ 2*D*m^5 := by
      have l : ‖w-v‖ ≤ 2*r := by
        rw [←dist_eq_norm]
        linarith only [dist_triangle_right w v u,dv,dw]
      apply (q r hr u hu v hv dv w hw dw z hz dz t ht dt e).trans
      apply (mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ D*r^α)).trans_eq
      unfold m
      rw [eq,Real.rpow_add_one pr.ne']
      ring
    have bd := b.cubic (((a.reads w hw).sub (a.reads v hv)).sub ((a.reads t ht).sub (a.reads z hz)))
      (((ct _ hw).sub (ct _ hv)).sub ((ct _ ht).sub (ct _ hz))) inside
      ((wo.sub vo).sub (to'.sub zo)) bp mp small d
    exact bd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg mp.le 3))
  · apply (norm_sub_le _ _).trans
    apply (add_le_add ((norm_sub_le _ _).trans (add_le_add wb vb))
      ((norm_sub_le _ _).trans (add_le_add tb zb))).trans
    have t' : R/3 ≤ m := by linarith
    exact (div_le_iff₀ (by positivity : 0 < (R/3)^3)).mp le |>.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) t' 3)
        (le_trans (by positivity) le))

variable {M : Labels → IndependentMarking}
    {P : BackgroundScale} {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple}

theorem VariationData.pointwise_power {A : Labels → Mat} (a : VariationData M A T P S)
    (h : CorrectionHolder M T S α) (hp : α ∈ Ioc (0:ℝ) 1)
    (b : ModeSite) (act : ∀ u ∈ S, b.active (M u))
    (hk : IsCompact K) (sub : K ⊆ modeBall) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ParallelPower
      (fun v => b.correction (correctionOrbit T v) x) S ((α+1)*(3/5)) C := by
  obtain ⟨X,k,_⟩ := a.cubic b act
  exact k.parallel_power a.bal.compact hk sub (a.parallel h hp b act k.reads)

end Ricci5.Kummer.Forms.IndependentMarking
