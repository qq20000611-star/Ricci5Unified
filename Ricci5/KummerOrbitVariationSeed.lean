import Ricci5.KummerOrbitBackgroundRate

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
local instance instVariationSeedTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

def VariationSeed (M : Labels → IndependentMarking) (A : Labels → Mat)
    (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple)
    (u : Labels) (m D R θ K : ℝ) (G : ℕ → ℝ) : Prop :=
  ∀ b : ScaleChart m D, b.M = M u → b.A = A u → b.a = R^8 →
    ∀ v : Labels, ‖v‖ ≤ 1 →
    (∀ n, ∀ x ∈ modeBall, ∀ l, Short l → l.length ≤ n →
      ‖jetList l (b.site.backgroundRate M A v u) x‖ ≤ G n) ∧
    (b.width (min θ (1/64)) → ∀ r ∈ Ioo (0:ℝ) (1/2),
      (∫ x in closedBall (0:C2) r, ‖parameterField (solutionField T) v u b.site x‖^2 ∂windowHaar)
        ≤ K*b.weight^2)

def VariationCover (M : Labels → IndependentMarking)
    (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple)
    (u : Labels) (R θ K : ℝ) : Prop :=
  (M u).ScaleCover (R^8) θ fun y i o r t =>
    ∀ v : Labels, ‖v‖ ≤ 1 → ∀ ρ ∈ Ioo (0:ℝ) (1/2),
      (∫ x in closedBall (0:C2) ρ,
        ‖fderiv ℝ (fun z : Labels × C2 => patchLimit i o r t (correctionOrbit T z.1) z.2)
          (u,x) (v,0)‖^2 ∂windowHaar) ≤ K * localError (R^8) y

theorem VariationSeed.cover {M : Labels → IndependentMarking} {A : Labels → Mat}
    {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple}
    {u p : Labels} {s : Tip → Bool} {m D R θ K B : ℝ} {G : ℕ → ℝ}
    (seed : VariationSeed M A T u m D R θ K G) (rp : 0 < R) (tp : 0 < θ)
    (h : (M u).Realizes p s) (det : (M u).densityClose) (hn : A u * intersection p * (A u)ᵀ = 1)
    (strip : ∀ i, ((M u).tip i).scale.a ∈ Icc (m*R^8) (D*R^8))
    (sp : (M u).SpatialTriple (A u) (R^8) θ B (correctionOrbit T u)) :
    VariationCover M T u R θ K := by
  intro y
  obtain ⟨i,inst,o,l,t,eq,pr,pt,dom,geom,_⟩ := sp y
  refine ⟨i,inst,o,l,t,eq,pr,pt,dom,geom,?_⟩
  let b : ScaleChart m D := ⟨M u,p,s,A u,h,det,hn,R^8,pow_pos rp 8,strip,y,i,inst,o,l,t,eq,pr,pt,dom,by
    cases i with
    | cap => exact geom
    | window => exact ⟨geom.1,geom.2.2⟩⟩
  have wide : b.width (min θ (1/64)) := by
    change min θ (1/64)^4 * radiusAt (R^8) y ^ 4 ≤ (l*t)^2
    have pos : 0 ≤ min θ (1/64) := le_min tp.le (by norm_num)
    cases i with
    | cap =>
      obtain ⟨_,_,_,h₁,h₂⟩ := geom
      rw [h₁,h₂]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos (min_le_right _ _) 4)
        (pow_nonneg (le_trans (pow_pos rp 8).le (radius_lower (pow_pos rp 8) y)) 4)).trans_eq (by ring)
    | window =>
      obtain ⟨_,h₁,h₂⟩ := geom
      rw [h₂,h₁]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos (min_le_left _ _) 4)
        (pow_nonneg (le_trans (pow_pos rp 8).le (radius_lower (pow_pos rp 8) y)) 4)).trans_eq (by ring)
  intro v hv ρ hρ
  have e := (seed b rfl rfl rfl v hv).2 wide ρ hρ
  rw [b.weight_sq] at e
  exact e

end Ricci5.Kummer.Forms.IndependentMarking
