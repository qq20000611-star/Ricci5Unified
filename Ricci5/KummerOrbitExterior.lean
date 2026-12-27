import Ricci5.KummerOrbitFieldMass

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

/-- The conclusion also covers the first iterate for which the weighted
pointwise bound is not yet known. The constant is common to all windows. -/
def ExteriorEstimate (M : IndependentMarking) (T : SmoothPotentialTriple → SmoothPotentialTriple)
    (R k L : ℝ) (K : Set C2) (χ : C2 → ℝ) (C : ℝ) : Prop :=
  ∀ (w : Torus) [Nonempty (ChartIndex.window w).domain] (o : C2) {r : ℝ}, 0 < r →
    K ⊆ M.zoomDomain (.window w) o r r →
    ∀ v : C2, ‖v‖ ≤ 1 → ∀ n : ℕ, (∀ j ≤ n, M.WeightedEnergyBall (R^8) k (T^[j] originTriple)) →
    let b := T^[n+1] originTriple
    r^4 * (fieldMass (.window w) o r r K b + localMass (.window w) o r r K χ v b) ≤
      C * ((8*k^4+2*L)*R^60)

theorem exterior_estimate {K : Set C2} (hk : IsCompact K)
    {χ : C2 → ℝ} (hc : ContDiff ℝ ∞ χ) (sup : tsupport χ ⊆ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℝ, ∃ d : ℝ, 0 < d ∧ ∀ R ∈ Ioo (0:ℝ) d,
    ∀ (M : IndependentMarking) {p : Labels} {s : Tip → Bool}, M.Realizes p s →
    M.densityClose → ∀ (A : Mat), A * intersection p * Aᵀ = 1 →
    ∀ (g : GaugeMetric) (T : SmoothPotentialTriple → SmoothPotentialTriple),
    (∀ b, M.SolvesBalanceStep g A b (T b)) →
    ∀ L ≥ (0:ℝ), M.energyGap (T originTriple) originTriple ≤ L*R^60 →
      M.ExteriorEstimate T R k L K χ C := by
  by_cases ne : Nonempty IndependentMarking
  case neg =>
    exact ⟨1,one_pos,fun _ => ⟨1,one_pos,fun _ _ M => (ne ⟨M⟩).elim⟩⟩
  obtain ⟨N⟩ := ne
  let J : Set RowJetData := {(N.localRows (.window 0) 0,0)}
  have hj : IsCompact J := isCompact_singleton
  have kn : ∀ z ∈ J, negativeKernel z.1 := by
    intro z hz
    obtain rfl := mem_singleton_iff.mp hz
    exact N.localRows_kernel _ _
  obtain ⟨H,hp,pre⟩ := uniform_derivative_prefix hj kn hk hc sup
  obtain ⟨G,gp,bd⟩ := uniform_field_mass hj kn
  refine ⟨(1+H)*G,by positivity,?_⟩
  intro k
  obtain ⟨d,dp,get⟩ := pre k
  refine ⟨min d 1,lt_min dp one_pos,?_⟩
  intro R hR M p s h det A hn g T sol L lp base w inst o r hr sub v hv n prev
  have ra : R ∈ Ioc (0:ℝ) 1 := ⟨hR.1,(lt_min_iff.mp hR.2).2.le⟩
  have ha : R^8 ∈ Ioo (0:ℝ) d := ⟨pow_pos ra.1 _,
    (pow_le_of_le_one ra.1.le ra.2 (by decide : (8:ℕ) ≠ 0)).trans_lt (lt_min_iff.mp hR.2).1⟩
  let i := ChartIndex.window w
  have rows : MapsTo (rowJet (M.scaledRows i o r r)) K J := fun x _ =>
    mem_singleton_iff.mpr (flat_row_jet M N w o x hr)
  have step (a b) (wa : M.WeightedEnergyBall (R^8) k a) (wb : M.WeightedEnergyBall (R^8) k b) :=
    (sol a).energy_contraction (sol b) h hn det (wa.uniform h ha.1) (wb.uniform h ha.1)
  let D := (8*k^4+2*L)*R^60
  have dp' : 0 ≤ D := by have := ra.1;unfold D;positivity
  have bound (j : ℕ) (hj : j ≤ n) :
      fieldMass i o r r K (T^[j+1] originTriple) ≤ G * D / r^4 := by
    rw [le_div_iff₀ (pow_pos hr _),mul_comm _ (r^4),show r^4 = (r*r)^2 by ring,iterate_succ_apply']
    exact (bd M h det i o hr hr hk sub rows _).trans
      (mul_le_mul_of_nonneg_left (M.output_energy_at_scale h ra step base (prev j hj)) gp.le)
  have der := get _ ha M h det A hn g T sol i o hr hr sub rows v hv n prev
    (G*D/r^4) (by positivity) (by
      intro j hj
      rw [M.forcingMass_flat h w o r hk sub]
      exact bound j hj)
  refine (mul_le_mul_of_nonneg_left (add_le_add (bound n le_rfl) der) (pow_pos hr 4).le).trans ?_
  change r^4 * (G*D/r^4 + H*(G*D/r^4)) ≤ (1+H)*G*D
  apply le_of_eq
  field_simp

end Ricci5.Kummer.Forms.IndependentMarking
