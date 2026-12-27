import Ricci5.KummerVoyageOrbit

/-! # Linear control of the folded axial distance by the cosine gauge -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Voyage

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens
open ALE (Spin)
open Outside (ρ component project duration)
open Outer (gauge off physical)
open Microscope (atTime angle Focus Grid)
open Panel.Stage.Series (Scene)
open AxialFamily (patch fits)
open Lens (zoom inspect inspectAll)
variable {z y : Y} {x : E} {t r s d T M α κ : ℝ} {j : J} {i : Ix}
    {F : Field} {U : J → Field}
variable [FlatShape] {L : Setup} {c : ℝ} {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1}
    {w : Batch (L:=L) e p n} {a : Stage L}
    {σ δ θ g R : ℕ → ℝ} {X : ℕ → E} {q : C2} {b : Bool}
open Kummer.Terminal Terminal.Mirror
open Outside (Above foot)
open BaseMetric (lateral height)
variable {x' : E} {U₀ : Tensor} {i₀ : Tip} {u v l B : ℝ}
def fold (t : ℝ) := Real.arccos (Real.cos t)

omit [FlatShape] in
theorem cosine (t : ℝ) : Real.cos (fold t) = Real.cos t :=
  Real.cos_arccos (Real.neg_one_le_cos t) (Real.cos_le_one t)

omit [FlatShape] in
theorem proximity (a : Tendsto (fun i => base L (σ i) (X i)) p (𝓝 0))
    (m : ∀ i, σ i ∈ Ico 0 (duration L)) :
    ∃ C > 0, ∀ᶠ i in p, |fold (X i 0) - L.z| ≤ C * base L (σ i) (X i) := by
  have h (i : ℕ) : |Mirror.q L.z (X i 0)| ≤ base L (σ i) (X i) := by
    apply le_of_sq_le_sq _ (base_nonneg _ _ _)
    rw [base_sq (m i),sq_abs]
    linarith [(m i).2]
  have l : Tendsto (fun i => Real.cos (X i 0)) p (𝓝 (Real.cos L.z)) := by
    rw [show Real.cos L.z = 0 + Real.cos L.z from (zero_add _).symm]
    have u : Tendsto (fun i => Mirror.q L.z (X i 0)) p (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        (Eventually.of_forall fun i => by rw [Real.norm_eq_abs]; exact h i) a
    simpa only [Mirror.q,sub_add_cancel] using u.add_const (Real.cos L.z)
  have t := Real.continuous_arccos.continuousAt.tendsto.comp l
  rw [Real.arccos_cos L.hz.1.le L.hz.2.le] at t
  obtain ⟨r,M,v,k,_,u⟩ := Mirror.q_small
    (show (Pattern.pair L.z L.hz).atEvent L.z from Or.inl rfl)
  refine ⟨M⁻¹,inv_pos.mpr k,?_⟩
  filter_upwards [t.eventually (Metric.closedBall_mem_nhds _ v)] with i d
  have a := u (fold (X i 0)) (by rw [Real.dist_eq] at d; exact d)
  rw [Mirror.q,cosine] at a
  rw [le_inv_mul_iff₀ k]
  exact a.trans (h i)

end Ricci5.Voyage
