import Ricci5.KummerOrbitScaleComposition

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
local instance instScalePostTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {ι E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {δ : ι → ℝ} {U X : ι → C2 → E}

theorem weighted_list_bound
    (s : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (X i) x)
    (b : ∀ r ∈ Ioo (0:ℝ) (1/2), ∀ n, WeightedInterior δ X r n)
    {r : ℝ} (hr : r ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i l, Short l → l.length ≤ n →
      ∀ x ∈ closedBall (0:C2) r, ‖jetList l (X i) x‖ ≤ C * δ i := by
  obtain ⟨R,lt,hi⟩ := exists_between hr.2
  obtain ⟨C,cp,bd⟩ := b R ⟨hr.1.trans lt,hi⟩ n
  refine ⟨C,cp,?_⟩
  intro i l hs hl x hx
  obtain ⟨m,hm,_,v,hv,e⟩ := all_list_directions (f:=X i)
    (fun z hz => (s i z hz).contDiffWithinAt) l hs hl
  rw [e x (closedBall_subset_ball hr.2 hx)]
  let L := iteratedFDeriv ℝ m (X i) x
  exact (L.le_opNorm v).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hv j))).trans
      (bd i m hm x (closedBall_subset_ball lt hx)).1)

def postGap (Φ : E → F) (U X : ι → C2 → E) (i : ι) :=
  Φ ∘ (U i + X i) - Φ ∘ U i

theorem weighted_composition [FiniteDimensional ℝ E] {K : Set E}
    (hk : IsCompact K) {Φ : E → F} (sm : ∀ x ∈ K, ContDiffAt ℝ ∞ Φ x)
    (p : ∀ i, 0 < δ i) (up : ∀ i, δ i ≤ 1)
    (a : ∀ i x, x ∈ modeBall → U i x ∈ K ∧ U i x + X i x ∈ K)
    (s : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (X i) x)
    (su : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (U i) x)
    (u : ∀ n, UniformJetSup U n)
    (b : ∀ r ∈ Ioo (0:ℝ) (1/2), ∀ n, WeightedInterior δ X r n) :
    ∀ r ∈ Ioo (0:ℝ) (1/2), ∀ n, WeightedInterior δ (postGap Φ U X) r n := by
  have reg (i x) (hx : x ∈ modeBall) : ContDiffAt ℝ ∞ (postGap Φ U X i) x :=
    ((sm _ (a i x hx).2).comp x ((su i x hx).add (s i x hx))).sub
      ((sm _ (a i x hx).1).comp x (su i x hx))
  intro R hR k
  apply weighted_interior p reg _ hR
  intro r hr
  obtain ⟨C,cp,bd⟩ := weighted_list_bound s b hr (k+1)
  obtain ⟨G,_,bg⟩ := u (k+1) r hr
  obtain ⟨L,lp,est⟩ := compact_jet_difference (k+1) hk sm (Real.sqrt G+C)
  refine ⟨(L*C)^2,sq_nonneg _,?_⟩
  intro i l hs hl x hx
  have m := closedBall_subset_ball hr.2 hx
  have sf := su i x m
  have sg : ContDiffAt ℝ ∞ (U i + X i) x := sf.add (s i x m)
  obtain ⟨hf,hg⟩ := a i x m
  have jets : PointJets (k+1) (U i) (U i+X i) x (Real.sqrt G+C) (C*δ i) := by
    intro w sh len
    rw [jet_add w sf (s i x m),add_sub_cancel_left]
    have h := Real.le_sqrt_of_sq_le (bg i w sh len x hx)
    have z := bd i w sh len x hx
    exact ⟨h.trans (le_add_of_nonneg_right cp),(norm_add_le _ _).trans
      (add_le_add h (z.trans (mul_le_of_le_one_right cp (up i)))),z⟩
  have h := est _ _ _ hf hg sf sg _ (mul_nonneg cp (p i).le) jets l hs hl
  let T : F →L[ℝ] F := (δ i)⁻¹ • ContinuousLinearMap.id ℝ F
  change ‖jetList l (T ∘ postGap Φ U X i) x‖^2 ≤ _
  rw [jet_linear l T (reg i x m)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  change ‖(δ i)⁻¹ • jetList l (Φ ∘ (U i + X i) - Φ ∘ U i) x‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (p i)),inv_mul_le_iff₀ (p i),
    jet_sub_finite (((sm _ hg).comp x sg).of_le (by simp))
      (((sm _ hf).comp x sf).of_le (by simp)) l hl]
  exact h.trans (le_of_eq (by ring))

end Ricci5.Kummer.Forms.IndependentMarking
