import Ricci5.KummerB1

/-! A smooth change of relative parameters with bounds for all orders. The outer small factor is preserved also when it vanishes. -/
noncomputable section
open Set Function Filter Topology MeasureTheory Metric
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
open PeriodChart
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

namespace Length

structure Substitution (φ : Labels → Labels) (U V : Set Labels) (M : ℕ → ℝ) : Prop where
  op : IsOpen U
  maps : MapsTo φ U V
  smooth : ∀ u ∈ U, ContDiffAt ℝ ∞ φ u
  bounds : ∀ u ∈ U, ∀ n, ‖iteratedFDeriv ℝ n φ u‖ ≤ M n

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {φ : Labels → Labels} {U V : Set Labels} {M B : ℕ → ℝ} {u : Labels} {w : ℝ}

theorem Substitution.weighted (h : Substitution φ U V M) (hu : u ∈ U)
    {g : Labels → E} (hg : ContDiffAt ℝ ∞ g (φ u))
    (hw : 0 ≤ w) (bg : ∀ n, ‖iteratedFDeriv ℝ n g (φ u)‖ ≤ B n * w) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (g ∘ φ) u‖ ≤ frechetCompCost M B n * w := by
  have hf := h.smooth u hu
  have df : ContDiffAt ℝ n φ u := hf.of_le (by simp)
  have dg : ContDiffAt ℝ n g (φ u) := hg.of_le (by simp)
  obtain ⟨T,t,opT,hT⟩ := _root_.mem_nhds_iff.mp (dg.eventually (by simp))
  obtain ⟨S,s,opS,hS⟩ := _root_.mem_nhds_iff.mp ((df.eventually (by simp)).and
    (hf.continuousAt.eventually (opT.mem_nhds hT)))
  have sf : ContDiffOn ℝ n φ S := fun _ hy => (s hy).1.contDiffWithinAt
  have sg : ContDiffOn ℝ n g T := fun y hy =>
    (show ContDiffAt ℝ n g y from t hy).contDiffWithinAt
  have fwd : MapsTo φ S T := fun _ hy => (s hy).2
  let K (A : ℕ → ℝ) := 1 + ∑ i ∈ Finset.range (n+1), |A i|
  have major (A : ℕ → ℝ) {i : ℕ} (hi : i ≤ n) : A i ≤ K A :=
    (le_abs_self _).trans ((Finset.single_le_sum (f:=fun j => |A j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans (le_add_of_nonneg_left zero_le_one))
  have outer (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i g T (φ u)‖ ≤ K B * w := by
    rw [iteratedFDerivWithin_of_isOpen i opT hT]
    exact (bg i).trans (mul_le_mul_of_nonneg_right (major B hi) hw)
  have inner (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i φ S u‖ ≤ (K M)^i := by
    rw [iteratedFDerivWithin_of_isOpen i opS hS]
    have one : 1 ≤ K M := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    exact ((h.bounds u hu i).trans (major M hi)).trans (le_self_pow₀ one (Nat.ne_of_gt lo))
  rw [← iteratedFDerivWithin_of_isOpen n opS hS]
  apply (norm_iteratedFDerivWithin_comp_le sg sf le_rfl opT.uniqueDiffOn
    opS.uniqueDiffOn fwd hS outer inner).trans_eq
  change n.factorial * (K B*w) * K M^n = (n.factorial:ℝ)*K B*K M^n*w
  ring

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : Labels → C2 → G} {k : ℕ}

theorem Substitution.holder [FlatShape] (h : Substitution φ U V M) (hu : u ∈ U)
    (reg : ∀ x ∈ ball (0:C2) (1/4), ContDiffAt ℝ ∞ (uncurry F) (φ u,x))
    (hw : 0 ≤ w) (bd : ∀ n, HolderJet n k F (φ u) (B n * w)) (n : ℕ) :
    HolderJet n k (F ∘ φ) u (frechetCompCost M B n * w) := by
  intro j hj x hx
  let f (z : C2) (v : Labels) := iteratedFDeriv ℝ j (F v) z
  have sm (z) (hz : z ∈ ball (0:C2) (1/4)) : ContDiffAt ℝ ∞ (f z) (φ u) :=
    (spatial_partial_smooth (reg z hz) j).comp
      (f:=fun v : Labels => (v,z)) _ (contDiffAt_id.prodMk contDiffAt_const)
  refine ⟨h.weighted hu (sm x hx) hw (fun m => (bd m j hj x hx).1) n,?_⟩
  intro y hy α hα
  have est (m : ℕ) : ‖iteratedFDeriv ℝ m (f x - f y) (φ u)‖ ≤ B m * (w * dist x y ^ α) := by
    rw [iteratedFDeriv_sub_apply ((sm x hx).of_le (by simp)) ((sm y hy).of_le (by simp)),←mul_assoc]
    exact (bd m j hj x hx).2 y hy α hα
  have t := h.weighted (g:=f x - f y) hu ((sm x hx).sub (sm y hy)) (by positivity) est n
  rw [show (f x - f y) ∘ φ = f x ∘ φ - f y ∘ φ from rfl,iteratedFDeriv_sub_apply
    (((sm x hx).comp u (h.smooth u hu)).of_le (by simp))
    (((sm y hy).comp u (h.smooth u hu)).of_le (by simp)),←mul_assoc] at t
  exact t

end Length
end Ricci5.Kummer.Forms.IndependentMarking
