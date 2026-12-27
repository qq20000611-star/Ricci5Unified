import Ricci5.KummerSpatialRows
import Ricci5.KummerRoughRowControl

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The full metric range is compact in the positive cone and all
connection coefficients have uniform spatial bounds on the box. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open Schauder Schauder.SecondOrder LocalMetric
open private param_inv param_partial from Ricci5.KummerParametricRough
local notation "D" => partialDeriv
local notation "Γ" => christoffel
local notation "∞" => (⊤ : ℕ∞)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {S : Set X} {o : X → E} {t ρ δ α : ℝ} {g : (ℝ × X) → SecondOrder.MetricField}

theorem SmoothMetricBox.compact_matrices (h : SmoothMetricBox S o t ρ δ g) :
    ∃ K : Set (CoordinateMatrix 4), IsCompact K ∧ (∀ A ∈ K, A.PosDef) ∧
      ∀ q ∈ S, ∀ b ∈ closedBall t ρ, ∀ x ∈ closedBall (o q) δ, g (b,q) x ∈ K := by
  let F := fun w : (ℝ × X) × E => g w.1 w.2
  have co : ContinuousOn F (chartCylinder S o t ρ δ) := by
    intro z hz
    have cg : Tendsto F (𝓝 z) (𝓝 (F z)) :=
      tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
        (h.smooth z hz i j).continuousAt
    exact cg.mono_left nhdsWithin_le_nhds
  refine ⟨_,(isCompact_chartCylinder h.compact h.centers t ρ δ).image_of_continuousOn co,
    ?_,fun q hq b hb x hx => ⟨((b,q),x),⟨hb,hq,hx⟩,rfl⟩⟩
  rintro _ ⟨z,hz,rfl⟩
  exact h.pos z hz

private theorem family_boxes {ι : Type} [Finite ι] (F : ι → (ℝ × X) × E → ℝ)
    (cs : IsCompact S) (co : Continuous o)
    (sm : ∀ i, ∀ z ∈ chartCylinder S o t ρ δ, ContDiffAt ℝ ∞ (F i) z)
    (hd : 0 < δ) (le : δ ≤ 1/2) (ha : 0 < α) (hb : α < 1) :
    ∃ M : ℝ, ∀ q ∈ S, ∀ b ∈ closedBall t ρ, ∀ i,
      Box (closedBall (o q) δ) δ α (fun x => F i ((b,q),x)) M := by
  choose A pos val _ osc using fun i : ι => cylinder_bound (F:=F i) cs co
    (fun z hz => (sm i z hz).of_le (by simp))
  obtain ⟨M,upper⟩ := (finite_range A).bddAbove
  refine ⟨M,?_⟩
  intro q hq b hit i
  apply Box.mono _ (show A i ≤ M from upper (mem_range_self i))
  refine ⟨(pos i).le,fun x hx => ?_,?_⟩
  · exact val i ((b,q),x) ⟨hit,hq,hx⟩
  intro x hx y hy
  have size : dist x y ≤ 1 := by
    linarith [dist_triangle_right x y (o q),mem_closedBall.mp hx,mem_closedBall.mp hy]
  have pw : dist x y ≤ dist x y ^ α := by
    simpa using Real.rpow_le_rpow_of_exponent_ge' dist_nonneg size ha.le hb.le
  rw [← dist_eq_norm]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.rpow_le_one hd.le (by linarith) ha.le)).trans
    ((osc i q hq b hit x hx y hy).trans (mul_le_mul_of_nonneg_left pw (pos i).le))

set_option maxHeartbeats 1800000 in
theorem SmoothMetricBox.connection_bounds (h : SmoothMetricBox S o t ρ δ g)
    (hd : 0 < δ) (le : δ ≤ 1/2) (ha : 0 < α) (hb : α < 1) :
    ∃ L : ℝ, ∀ q ∈ S, ∀ b ∈ closedBall t ρ,
      ConnectionBounds (g (b,q)) 1 (closedBall (o q) δ) δ α L := by
  have inv (p) (hp : p ∈ chartCylinder S o t ρ δ) :=
    param_inv (A:=fun z : (ℝ × X) × E => g z.1 z.2) (h.smooth p hp) (h.nonsingular p hp)
  have gam (p) (hp : p ∈ chartCylinder S o t ρ δ) (l i k : I) :
      ContDiffAt ℝ ∞ (fun z : (ℝ × X) × E => Γ (g z.1) z.2 l i k) p := by
    have part (a b c : I) := param_partial (f:=fun t y => g t y b c) (h.smooth p hp b c) a
    exact contDiffAt_const.mul (ContDiffAt.sum (s:=Finset.univ) fun a _ =>
      (inv p hp l a).mul (((part i k a).add (part k i a)).sub (part a i k)))
  obtain ⟨A,ai⟩ := family_boxes (fun (i : I × I) (z : (ℝ × X) × E) =>
    1 * (g z.1 z.2)⁻¹ i.1 i.2) h.compact h.centers
    (fun i z hz => contDiffAt_const.mul (inv z hz i.1 i.2)) hd le ha hb
  obtain ⟨B,bg⟩ := family_boxes (fun (i : I × I × I) (z : (ℝ × X) × E) =>
    Γ (g z.1) z.2 i.1 i.2.1 i.2.2) h.compact h.centers
    (fun i z hz => gam z hz i.1 i.2.1 i.2.2) hd le ha hb
  obtain ⟨C,cg⟩ := family_boxes (fun (i : I × I × I × I) (z : (ℝ × X) × E) =>
    D (fun y => Γ (g z.1) y i.1 i.2.1 i.2.2.1) i.2.2.2 z.2) h.compact h.centers
    (fun i z hz => param_partial (f:=fun t y => Γ (g t) y i.1 i.2.1 i.2.2.1)
      (gam z hz i.1 i.2.1 i.2.2.1) i.2.2.2) hd le ha hb
  refine ⟨max A (max B C),fun q hq b hit => ⟨?_,?_,?_⟩⟩
  · exact fun i k => (ai q hq b hit (i,k)).mono (le_max_left _ _)
  · exact fun l i k => (bg q hq b hit (l,i,k)).mono ((le_max_left _ _).trans (le_max_right _ _))
  · exact fun l i k j => (cg q hq b hit (l,i,k,j)).mono ((le_max_right _ _).trans (le_max_right _ _))

end Ricci5.Kummer.RealGeometry
