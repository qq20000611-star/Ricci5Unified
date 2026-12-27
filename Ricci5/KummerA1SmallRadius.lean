import Ricci5.KummerA1NearIdentity

/-! # A single spatial radius for a finite family of estimates -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {S T R L r U a : ℝ} {G H : MF Ix} {A P M Q : MF N} {F Z : Scalar}
  {i j l : N} {z y : Y} {k : ℕ} {D D' : Set Y} {φ ψ : Position} {d : Dir}


theorem Reg.spatial_bound (h : Reg (cyl S T R) a (k+1) F) :
    ∃ C, 0 < C ∧ ∀ z ∈ cyl S T R, ∀ y ∈ cyl S T R, y.1=z.1 →
      |F y-F z| ≤ C*‖y.2-z.2‖ := by
  obtain ⟨C,c,b⟩ := bdd_family fun i => (h.dx i).b
  exact ⟨5*C,by positivity,fun _ u _ v e => h.smooth.space (cyl_convex _ _ _) u v e
    (fun _ w i => b i _ (path_in (cyl_convex _ _ _) u v w))⟩

theorem Reg.at_center (h : Reg (cyl S T R) a (k+1) F) :
    Major (cyl S T R) (fun z => ‖z.2‖) (F-F ∘ center) := by
  obtain ⟨C,c,b⟩ := h.spatial_bound
  refine ⟨C,c,fun z e => ?_⟩
  simpa [center,pin] using b _ (center_in e) _ e rfl

theorem small_radius {ι : Type} [Finite ι] {g : ι → Scalar} {b : ℝ}
    (v : 0 < R) (m : 0 < b) (f : ∀ i, Reg (cyl S T R) a (k+1) (g i)) :
    ∃ r, 0 < r ∧ r ≤ R ∧ ∀ i z, z ∈ cyl S T r → |g i z - g i (center z)| ≤ b := by
  obtain ⟨C,c,h⟩ := Major.family (fun _ _ => norm_nonneg _) (fun i => (f i).at_center)
  let r := min R (b/C)
  have t : r ≤ R := min_le_left _ _
  refine ⟨r,by unfold r; positivity,t,fun i z e => ?_⟩
  exact (h i z (smaller le_rfl t e)).trans
    (by rw [mul_comm]; exact (le_div_iff₀ c).mp ((cyl_norm e).le.trans (min_le_right _ _)))

theorem Chart.elliptic (h : Chart S T R L a G Z A φ) (p : Fraction a) (w : 0 < L) :
    ∃ r, 0 < r ∧ r ≤ L ∧ Invariant (cyl S T r) a 2 (pulled G φ) := by
  obtain ⟨r,d,g,v⟩ := small_radius (g:=fun i : Ix × Ix => pulled G φ i.1 i.2)
    w (by norm_num : (0:ℝ) < 1/10) (fun _ => h.metric_reg p _ _)
  have u := h.restrict g
  refine ⟨r,d,g,⟨u.metric_reg p,u.metric_sym,1/2,by norm_num,fun z e => ?_⟩,u.iso⟩
  apply elliptic_near_identity
  intro i j
  rw [←u.toSeed.center_metric e]
  exact v (i,j) z e

end Ricci5.Kummer.AxisChart
