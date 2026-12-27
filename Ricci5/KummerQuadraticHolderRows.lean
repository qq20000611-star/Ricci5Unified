import Ricci5.KummerFirstQuadraticRate

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The quadratic determinant error is Hölder on each physical Kummer
cube, with the same normalization used for the linear Schauder data. -/
noncomputable section
open Set Metric Filter Topology
open scoped Manifold
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric Schauder Concentration RealGeometry FibreWeight Forms

private theorem norm_entries {A : FormEntries} {B : ℝ} (hp : 0≤B) (bd : ∀ i j, |A i j|≤B) : ‖A‖≤B := by
  exact (pi_norm_le_iff_of_nonneg hp).mpr (fun i => (pi_norm_le_iff_of_nonneg hp).mpr (bd i))

private theorem jet_sub (A B : FormEntries) : kahlerJet A-kahlerJet B=kahlerJet (A-B) := by
  funext i j; simp only [Pi.sub_apply,kahlerJet]; ring

theorem marked_weighted_quadratic_holder {P : BackgroundScale} {δ α h A : ℝ} {c : LocalPatch}
    (ok : Admissible P h c) (hh : 0≤h) {x x' : E}
    (hx : x∈closedBall (0:E) (h/2)) (hx' : x'∈closedBall (0:E) (h/2))
    {y y' : Resolved} (atc : AtCoordinate P y x c) (atc' : AtCoordinate P y' x' c)
    {f : Resolved → ℝ} (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) f) (hA : 0≤A)
    (bd : GradientBound P δ α (scalarGradient P (fun z => (f z:ℂ))) c h A) :
    (scalarRowFactor P δ c)^2*|P.relativeDensity y*mongeDensity P f 0 y-
      P.relativeDensity y'*mongeDensity P f 0 y'|≤6*A^2*‖x-x'‖^α := by
  let u := c.values P δ (scalarGradient P (fun z => (f z:ℂ)))
  let J (v : E) : FormEntries := fun k l => chartGrad u k l v
  let F := scalarRowFactor P δ c
  let d := ‖x-x'‖^α
  have dn : 0≤d := Real.rpow_nonneg (norm_nonneg _) _
  have both {v : E} (hv : v∈closedBall (0:E) (h/2)) : ‖kahlerJet (J v)‖≤A :=
    norm_entries hA (kahlerJet_abs (fun k l => (bd k l).1 v hv))
  have diff : ‖kahlerJet (J x)-kahlerJet (J x')‖≤A*d := by
    rw [jet_sub]
    exact norm_entries (mul_nonneg hA dn) (kahlerJet_abs (fun k l => (bd k l).2 x hx x' hx'))
  have sub := closedBall_subset_closedBall (x:=(0:E)) (by linarith : h/2≤h)
  have id {v : E} (hv : v∈closedBall (0:E) (h/2)) {z : Resolved} (hit : AtCoordinate P z v c) :
      entryPf (kahlerJet (J v))=F^2*(P.relativeDensity z*mongeDensity P f 0 z) := by
    simpa only [F,J,u,mul_assoc] using quadratic_row_sample (δ:=δ) ok (sub hv) hit hf
  have e := entryPf_difference (kahlerJet (J x)) (kahlerJet (J x'))
  rw [id hx atc,id hx' atc',←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg F)] at e
  refine e.trans ?_
  calc
    _ ≤ 3*(A+A)*(A*d) := mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add (both hx) (both hx')) (by norm_num))
      diff (norm_nonneg _) (by positivity)
    _ = _ := by dsimp [d]; ring

theorem marked_quadratic_holder {α : ℝ} (hα : α≤1) :
    ∃ K : ℝ, 0≤K ∧ ∀ (P : BackgroundScale) (δ h A : ℝ) (c : LocalPatch),
      0≤h → h≤1 → Admissible P h c → seedError P≤1/2 → ∀ x∈closedBall (0:E) (h/2),
      ∀ x'∈closedBall (0:E) (h/2), ∀ y y' : Resolved, AtCoordinate P y x c → AtCoordinate P y' x' c →
      ∀ {f : Resolved → ℝ}, ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) f → 0≤A →
      GradientBound P δ α (scalarGradient P (fun z => (f z:ℂ))) c h A →
      (scalarRowFactor P δ c)^2*|mongeDensity P f 0 y-mongeDensity P f 0 y'|≤
        (12+K*(P.a^4/P.S^3))*A^2*‖x-x'‖^α := by
  obtain ⟨K,hK,density⟩ := patch_density_holder hα
  refine ⟨12*K,by positivity,?_⟩
  intro P δ h A c hh hu ok hs x hx x' hx' y y' atc atc' f hf hA bd
  let F := scalarRowFactor P δ c
  let D := P.relativeDensity
  let Q := mongeDensity P f 0
  let d := ‖x-x'‖^α
  let B := K*(P.a^4/P.S^3)
  have hS := P.hS
  have bp : 0≤B := by dsimp only [B]; positivity
  have dn : 0≤d := Real.rpow_nonneg (norm_nonneg _) _
  have half (z : Resolved) : 1/2≤D z := by
    change 1/2≤P.relativeDensity z
    linarith only [(abs_le.mp (background_density_error P z)).1,hs]
  have sub := closedBall_subset_closedBall (x:=(0:E)) (by linarith : h/2≤h)
  have osc : |D y-D y'|≤B*d := density P c h hu ok x (sub hx) x' (sub hx') y y' atc atc'
  have val := marked_quadratic_bound ok hh hx' atc' hf hA bd
  change F^2*D y'*|Q y'|≤3*A^2 at val
  have amplitude : F^2*|Q y'|≤6*A^2 := by
    have scale := mul_le_mul_of_nonneg_right (half y') (mul_nonneg (sq_nonneg F) (abs_nonneg (Q y')))
    linarith only [val,scale]
  have oscw := marked_weighted_quadratic_holder ok hh hx hx' atc atc' hf hA bd
  change F^2*|D y*Q y-D y'*Q y'|≤6*A^2*d at oscw
  have dec : D y*(Q y-Q y')=(D y*Q y-D y'*Q y')-(D y-D y')*Q y' := by ring
  have lhs : D y*(F^2*|Q y-Q y'|)≤6*A^2*d+(B*d)*(6*A^2) := by
    calc
      _ = F^2*|D y*(Q y-Q y')| := by rw [abs_mul,abs_of_pos (P.relativeDensity_positive y)]; ring
      _ ≤ F^2*(|D y*Q y-D y'*Q y'|+|(D y-D y')*Q y'|) := by rw [dec]; exact mul_le_mul_of_nonneg_left (abs_sub _ _) (sq_nonneg F)
      _ = F^2*|D y*Q y-D y'*Q y'|+|D y-D y'| *(F^2*|Q y'|) := by rw [abs_mul]; ring
      _ ≤ _ := add_le_add oscw (mul_le_mul osc amplitude (mul_nonneg (sq_nonneg F) (abs_nonneg _)) (mul_nonneg bp dn))
  have lower := mul_le_mul_of_nonneg_right (half y) (mul_nonneg (sq_nonneg F) (abs_nonneg (Q y-Q y')))
  have res := lower.trans lhs
  change F^2*|Q y-Q y'|≤(12+12*K*(P.a^4/P.S^3))*A^2*d
  dsimp only [B] at res
  linarith only [res]

end Ricci5.Kummer.Variational
