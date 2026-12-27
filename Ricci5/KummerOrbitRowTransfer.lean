import Ricci5.KummerOrbitScaleSelection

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
local instance instRowTransferTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {M : Labels → IndependentMarking} {A : Labels → Mat} {P : BackgroundScale}
  {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple} {S : Set Labels}
  {u : Labels}

theorem mass_slack (G J L N B : ℝ) {E : ℝ} (ep : 0 < E) :
    ∃ η : ℝ, 0 < η ∧
      2 * (G * (J * (2*B + 2*(L*η)^2*N))) + 2*η^2*N ≤ 4*G*J*B + E := by
  let f := fun η : ℝ => 2 * (G * (J * (2*B + 2*(L*η)^2*N))) + 2*η^2*N
  have t : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    (show Continuous f by unfold f;fun_prop).continuousWithinAt
  have h : f 0 < 4*G*J*B + E := by simpa [f] using
    (show 2*(G*(J*(2*B))) < 4*G*J*B+E by linarith)
  obtain ⟨η,a,b⟩ := ((show ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η from self_mem_nhdsWithin).and
    (t.eventually (gt_mem_nhds h))).exists
  exact ⟨η,a,le_of_lt b⟩

theorem VariationData.row_transfer (a : VariationData M A T P S) (c : InnerCover M S)
    (hu : u ∈ S) {Y : ChartField} (hy : FieldApprox M S Y)
    {p : Labels} {s : Tip → Bool} {R k D K₀ q E H : ℝ}
    (sol : (M u).PointwiseSolution (A u) (R^8) K₀ q E H (correctionOrbit T u))
    (real : (M u).Realizes p s) (det : (M u).densityClose) (hn : A u * intersection p * (A u)ᵀ = 1)
    (rp : 0 < R) (kp : 0 < k) (hd : 1 ≤ D) (reg : (M u).ShiftRegion k (D*R^8) R)
    (sm : |K₀*gain (R^8)| ≤ 1/8) (tiny : criticalRate D * (K₀*gain (R^8))^2 ≤ 1/4)
    {G B : ℝ} (gp : 0 ≤ G)
    (ctrl : ∀ v, RowBounded (M u) v → ∀ y, ‖c.readField (fun b => b.correction v) y‖^2 ≤
      G*(M u).variationDensity v y)
    (src : RowMass (rowWeight D k R) (c.readSource A T u Y) (B*errorSize (R^8)^2)) :
    RowMass (rowWeight D k R) (c.readField Y)
      ((4*G*rowTransfer D*B+1)*errorSize (R^8)^2) := by
  obtain ⟨L,lp,hL⟩ := a.symbol_bound c
  obtain ⟨g,src,gi,gm⟩ := src
  have ep : 0 < errorSize (R^8)^2 := by unfold errorSize;positivity
  obtain ⟨η,pos,slack⟩ := mass_slack G (rowTransfer D) L
    (∫ y, rowWeight D k R y ∂flatMeasure) (B*errorSize (R^8)^2) ep
  obtain ⟨v,hv,approx⟩ := hy u hu c.sites c.active c.radius c.valid η pos
  have bd (y : Resolved) (j : Fin 3) :
      ‖(c.site y).linearRow (M u) (A u) (correctionOrbit T u) v ((c.site y).coord y) j‖^2 ≤
      2*g y + 2*(L*η)^2 := by
    let t := c.site y
    let x := t.coord y
    have ht := c.used y
    have hx := c.inside y
    have small := (approx t ht).2 x
      hx
    let Q := siteSymbol M A T u t x
    have e : Q (t.correction v x) = Q (t.correction v x - Y t x) + Q (Y t x) := by
      rw [map_sub,sub_add_cancel]
    have m : ‖Q (t.correction v x)‖ ≤ L*η + ‖Q (Y t x)‖ := by
      rw [e]
      exact (norm_add_le _ _).trans (add_le_add ((Q.le_opNorm _).trans
        (mul_le_mul (hL u hu t ht x hx) small (norm_nonneg _) lp)) le_rfl)
    have z := pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ j).trans m) 2
    have w : ‖Q (Y t x)‖^2 ≤ g y := src y
    have l : ‖Q (t.correction v x) j‖^2 ≤ 2*g y + 2*(L*η)^2 := by
      nlinarith only [z,w,sq_nonneg (L*η-‖Q (Y t x)‖)]
    unfold Q siteSymbol at l
    rw [coupledSymbol_apply] at l
    exact l
  have le := sol.row_chart_energy real det hn rp kp hd reg sm tiny hv (b:=c.site)
    (fun y => ⟨c.reg y,c.active _ (c.used y) u hu⟩)
    ((gi.const_mul 2).add (integrable_const (2*(L*η)^2))) bd
  simp only [Pi.add_apply] at le
  rw [weighted_source_error (rowWeight_cont D k rp) gi] at le
  have vi := (hv.integral real det).2.1
  refine ⟨fun y => 2*(G*(M u).variationDensity v y) + 2*η^2,?_,
    ((vi.const_mul G).const_mul 2).add (integrable_const _),?_⟩
  · intro y
    let X := c.readField (fun b => b.correction v) y
    have h : ‖X - c.readField Y y‖ ≤ η :=
      (approx _ (c.used y)).2 _ (c.inside y)
    have z := norm_le_norm_sub_add (c.readField Y y) X
    rw [norm_sub_rev] at z
    have t := pow_le_pow_left₀ (norm_nonneg _) (z.trans (add_le_add_left h _)) 2
    have q : ‖X‖^2 ≤ G*(M u).variationDensity v y := ctrl v hv y
    nlinarith only [t,q,sq_nonneg (η-‖X‖)]
  rw [weighted_source_error (rowWeight_cont D k rp) (vi.const_mul G)]
  simp only [mul_left_comm (rowWeight D k R _) G,integral_const_mul]
  have z := le.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left gm (by norm_num : (0:ℝ) ≤ 2)) le_rfl) (rowTransfer_pos hd).le)
  linarith only [slack,mul_le_mul_of_nonneg_left z gp]

end Ricci5.Kummer.Forms.IndependentMarking
