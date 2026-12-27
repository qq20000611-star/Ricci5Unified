import Ricci5.KummerOrbitLeibniz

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

local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

theorem mass_compare {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set C2} (hk : IsCompact K)
    {χ : C2 → ℝ} (hc : Continuous χ) {B : C2 → E} {Z : C2 → F}
    (hb : ∀ x ∈ K, ContDiffAt ℝ ∞ B x) (hz : ∀ x ∈ K, ContDiffAt ℝ ∞ Z x)
    {D : ℝ} (h : ∀ x ∈ K, ‖B x‖^2 ≤ D * ‖Z x‖^2) :
    massOf K χ B ≤ D * massOf K χ Z := by
  unfold massOf
  rw [←integral_const_mul]
  apply setIntegral_mono_on (mass_integrable hk hc hb) ((mass_integrable hk hc hz).const_mul D)
    hk.measurableSet
  intro x hx
  exact (mul_le_mul_of_nonneg_left (h x hx) (sq_nonneg (χ x))).trans_eq (mul_left_comm _ _ _)

def rowField (B : C2 → ChartTriple) (j : Fin 3) := fun x => B x j

theorem row_jet (l : List C2) {B : C2 → ChartTriple} {x : C2} (h : ContDiffAt ℝ ∞ B x)
    (j : Fin 3) : jetList l (rowField B j) x = jetList l B x j :=
  jet_linear l (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3 => Two) j) h

theorem mass_rows {K : Set C2} (hk : IsCompact K) {χ : C2 → ℝ} (hc : Continuous χ)
    {B : C2 → ChartTriple} (hb : ∀ x ∈ K, ContDiffAt ℝ ∞ B x) (l : List C2)
    {D : ℝ} (bd : ∀ j, massOf K χ (jetList l (rowField B j)) ≤ D) :
    massOf K χ (jetList l B) ≤ 3*D := by
  let f (j : Fin 3) (x : C2) := (χ x)^2 * ‖jetList l (rowField B j) x‖^2
  have fi (j) (_ : j ∈ Finset.univ) : IntegrableOn (f j) K windowHaar :=
    mass_integrable hk hc fun x hx => jet_smooth l (contDiffAt_pi.mp (hb x hx) j)
  have cmp : massOf K χ (jetList l B) ≤ ∫ x in K, ∑ j, f j x ∂windowHaar := by
    apply setIntegral_mono_on (mass_integrable hk hc (fun x hx => jet_smooth l (hb x hx)))
      (integrable_finsetSum _ fi) hk.measurableSet
    intro x hx
    change _ ≤ ∑ j, f j x
    unfold f
    rw [←Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply pi_sq_le
    intro j
    rw [←row_jet l (hb x hx) j]
    exact Finset.single_le_sum (f:=fun k => ‖jetList l (rowField B k) x‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  rw [integral_finsetSum _ fi] at cmp
  refine cmp.trans ((Finset.sum_le_sum (g:=fun _ => D) fun j _ => bd j).trans ?_)
  simp

def JetSmall (K : Set C2) (B : C2 → ChartTriple) (S : ℝ) :=
  ∀ l : List C2, Short l → l.length ≤ 4 → ∀ x ∈ K, ‖jetList l B x‖^2 ≤ S

def JetMassBound (K : Set C2) (χ : C2 → ℝ) (B : C2 → ChartTriple) (n : ℕ) (D : ℝ) :=
  ∀ l : List C2, Short l → l.length ≤ n → ∀ j, massOf K χ (jetList l (rowField B j)) ≤ D

theorem cross_jet_bound {K : Set C2} (hk : IsCompact K) {χ : C2 → ℝ} (hc : Continuous χ)
    {B : C2 → ChartTriple} (hb : ∀ x ∈ K, ContDiffAt ℝ ∞ B x)
    {l : List C2} (hs : Short l) (len : l.length ≤ 8)
    {S D : ℝ} (sp : 0 ≤ S) (low : JetSmall K B S)
    (high : JetMassBound K χ B l.length D) (j : Fin 3) :
    massOf K χ (jetList l (bilField (crossRow j) B B)) ≤
      4^l.length * (bilinearSize (crossRow j)^2 * S * (3*D)) := by
  apply bil_mass _ hk hc hb hb hs
  intro a b ha hb' ab
  let W := crossRow j
  let X := jetList a B
  let Y := jetList b B
  have dx (x) (hx : x ∈ K) : ContDiffAt ℝ ∞ X x := jet_smooth a (hb x hx)
  have dy (x) (hx : x ∈ K) : ContDiffAt ℝ ∞ Y x := jet_smooth b (hb x hx)
  have reg := fun x hx => bil_reg W (dx x hx) (dy x hx)
  have mul (x) : ‖bilField W X Y x‖^2 ≤ bilinearSize W ^ 2 * ‖X x‖^2 * ‖Y x‖^2 := by
    simpa only [bilField,mul_pow,bilinearSize] using
      pow_le_pow_left₀ (norm_nonneg _) (W.le_opNorm₂ (X x) (Y x)) 2
  rcases (show a.length ≤ 4 ∨ b.length ≤ 4 by omega) with h|h
  · refine (mass_compare hk hc reg dy (D:=bilinearSize W^2*S) ?_).trans
      (mul_le_mul_of_nonneg_left (mass_rows hk hc hb b (high b hb' (by omega))) (by positivity))
    intro x hx
    exact (mul x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (low a ha h x hx) (sq_nonneg _)) (sq_nonneg _))
  · refine (mass_compare hk hc reg dx (D:=bilinearSize W^2*S) ?_).trans
      (mul_le_mul_of_nonneg_left (mass_rows hk hc hb a (high a ha (by omega))) (by positivity))
    intro x hx
    refine (mul x).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (low b hb' h x hx) (sq_nonneg _)) (sq_nonneg _)

end Ricci5.Kummer.Forms.IndependentMarking
