import Ricci5.KummerOrbitStepDensity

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

def RowEstimate (L : Set RowJetData) (K : Set C2) (χ : C2 → ℝ) (H : ℝ) : Prop :=
  ∀ (P : C2 → WedgeRows), MapsTo (rowJet P) K L → (∀ x ∈ K, ContDiffAt ℝ ∞ P x) →
  ∀ (B : C2 → Two), (∀ x ∈ K, ContDiffAt ℝ ∞ B x) → (∀ x ∈ K, extDeriv B x = 0) →
    ∀ v : C2, ‖v‖ ≤ 1 → (∫ x in K, dCost χ v B x ∂windowHaar) ≤
      H * ∫ x in K, pairedCost P χ v B x ∂windowHaar

theorem SolvesBalanceStep.integrated_local {M : IndependentMarking} {g : GaugeMetric} {A : Mat}
    {a b : SmoothPotentialTriple} (eq : M.SolvesBalanceStep g A a b)
    {p : Labels} (hn : A * intersection p * Aᵀ = 1)
    {L : Set RowJetData} {K : Set C2} (hk : IsCompact K) {χ : C2 → ℝ}
    (hc : ContDiff ℝ ∞ χ) {H : ℝ} (hp : 0 < H) (est : RowEstimate L K χ H)
    (i : ChartIndex) [Nonempty i.domain] (o : C2) {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (sub : K ⊆ M.zoomDomain i o r t) (rows : MapsTo (rowJet (M.scaledRows i o r t)) K L)
    {v : C2} (hv : ‖v‖ ≤ 1)
    {W : ℝ} (hw : ∀ x ∈ K, ‖chartTriple i o r t a x‖^2 ≤ W) :
    (∫ x in K, derivMass i o r t χ v b x ∂windowHaar) ≤
      H * (∫ x in K, M.dataMass i o r t χ v A b x ∂windowHaar) +
      H * (6*crossBound^2*W) * (∫ x in K, derivMass i o r t χ v a x ∂windowHaar) := by
  let P := M.scaledRows i o r t
  let Z := fun j => scaledExact i o r t (b.val j)
  have dx (x) (hx : x ∈ K) : zoom o r t x ∈ i.domain := i.chart_target ▸ (sub hx).1
  have hz (j) (x) (hx : x ∈ K) := scaledExact_regular (b.property j) (dx x hx)
  have ps (x) : ContDiffAt ℝ ∞ P x := M.scaledRows_smooth i o r t x
  have li (j) (_ : j ∈ Finset.univ) : IntegrableOn (dCost χ v (Z j)) K windowHaar := by
    apply ContinuousOn.integrableOn_compact hk
    exact fun x hx => (dCost_cont hc v (hz j x hx).1).continuousWithinAt
  have ri (j) (_ : j ∈ Finset.univ) : IntegrableOn (pairedCost P χ v (Z j)) K windowHaar := by
    apply ContinuousOn.integrableOn_compact hk
    intro x hx
    exact ((dCost_cont hc v ((ps x).clm_apply (hz j x hx).1)).add
      ((hz j x hx).1.continuousAt.norm.pow 2)).continuousWithinAt
  have di : IntegrableOn (M.dataMass i o r t χ v A b) K windowHaar := by
    apply ContinuousOn.integrableOn_compact hk
    apply continuousOn_finsetSum
    intro j _ x hx
    exact ((continuousAt_const.mul (dCost_cont hc v (eq.seed_smooth i o hr ht j (sub hx)))).add
      ((hz j x hx).1.continuousAt.norm.pow 2)).continuousWithinAt
  have ai : IntegrableOn (derivMass i o r t χ v a) K windowHaar := by
    apply ContinuousOn.integrableOn_compact hk
    apply continuousOn_finsetSum
    intro j _ x hx
    exact (dCost_cont hc v (scaledExact_regular (a.property j) (dx x hx)).1).continuousWithinAt
  let c := 6*crossBound^2*W
  have le := setIntegral_mono_on (integrable_finsetSum _ ri)
    (di.add (ai.const_mul c)) hk.measurableSet
    (fun x hx => eq.cost_sum hn i o hr ht (sub hx) χ v (hw x hx))
  simp only [Pi.add_apply] at le
  rw [integral_finsetSum _ ri,integral_add di (ai.const_mul c),integral_const_mul] at le
  change (∫ x in K, ∑ j, dCost χ v (Z j) x ∂windowHaar) ≤ _
  rw [integral_finsetSum _ li,mul_assoc H (6*crossBound^2*W),←mul_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left le hp.le)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => est P rows (fun x _ => ps x) (Z j)
    (fun x hx => (hz j x hx).1) (fun x hx => (hz j x hx).2) v hv

def localMass (i : ChartIndex) (o : C2) (r t : ℝ) (K : Set C2) (χ : C2 → ℝ)
    (v : C2) (a : SmoothPotentialTriple) :=
  ∫ x in K, derivMass i o r t χ v a x ∂windowHaar

theorem localMass_nonneg (i : ChartIndex) (o : C2) (r t : ℝ) (K : Set C2) (χ : C2 → ℝ)
    (v : C2) (a : SmoothPotentialTriple) : 0 ≤ localMass i o r t K χ v a :=
  integral_nonneg (derivMass_nonneg i o r t χ v a)

theorem localMass_zero (i : ChartIndex) (o : C2) (r t : ℝ) (K : Set C2) (χ : C2 → ℝ)
    (v : C2) : localMass i o r t K χ v originTriple = 0 := by
  have c : covChart 0 i = 0 := by simpa using covChart_sub 0 0 i
  have e (j) : scaledExact i o r t (originTriple.val j) = 0 := by
    funext x
    change liftTwo r t (dOne (covChart 0 i) (zoom o r t x)) = 0
    rw [c]
    convert map_zero (liftTwo r t) using 2
    ext z
    have hz : z = ![z 0,z 1] := by funext k;fin_cases k <;> rfl
    change dOne (fun _ : C2 => (0:Cot)) _ z = _
    rw [hz,dOne_apply (differentiableAt_const _)]
    simp
  simp [localMass,derivMass,dCost,e]

end Ricci5.Kummer.Forms.IndependentMarking
