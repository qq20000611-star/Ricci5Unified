import Ricci5.KummerOrbitRowTransfer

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
local instance instPairMassTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup


abbrev PairAction := Fin 3 → ChartTriple →L[ℝ] ChartTriple →L[ℝ] Period

def pairSize (B : PairAction) := ∑ j, bilinearSize (B j)

theorem pairSize_nonneg (B : PairAction) : 0 ≤ pairSize B := Finset.sum_nonneg (fun _ _ => bilinearSize_nonneg _)

def pairAction (B : PairAction) (X Y : ChartTriple) := fun j => B j X Y

theorem pairAction_bound (B : PairAction) (X Y : ChartTriple) :
    ‖pairAction B X Y‖ ≤ (pairSize B) * ‖X‖ * ‖Y‖ := by
  have bp := pairSize_nonneg B
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (pairSize B) * ‖X‖ * ‖Y‖)).mpr
  intro j
  have le : bilinearSize (B j) ≤ pairSize B := Finset.single_le_sum (f:=fun i => bilinearSize (B i))
    (fun _ _ => bilinearSize_nonneg _) (Finset.mem_univ j)
  exact (bilinearSize_bound _ _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right le (norm_nonneg _)) (norm_nonneg _))

theorem ShortLabels.sub {l t : List Labels} (h : ShortLabels l) (ht : t.Sublist l) :
    ShortLabels t := fun a ha => h a (ht.subset ha)

theorem derivePairs_length (p : Labels) (t : LabelPairs) :
    (derivePairs p t).length = 2*t.length := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    rcases a with ⟨l,r⟩
    simp only [derivePairs,List.length_cons,ih]
    omega

theorem lowerPairs_length (base : Bool) (l : List Labels) :
    (lowerPairs base l).length < 2^l.length := by
  induction l with
  | nil => simp [lowerPairs]
  | cons p l ih =>
    cases l with
    | nil => cases base <;> simp [lowerPairs]
    | cons q l =>
      rw [lowerPairs,List.length_cons,derivePairs_length,List.length_cons,pow_succ]
      omega

def pairFieldSum (B : PairAction) (X W : Resolved → TripleInput) (z : Resolved → Labels × C2)
    (t : LabelPairs) (y : Resolved) := fun j => pairSum (B j) (X y) (W y) t (z y)

theorem pairFieldSum_mass {ω : Resolved → ℝ} (wc : Continuous ω) (B : PairAction)
    (X W : Resolved → TripleInput) (z : Resolved → Labels × C2)
    {H K : ℝ} (hp : 0 ≤ H) (_kp : 0 ≤ K) (t : LabelPairs)
    (a : ∀ i ∈ t, RowMass ω (fun y => relativeJet i.1 (X y) (z y)) H)
    (b : ∀ i ∈ t, ∀ y, ‖relativeJet i.2 (W y) (z y)‖ ≤ K) :
    RowMass ω (pairFieldSum B X W z t) (4^t.length * (((pairSize B)*K)^2 * H)) := by
  induction t with
  | nil =>
    change RowMass ω (fun _ => (0:Fin 3 → Period)) _
    exact (rowMass_zero ω).mono (by positivity)
  | cons i t ih =>
    rcases i with ⟨l,r⟩
    have h := ih (fun i hi => a i (List.mem_cons_of_mem _ hi))
      (fun i hi => b i (List.mem_cons_of_mem _ hi))
    let f := fun y => pairAction B (relativeJet l (X y) (z y)) (relativeJet r (W y) (z y))
    have m : RowMass ω f (((pairSize B)*K)^2*H) := by
      apply (a (l,r) List.mem_cons_self).mul_bound
      intro y
      apply (pairAction_bound _ _ _).trans
      have bp := pairSize_nonneg B
      rw [mul_right_comm (pairSize B) K]
      exact mul_le_mul_of_nonneg_left (b (l,r) List.mem_cons_self y) (by positivity)
    refine (m.add h wc).mono ?_
    rw [List.length_cons,pow_succ (4:ℝ) t.length]
    have low : 1 ≤ (4:ℝ)^t.length := one_le_pow₀ (by norm_num)
    linarith only [mul_le_mul_of_nonneg_right low
      (show 0 ≤ ((pairSize B)*K)^2*H by positivity)]

def pairCost (B : PairAction) (n : ℕ) (K H : ℝ) := 4^(2^n:ℕ) * (((pairSize B)*K)^2*H)

theorem lower_mass {ω : Resolved → ℝ} (wc : Continuous ω) (B : PairAction)
    (X W : Resolved → TripleInput) (z : Resolved → Labels × C2)
    {H K : ℝ} (hp : 0 ≤ H) (kp : 0 ≤ K) (base : Bool)
    (l : List Labels) (hs : ShortLabels l)
    (a : ∀ i, ShortLabels i → i.length < l.length →
      RowMass ω (fun y => relativeJet i (X y) (z y)) H)
    (b : ∀ i, ShortLabels i → i.length ≤ l.length → (base = false → i.length < l.length) →
      ∀ y, ‖relativeJet i (W y) (z y)‖ ≤ K) :
    RowMass ω (pairFieldSum B X W z (lowerPairs base l)) (pairCost B l.length K H) := by
  refine (pairFieldSum_mass wc B X W z hp kp _ ?_ ?_).mono
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4)
      (lowerPairs_length base l).le) (by positivity))
  · intro i hi
    obtain ⟨_,h,_,sub,_⟩ := lowerPairs_orders base l i hi
    exact a i.1 (hs.sub sub) h
  · intro i hi
    obtain ⟨_,_,h,_,sub⟩ := lowerPairs_orders base l i hi
    exact b i.2 (hs.sub sub) sub.length_le h

end Ricci5.Kummer.Forms.IndependentMarking
