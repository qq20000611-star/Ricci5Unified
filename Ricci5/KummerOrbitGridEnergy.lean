import Ricci5.KummerOrbitGridProduct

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
local instance instGridEnergyTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {P : BackgroundScale} {R : ℝ}

def ModeSlice.rowMap (s : ModeSlice P R) : (Resolved → Two) →ₗ[ℝ] (Resolved → Period) where
  toFun := s.rows
  map_add' := by
    intro U V
    funext y j
    exact framePair_add _ _ _ _
  map_smul' := by
    intro c U
    funext y j
    exact framePair_smul _ _ _ _

def ModeEnergyBound (s : ModeSlice P R) (U : Resolved → Two) (K : ℝ) : Prop :=
  Integrable (s.energy U) flatMeasure ∧ (∫ y, s.energy U y ∂flatMeasure) ≤ K

theorem ModeEnergyBound.mono {s : ModeSlice P R} {U : Resolved → Two} {K H : ℝ}
    (h : ModeEnergyBound s U K) (le : K ≤ H) : ModeEnergyBound s U H :=
  ⟨h.1,h.2.trans le⟩

def GridOperatorBound (s : Labels → ModeSlice P R) (S : Set Labels) (B : ℕ → ℝ) : Prop :=
  ∀ (n : ℕ) (l : List ModeIncrement), l ≠ [] → l.length ≤ n → ∀ u, ModeGrid S l u →
    ∀ v ∈ S, ∀ V H, ModeEnergyBound (s v) V H →
      ModeRowMass (modeDelta l (fun x => (s x).rowMap) u V) (B n * H)

abbrev GridRowMap := (Resolved → Two) →ₗ[ℝ] (Resolved → Period)

def GridMapBound (s : Labels → ModeSlice P R) (S : Set Labels) (A : Labels → GridRowMap)
    (B : ℕ → ℝ) : Prop :=
  ∀ (n : ℕ) (l : List ModeIncrement), l ≠ [] → l.length ≤ n → ∀ u, ModeGrid S l u →
    ∀ v ∈ S, ∀ V H, ModeEnergyBound (s v) V H →
      ModeRowMass (modeDelta l A u V) (B n * H)

def gridEnergyRate (γ L : ℝ) (B J : ℕ → ℝ) : ℕ → ℝ
  | 0 => |L|
  | n+1 => gridEnergyRate γ L B J n + 2*γ * (|J (n+1)| +
      4^(n+1) * (|B (n+1)| * gridEnergyRate γ L B J n))

theorem gridEnergyRate_nonneg {γ : ℝ} (gp : 0 ≤ γ) (L : ℝ) (B J : ℕ → ℝ) (n : ℕ) :
    0 ≤ gridEnergyRate γ L B J n := by
  induction n with
  | zero => exact abs_nonneg _
  | succ n ih => rw [gridEnergyRate]; positivity

/-- Uniform control of all mixed finite differences in the reference energy.
The free factor D preserves the scale of the squared source term. -/
theorem grid_energy_map {s : Labels → ModeSlice P R} {S : Set Labels}
    {f : Labels → Resolved → Two} {L D : ℝ} {B J : ℕ → ℝ}
    {A : Labels → GridRowMap} {γ : ℝ} (gp : 0 ≤ γ) (dp : 0 ≤ D)
    (base : ∀ u ∈ S, ModeEnergyBound (s u) (f u) (L*D))
    (op : GridMapBound s S A B)
    (src : ∀ l : List ModeIncrement, l ≠ [] → ∀ u, ModeGrid S l u →
      ModeRowMass (modeDelta l (fun x => A x (f x)) u) (J l.length * D))
    (coer : ∀ l : List ModeIncrement, l ≠ [] → ∀ u, ModeGrid S l u →
      ∀ H, ModeRowMass (A u (modeDelta l f u)) H →
        ModeEnergyBound (s u) (modeDelta l f u) (γ*H))
    (n : ℕ) (l : List ModeIncrement) (le : l.length ≤ n) (u : Labels) (g : ModeGrid S l u) :
    ModeEnergyBound (s u) (modeDelta l f u) (gridEnergyRate γ L B J n * D) := by
  induction n generalizing l u with
  | zero =>
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero le)
    exact (base u g.base).mono (mul_le_mul_of_nonneg_right (le_abs_self _) dp)
  | succ n ih =>
    have ep := gridEnergyRate_nonneg gp L B J n
    rw [gridEnergyRate]
    by_cases h : l.length ≤ n
    · exact (ih l h u g).mono (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity)) dp)
    have len : l.length = n+1 := by omega
    have ne : l ≠ [] := by intro e; simp [e] at len
    let K := |B (n+1)| * (gridEnergyRate γ L B J n * D)
    have rem := modeDelta_remainder (A:=A) (f:=f) g
      (show 0 ≤ K by unfold K; positivity) (by
        intro p q pos e x y hx hy
        have a : 0 < p.length := List.length_pos_iff.mpr pos
        exact (op (n+1) p pos (by omega) x hx y hy.base _ _ (ih q (by omega) y hy)).mono
          (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
    have r := (src l ne u g).sub rem
    rw [sub_sub_cancel,len] at r
    apply (coer l ne u g _ r).mono
    unfold K
    have a := mul_le_mul_of_nonneg_right (le_abs_self (J (n+1))) dp
    linarith only [mul_le_mul_of_nonneg_left a gp,mul_nonneg ep dp]

def gridEnergyCost (L : ℝ) (B J : ℕ → ℝ) := gridEnergyRate (64/7) L B J

theorem gridEnergyCost_nonneg (L : ℝ) (B J : ℕ → ℝ) (n : ℕ) :
    0 ≤ gridEnergyCost L B J n :=
  gridEnergyRate_nonneg (by norm_num : (0:ℝ) ≤ 64/7) L B J n

theorem grid_energy {s : Labels → ModeSlice P R} {S : Set Labels}
    {f : Labels → Resolved → Two} {L D : ℝ} {B J : ℕ → ℝ}
    (dp : 0 ≤ D)
    (base : ∀ u ∈ S, ModeEnergyBound (s u) (f u) (L*D))
    (op : GridOperatorBound s S B)
    (src : ∀ l : List ModeIncrement, l ≠ [] → ∀ u, ModeGrid S l u →
      ModeRowMass (modeDelta l (fun x => (s x).rowMap (f x)) u) (J l.length * D))
    (coer : ∀ l : List ModeIncrement, l ≠ [] → ∀ u, ModeGrid S l u →
      ∀ H, ModeRowMass ((s u).rows (modeDelta l f u)) H →
        ModeEnergyBound (s u) (modeDelta l f u) (64/7*H))
    (n : ℕ) (l : List ModeIncrement) (le : l.length ≤ n) (u : Labels) (g : ModeGrid S l u) :
    ModeEnergyBound (s u) (modeDelta l f u) (gridEnergyCost L B J n * D) := by
  exact grid_energy_map (A:=fun x => (s x).rowMap) (γ:=64/7) (by norm_num) dp
    base op src coer n l le u g

end Ricci5.Kummer.Forms.IndependentMarking
