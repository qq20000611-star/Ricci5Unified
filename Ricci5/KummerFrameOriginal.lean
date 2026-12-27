import Ricci5.KummerFrameEstimates
import Ricci5.KummerRoughLocalTests

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Return the tests for local second derivatives to the original
metric and right-hand side. There is no transformed forcing hypothesis. -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.Schauder.SecondOrder.Frame
open LocalMetric LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {C : Square} {x : E} {g : MetricField} {v : E → E}
variable {p : E} {α : ℝ} {m : ℕ → MetricField} {b f : ℕ → E → E}

theorem finite_entries (C : Square) : ∃ K : ℝ, ∀ i j, |C i j|≤K ∧ |C⁻¹ i j|≤K := by
  let M (i j : I) := |C i j|+|C⁻¹ i j|
  have pos (i j : I) : 0≤M i j := by unfold M; positivity
  refine ⟨∑ i, ∑ j, M i j,fun i j => ?_⟩
  have le := (Finset.single_le_sum (fun k _ => pos i k) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun t _ => pos k t) (Finset.mem_univ i))
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans le,
    (le_add_of_nonneg_left (abs_nonneg _)).trans le⟩

theorem original_tests {B : Square} (hB : IsUnit B.det) (ha : 0<α)
    {s U J L : ℝ} (hs : 0<s)
    (input : ∀ᶠ n in atTop, ∃ O, RoughChart (m n) (b n) 1 O p s α U J L) :
    Tests p α m b B := by
  let C := B⁻¹
  have hC : IsUnit C.det := by
    rw [show C=B⁻¹ from rfl,Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
    exact hB.inv
  let t := s/(‖act C‖+1)
  have ht : 0<t := by dsimp [t]; positivity
  have fit : ‖act C‖*t ≤ s := by
    have e : (‖act C‖+1)*t=s := mul_div_cancel₀ _ (by positivity)
    linarith
  obtain ⟨K,hk⟩ := finite_entries C
  refine ⟨t,cost K U,cost K J,coeffCost K L,ht,?_⟩
  filter_upwards [input] with n hn
  obtain ⟨O,h⟩ := hn
  have raw : RoughChart (m n) (b n) 1 O (act C (act B p)) s α U J L := by
    rwa [show act C (act B p)=p from frame_point hB p]
  exact ⟨_,transformed hC fit ht ha.le (fun a i => (hk a i).1) (fun a i => (hk a i).2) raw⟩

def EquationAt (p : E) (m : ℕ → MetricField) (b f : ℕ → E → E) :=
  ∃ R : ℝ, 0<R ∧ ∀ᶠ n in atTop, ∀ x∈closedBall p R, roughOne (m n) (b n) x = f n x

def OriginalData (Ω : Set E) (α : ℝ) (m : ℕ → MetricField) (b f : ℕ → E → E) :=
  ∀ p∈Ω, ∃ s U J L : ℝ, 0<s ∧ ∀ᶠ n in atTop,
    (∃ O, LocalField O p s U (entries (b n))) ∧
    (∀ x∈closedBall p s, RegularAt (m n) x) ∧
    ConnectionBounds (m n) 1 (closedBall p s) s α L ∧
    ∀ j, Box (closedBall p s) s α (entries (f n) j) J

theorem OriginalData.tests {Ω : Set E} (data : OriginalData Ω α m b f)
    (ha : 0<α) (eq : ∀ p∈Ω, EquationAt p m b f) (G : MetricField) :
    LocalTests Ω α m G b := by
  intro p hp pos
  obtain ⟨s,U,J,L,hs,H⟩ := data p hp
  obtain ⟨R,hR,E⟩ := eq p hp
  let t := min s R
  have ht := lt_min hs hR
  have le : t≤s := min_le_left _ _
  have inc : closedBall p t ⊆ closedBall p s := closedBall_subset_closedBall le
  have inc' : closedBall p t ⊆ closedBall p R := closedBall_subset_closedBall (min_le_right _ _)
  refine original_tests (frame_unit pos) ha (U:=U) (J:=J) (L:=L) ht ?_
  filter_upwards [H,E] with n hn en
  obtain ⟨⟨O,h⟩,reg,M,F⟩ := hn
  refine ⟨O,⟨ht,h.nonneg,h.domain,inc.trans h.inside,h.smooth,fun j x hx => h.bound j x (inc hx)⟩,
    fun _ hx => reg _ (inc hx),M.restrict inc ht.le le ha.le,fun j => ?_⟩
  refine box_congr ((F j).restrict inc ht.le le ha.le) ?_
  intro x hx
  rw [one_mul,en x (inc' hx)]
  rfl

end Ricci5.Kummer.Schauder.SecondOrder.Frame
