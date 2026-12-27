import Ricci5.KummerOrbitExceptionalEmbedding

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

variable {o : C2} {ρ : ℝ} {U : C2 → Two} {n : ℕ}

theorem InteriorOrder.on_ball (h : InteriorOrder (n+3) o ρ U) {r : ℝ}
    (hr : r ∈ Ioo (0:ℝ) ρ) :
    ∃ F : C2 → Two, ContDiff ℝ n F ∧ F =ᵐ[windowHaar.restrict (ball o r)] U := by
  let _ := two_finite
  let b := Module.finBasis ℝ Two
  obtain ⟨f,hf,eq⟩ := h.components hr b
  choose g sm eg using fun i => (hf i).1.representative (n:=n) (hf i).2
  refine ⟨assembleTwo b g,?_,?_⟩
  · unfold assembleTwo
    exact ContDiff.sum (fun i _ => (sm i).smul contDiff_const)
  · have e : assembleTwo b g =ᵐ[windowHaar] assembleTwo b f := by
      filter_upwards [ae_all_iff.mpr eg] with x hx
      exact Finset.sum_congr rfl fun i _ => by rw [hx i]
    exact Filter.EventuallyEq.trans (ae_restrict_of_ae e) (ae_restrict_of_forall_mem measurableSet_ball
      (fun x hx => eq (ball_subset_closedBall hx)))

theorem InteriorOrder.representative (h : InteriorOrder (n+3) o ρ U) :
    ∃ F : C2 → Two, ContDiffOn ℝ n F (ball o ρ) ∧ F =ᵐ[windowHaar.restrict (ball o ρ)] U := by
  classical
  let I := {r : ℚ // (r:ℝ) ∈ Ioo (0:ℝ) ρ}
  let V (i : I) := ball o (i.val : ℝ)
  have cover : ball o ρ = ⋃ i : I, V i := by
    ext x
    rw [mem_iUnion]
    constructor
    · intro hx
      obtain ⟨r,a,b⟩ := exists_rat_btwn (mem_ball.mp hx)
      exact ⟨⟨r,dist_nonneg.trans_lt a,b⟩,a⟩
    · rintro ⟨i,hi⟩
      exact ball_subset_ball i.property.2.le hi
  choose G sm eg using fun i : I => h.on_ball i.property
  have pick (x) (hx : x ∈ ball o ρ) : ∃ i, x ∈ V i := mem_iUnion.mp (cover ▸ hx)
  let F (x : C2) := if hx : x ∈ ball o ρ then G (pick x hx).choose x else 0
  have loc (i : I) : EqOn F (G i) (V i) := by
    intro x hx
    have a : x ∈ ball o ρ := ball_subset_ball i.property.2.le hx
    unfold F
    rw [dite_eq_left a]
    let j := (pick x a).choose
    have e : G j =ᵐ[windowHaar.restrict (V j ∩ V i)] G i :=
      Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset inter_subset_left (eg j))
        (ae_restrict_of_ae_restrict_of_subset inter_subset_right (eg i).symm)
    exact Measure.eqOn_open_of_ae_eq e (isOpen_ball.inter isOpen_ball)
      (sm j).continuous.continuousOn (sm i).continuous.continuousOn
      (show x ∈ V j ∩ V i from ⟨(pick x a).choose_spec,hx⟩)
  refine ⟨F,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := pick x hx
    exact ((sm i).contDiffAt.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hi) (loc i))).contDiffWithinAt
  · rw [cover]
    apply (ae_restrict_iUnion_iff _ _).mpr
    intro i
    exact Filter.EventuallyEq.trans (ae_restrict_of_forall_mem measurableSet_ball (fun _ hx => loc i hx)) (eg i)

end Ricci5.Kummer.Forms.IndependentMarking
