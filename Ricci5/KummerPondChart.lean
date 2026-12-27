import Ricci5.KummerPondSupply

/-! # A bounded affine presentation of every point close to a resolved tip -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Pond

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens
open Outside (ρ component project duration Above)
open Microscope (atTime angle Focus Grid)
open Kummer.EHBolt Kummer.Forms
open BaseMetric (lateral height)
open Convey (Expanded Zone)
variable [FlatShape] {L : Setup} {c M l T : ℝ} {a : Stage L} {z : Y}
    {P : FiveManifold} {t r u : ℝ} {x : E} {j : J} {U V F : Tensor}

open CapRead (realPoint site)
open CapScale (dilate)
variable {q : C2} {b : Tip} {d : Bool}

theorem presentation (h : q ∈ affineDomain) (k : 0 < r) (s : radiusSq q ≤ 4*r^2)
    (b : Tip) (d : Bool) (u : ℝ) :
    ∃ i : Bool, ∃ p : C2, ‖p‖ ≤ 4 ∧ realPoint b d q u = realPoint b i (dilate r p) u := by
  have a (p : C2) (l : ‖p.1‖ ≤ 1) (m : radiusSq p ≤ 4*r^2) :
      ∃ v : C2, ‖v‖ ≤ 4 ∧ p = dilate r v := by
    refine ⟨(p.1,(r^2)⁻¹ • p.2),?_,?_⟩
    · rw [Prod.norm_def,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
      apply max_le (l.trans (by norm_num))
      rw [inv_mul_le_iff₀ (by positivity),mul_comm]
      exact (le_mul_of_one_le_right (norm_nonneg _) (show 1 ≤ CapMetric.weight p.1 from
        le_add_of_nonneg_right (Complex.normSq_nonneg _))).trans m
    refine Prod.ext rfl ?_
    exact (smul_inv_smul₀ (pow_ne_zero 2 k.ne') p.2).symm
  by_cases e : ‖q.1‖ ≤ 1
  · obtain ⟨v,l,rfl⟩ := a q e s
    exact ⟨d,v,l,rfl⟩
  have g : q.1 ≠ 0 := by intro f; simp [f] at e
  have w : ‖(affineChange q).1‖ ≤ 1 := by
    change ‖q.1⁻¹‖ ≤ 1
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (le_of_not_ge e)
  obtain ⟨v,l,f⟩ := a _ w ((radiusSq_change g).trans_le s)
  exact ⟨!d,v,l,by rw [Reframe.other_point h g,f]⟩

theorem exceptional (h : blowdown P.1 ∉ Kummer.regular) (k : 0 < r)
    (m : Circle.exp u = P.2) :
    ∃ b d p, ‖p‖ ≤ 4 ∧ P = realPoint b d (dilate r p) u := by
  rcases two_kinds_of_charts P.1 with ⟨t,p,e⟩|⟨b,d,p,e⟩
  · apply (h _).elim
    rw [←e]
    exact window_regular t p
  have a : p.val.2 = 0 := by
    by_contra n
    apply h
    rw [←e]
    exact (regular_iff_normal_ne_zero b d p).mpr n
  obtain ⟨i,q,v,f⟩ := presentation p.property k (by simp [radiusSq,a]; positivity) b d u
  refine ⟨b,i,q,v,?_⟩
  rw [←f]
  exact Prod.ext ((CapRead.actual b d p.property u).trans e).symm m.symm

end Ricci5.Pond
