import Ricci5.KummerTransverseFamily

/-! # Uniform control of coefficients depending smoothly on a Hölder path -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Transverse

open Kummer.AxisHeat Parametrix AtlasHeat SliceHeat MeasureTheory
open ProductAtlas (Mild)
variable {T α M N C r : ℝ} {z y : Y} {D U : Set Y}
  {ι X : Type} [TopologicalSpace X] {L : Prefixes ι T} {f g : X → ι → Field}
  {x : X} {K S : Set X}

def Coefficient (T α : ℝ) (h : X → Field) (x : X) (z : Y) :=
  ∃ K ∈ 𝓝 x, ∃ D ∈ 𝓝[slab T] z, ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ K,
    Bdd D (h p) M ∧ Osc D (h p) α M

section
variable {V P : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {G : Y → V} {p : P} {φ : P × V → ℝ}

theorem smooth (e : Mild T α G z) (s : ContDiffAt ℝ 1 φ (p,G z)) :
    Coefficient T α (fun u y => φ (u,G y)) p z := by
  obtain ⟨M,B,m,l⟩ := s.exists_lipschitzOnWith
  have g : ∀ᶠ u in 𝓝 (p,G z), |φ u| < |φ (p,G z)|+1 :=
    s.continuousAt.abs.eventually (gt_mem_nhds (by linarith))
  rw [nhds_prod_eq] at m g
  obtain ⟨K,k,U,u,h⟩ := mem_prod_iff.mp
    (inter_mem m (show {u | |φ u| < |φ (p,G z)|+1} ∈ _ from g))
  obtain ⟨D,d,C,c,b⟩ := e.osc
  refine ⟨_,k,_,inter_mem d (e.cont u),|φ (p,G z)|+1+M*C,by positivity,fun q i => ⟨?_,?_⟩⟩
  · intro y a
    exact ((h (show (q,G y) ∈ K ×ˢ U from ⟨i,a.2⟩)).2.le).trans
      (le_add_of_nonneg_right (by positivity))
  intro x a y j r v w
  have t := l.dist_le_mul _ (h (show (q,G y) ∈ K ×ˢ U from ⟨i,j.2⟩)).1 _
    (h (show (q,G x) ∈ K ×ˢ U from ⟨i,a.2⟩)).1
  rw [Real.dist_eq,Prod.dist_eq,dist_self,max_eq_right dist_nonneg] at t
  exact t.trans ((mul_le_mul_of_nonneg_left (b _ a.1 _ j.1 _ v w) (by positivity)).trans
    (by rw [←mul_assoc]; gcongr; exact le_add_of_nonneg_left (by positivity)))
end

end Ricci5.Transverse
