import Ricci5.KummerHolderFamily
import Ricci5.KummerBackgroundEstimate

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Global weighted size of a locally bounded Hölder family at any fixed background.
Compactness permits one bound for every index of the sequence. -/
noncomputable section
open Set Filter Topology Function Metric
namespace Ricci5.Kummer.RealGeometry.Localize.HolderFamily
open CanonicalForm CapMetric FibreWeight HodgeAffine
open Concentration Concentration.Physical Concentration.Physical.CutMetric

variable {α : ℝ} (D : HolderFamily α)

private theorem mass_bound_near (P : BackgroundScale) (δ : ℝ)
    (ha : 0 < α) (hb : α < 1) (y : Resolved) :
    ∃ U ∈ 𝓝 y, ∃ M : ℝ, ∀ z ∈ U, ∀ n, mass P δ (D.form n) z ≤ M := by
  obtain ⟨⟨i,p,e⟩,hf⟩ := P.has_adapted_frame y
  subst y
  obtain ⟨V,hV,B,_,_,b,_⟩ := D.holder_chart ha.le hb.le i p.val p.property
  have c : Continuous (fun z : Resolved × C2 × C2 =>
      chartDual P i z.2.1 z.2.2 / (fourth P.a z.1)^(δ/2)) :=
    ((chart_dual_continuous P i).comp continuous_snd).div
      (((fourth_continuous P.a).comp continuous_fst).rpow_const
        (fun z => Or.inl (fourth_pos P.ha z.1).ne'))
      (fun z => (Real.rpow_pos_of_pos (fourth_pos P.ha z.1) _).ne')
  obtain ⟨M,hM⟩ := (isCompact_univ.prod ((isCompact_closedBall p.val 1).prod
      (isCompact_closedBall (0 : C2) B))).exists_bound_of_continuousOn c.continuousOn
  refine ⟨{z | ∀ n, mass P δ (D.form n) z ≤ M},?_,M,fun _ h => h⟩
  rw [← i.param_embedding.map_nhds_eq p,Filter.mem_map]
  filter_upwards [((i.active_open P.S).preimage i.param_embedding.continuous).mem_nhds hf,
    continuous_subtype_val.continuousAt.preimage_mem_nhds
      (inter_mem hV (closedBall_mem_nhds p.val one_pos))] with q hq h n
  have v : representative (D.form n) i q.val ∈ closedBall (0 : C2) B := by
    rw [mem_closedBall,dist_zero_right]
    exact b n q.val h.1
  have t := hM (i.param q,q.val,representative (D.form n) i q.val) ⟨mem_univ _,h.2,v⟩
  rw [representative_at] at t
  unfold mass
  rw [dual_in_frame P (i.atParam q) hq]
  exact (le_abs_self _).trans t

theorem weight_bound (P : BackgroundScale) (ν : ℝ) (ha : 0 < α) (hb : α < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, atWeight (geometry P) (ν+2) (D.form n) B := by
  let Q := fun U : Set Resolved => ∃ M : ℝ, ∀ z ∈ U, ∀ n, mass P (-(ν+2)) (D.form n) z ≤ M
  suffices h : Q univ by
    obtain ⟨M,b⟩ := h
    refine ⟨Real.sqrt (max 0 M),Real.sqrt_nonneg _,fun n => ?_⟩
    apply (weight_iff P (ν+2) _ (Real.sqrt_nonneg _)).mpr
    rw [Real.sq_sqrt (le_max_left 0 M)]
    exact fun z => (b z (mem_univ _) n).trans (le_max_right _ _)
  refine isCompact_univ.induction_on (p:=Q) ⟨0,by simp⟩ ?_ ?_ ?_
  · rintro U V sub ⟨M,b⟩
    exact ⟨M,fun z hz => b z (sub hz)⟩
  · rintro U V ⟨M,b⟩ ⟨N,c⟩
    refine ⟨max M N,?_⟩
    rintro z (hz|hz) n
    · exact (b z hz n).trans (le_max_left _ _)
    · exact (c z hz n).trans (le_max_right _ _)
  intro y _
  rw [nhdsWithin_univ]
  exact D.mass_bound_near P (-(ν+2)) ha hb y

end Ricci5.Kummer.RealGeometry.Localize.HolderFamily

namespace Ricci5.Kummer.RealGeometry.Localize.Smoothing
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric

theorem weight_bound {u : OneForm} {α : ℝ} (D : Smoothing u α) (P : BackgroundScale)
    (ν : ℝ) (ha : 0 < α) (hb : α < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, atWeight (geometry P) (ν+2) (D.form n) B :=
  D.family.weight_bound P ν ha hb

end Ricci5.Kummer.RealGeometry.Localize.Smoothing
