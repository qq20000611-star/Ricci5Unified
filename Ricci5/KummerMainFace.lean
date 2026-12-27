import Ricci5.KummerMainLargeBoxes

/-! # Closed-slab extension from weighted bounds strictly before the last time -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kummer.Main

open Ricci5.Kummer Ricci5.Kummer.Terminal
open Ricci5.Kummer.Terminal.Mirror Ricci5.Kummer.PeriodFrame
open scoped ContDiff Quaternion

namespace Setup
variable {s : Setup} {u v : Point} {l : ℝ}

variable {f : Fn} {M : ℝ}

def early (u : Point) (t : ℝ) := (min u.1 t,u.2)

theorem early_mem (h : u ∈ s.slab.strip) :
    ∀ᶠ t in 𝓝[<] s.p.T, early u t ∈ s.domain := by
  filter_upwards [Ico_mem_nhdsLT s.time] with t i
  exact ⟨le_min h.1 i.1,(min_le_right _ _).trans_lt i.2⟩

theorem early_limit (h : u ∈ s.slab.strip) :
    Tendsto (early u) (𝓝[<] s.p.T) (𝓝 u) := by
  have a : Tendsto (fun t : ℝ => t) (𝓝[<] s.p.T) (𝓝 s.p.T) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  unfold early
  simpa only [min_eq_left (show u.1 ≤ s.p.T from h.2),Prod.mk.eta] using
    ((tendsto_const_nhds (x:=u.1)).min a).prodMk_nhds (tendsto_const_nhds (x:=u.2))

theorem continuous_weight (s : Setup) : Continuous s.ρ := by
  unfold ρ σ q
  fun_prop

def allowancePair (s : Setup) (M : ℝ) (u v : Point) :=
  M * (max (s.ρ u) (s.ρ v))^(s.p.γ-s.p.α) * (distP u v)^s.p.α

theorem pair_limit {ι : Type*} {L : Filter ι} {x y : ι → Point} (s : Setup) (M : ℝ)
    (k : Tendsto x L (𝓝 u)) (j : Tendsto y L (𝓝 v)) :
    Tendsto (fun n => s.allowancePair M (x n) (y n)) L (𝓝 (s.allowancePair M u v)) := by
  have d : Tendsto (fun n => distP (x n) (y n)) L (𝓝 (distP u v)) :=
    (j.snd_nhds.sub k.snd_nhds).abs.add (j.fst_nhds.sub k.fst_nhds).abs.sqrt
  have h := (s.continuous_weight.continuousAt.tendsto.comp k).max
    (s.continuous_weight.continuousAt.tendsto.comp j)
  exact ((h.rpow_const (Or.inr s.p.γ_gap.le)).const_mul M).mul
    (d.rpow_const (Or.inr s.p.holder.pos.le))

def extend (s : Setup) (f : Fn) (u : Point) := limUnder (𝓝[<] s.p.T) (fun t => f (early u t))

theorem extend_eq (s : Setup) (f : Fn) : EqOn (s.extend f) f s.domain := by
  intro x i
  unfold extend
  apply Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [Ico_mem_nhdsLT i.2] with t k
  simp only [early,min_eq_left k.1,Prod.mk.eta]

theorem Weighted.tendsto (h : s.Weighted s.domain f M) (i : u ∈ s.slab.strip) :
    Tendsto (fun t => f (early u t)) (𝓝[<] s.p.T) (𝓝 (s.extend f u)) := by
  let L := 𝓝[<] s.p.T
  let g := fun t => f (early u t)
  apply tendsto_nhds_limUnder
  change ∃ x, Tendsto g L (𝓝 x)
  apply cauchy_iff_exists_le_nhds.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
  intro ε e
  have k := s.pair_limit M ((early_limit i).comp (tendsto_snd (f:=L)))
    ((early_limit i).comp (tendsto_fst (g:=L)))
  have z : s.allowancePair M u u = 0 := by
    simp [allowancePair,distP,Real.zero_rpow s.p.holder.pos.ne']
  rw [z] at k
  have a : ∀ᶠ t in L ×ˢ L, dist (g t.1) (g t.2) < ε := by
    filter_upwards [k.eventually (gt_mem_nhds e),tendsto_fst.eventually (early_mem i),
      tendsto_snd.eventually (early_mem i)] with t b j v
    rw [Real.dist_eq]
    exact (h.2 _ v _ j).trans_lt b
  obtain ⟨S,i,T,j,r⟩ := Filter.mem_prod_iff.mp a
  refine ⟨g '' (S ∩ T),image_mem_map (inter_mem i j),?_⟩
  rintro _ ⟨x,xh,rfl⟩ _ ⟨y,yh,rfl⟩
  exact r (show (x,y) ∈ S ×ˢ T from ⟨xh.1,yh.2⟩)

end Setup

end Ricci5.Kummer.Main
