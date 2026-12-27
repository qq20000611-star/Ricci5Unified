import Ricci5.KummerAtlasHeatSecond

/-! # Interior change of time origin for parabolic fields -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Epoch

open Kummer.AxisHeat AtlasHeat Parametrix
variable {T S α τ : ℝ} {z y : Y} {F G : Field}

def move (τ : ℝ) (z : Y) : Y := (z.1+τ,z.2)
def read (τ : ℝ) (F : Field) := F ∘ move τ

structure Interior (T S τ : ℝ) (z : Y) : Prop where
  current : z.1 ∈ Ioo 0 T
  old : z.1+τ ∈ Ioo 0 S

namespace Interior
variable (m : Interior T S τ z)
include m

theorem nearby : ∀ᶠ y in 𝓝[slab T] z, Interior T S τ y := by
  have h : ContinuousAt (fun y : Y => y.1+τ) z := by fun_prop
  filter_upwards [(continuousAt_fst.tendsto.eventually (isOpen_Ioo.eventually_mem m.current)).filter_mono
    nhdsWithin_le_nhds,(h.tendsto.eventually (isOpen_Ioo.eventually_mem m.old)).filter_mono
      nhdsWithin_le_nhds] with y a b using ⟨a,b⟩

theorem maps : Tendsto (move τ) (𝓝[slab T] z) (𝓝[slab S] (move τ z)) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨(show ContinuousAt (move τ) z by unfold move; fun_prop).tendsto.mono_left nhdsWithin_le_nhds,
      m.nearby.mono fun _ k => ⟨k.old.1.le,k.old.2.le⟩⟩

theorem near (d : Local S α F (move τ z)) : Local T α (read τ F) z := by
  obtain ⟨D,k,M,h,b,o⟩ := d
  refine ⟨_,m.maps k,M,h,fun x a => b _ a,?_⟩
  intro x a y g r l n
  apply o (show move τ x ∈ D from a) (show move τ y ∈ D from g) l
  exact ⟨n.space,by simpa only [move,add_sub_add_right_eq_sub] using n.time⟩

theorem half (d : Half S α F (move τ z)) : Half T α (read τ F) z := by
  obtain ⟨D,k,M,h,b,o⟩ := d
  refine ⟨_,m.maps k,M,h,fun x a => b _ a,?_⟩
  intro x a y g r l n e
  apply o (show move τ x ∈ D from a) (show move τ y ∈ D from g) l _ e
  exact ⟨n.space,by simpa only [move,add_sub_add_right_eq_sub] using n.time⟩

theorem first (d : First S α F (move τ z)) : First T α (read τ F) z :=
  ⟨m.maps.eventually d.near,m.near d.zero,m.half d.half,fun i => m.near (d.one i)⟩

end Interior

end Ricci5.Epoch
