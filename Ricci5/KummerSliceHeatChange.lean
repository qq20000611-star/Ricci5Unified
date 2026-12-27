import Ricci5.KummerSliceHeatFirst

/-! # The first derivative estimate is invariant under smooth changes of coordinates and frame -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.SliceHeat

open Kummer.AxisHeat Parametrix AtlasHeat
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {ι : Type} {L : Prefixes ι T} {f g h : ι → Field}

theorem FirstOrder.comp {u : E → E} (k : Fraction α) (h : ContDiffAt ℝ 3 u z.2)
    (q : FirstOrder L α f (change u z)) :
    FirstOrder L α (fun a y => f a (change u y)) z := by
  have p := h.of_le (show (1:WithTop ℕ∞) ≤ 3 by decide)
  refine ⟨?_,q.value.comp p,fun i => ?_⟩
  · filter_upwards [(change_lim h.continuousAt).eventually q.near,
      mem_nhdsWithin_of_mem_nhds (continuousAt_snd (h.eventually (by simp)))] with y b d
    intro a
    exact DifferentiableAt.comp (f:=u) (g:=slice (f a) y.1) _ (b a)
      ((show ContDiffAt ℝ 3 u y.2 from d).differentiableAt (by simp))
  apply (Uniform.total fun j => ((q.space j).comp p).mul
    (Local.c1 k ((tangent_c h i j).of_le (by simp)))).congr
  filter_upwards [(change_lim h.continuousAt).eventually q.near,
    mem_nhdsWithin_of_mem_nhds (continuousAt_snd (h.eventually (by simp)))] with y e d
  intro a
  rw [AtlasHeat.chain ((show ContDiffAt ℝ 3 u y.2 from d).differentiableAt (by simp)) (e a) i]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable {X J : Type} [TopologicalSpace X] [Fintype J] {S : Atlas X J T α}
  {a b : Frame X J} {p : ℝ × X} {u : ι → Section X J}

def InFrame (L : Prefixes ι T) (α : ℝ) (a : Frame X J) (u : ι → Section X J) (p : ℝ × X) :=
  ∀ c, FirstOrder L α (fun i => a.view (u i) c) (a.map p)

theorem InFrame.transfer (k : Fraction α) (i : a ∈ S.frames) (j : b ∈ S.frames)
    (m : p ∈ a.map.source) (n : p ∈ b.map.source) (h : InFrame L α b u p) :
    InFrame L α a u p := by
  have l : a.map.symm (a.map p) ∈ b.map.source := by rwa [a.map.left_inv m]
  obtain ⟨d,r⟩ := S.smooth a i b j _ (a.target.mp (a.map.map_source m)) (b.source.mp l)
  intro c
  have w (e : J) : FirstOrder L α (fun i y => a.matrix b c e y.2 *
      b.view (u i) e (change (a.between b) y)) (a.map p) := by
    have q : ContDiffAt ℝ 2 (fun y : Y => a.matrix b c e y.2) (a.map p) :=
      ((r c e).comp _ contDiffAt_snd).of_le (by simp)
    have v := h e
    rw [←a.convert_at b m] at v
    exact (v.comp k (d.of_le (by simp))).mul (First.c2 k q)
  apply (FirstOrder.total w).congr
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    ((a.map.continuousAt_symm (a.map.map_source m)) (b.map.open_source.mem_nhds l))] with y o
  exact fun i => (a.change_view b o (u i) c).symm

end Ricci5.SliceHeat
