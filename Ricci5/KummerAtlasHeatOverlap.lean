import Ricci5.KummerAtlasHeatError

/-! # Transfer of the error and of the equation across an overlap -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.AtlasHeat

open Kummer.AxisHeat Parametrix
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {X : Type*} [TopologicalSpace X] {J : Type*}

open Metric
variable {S : Atlas X J T α}

namespace Patch
variable (v : Patch S B) {p : ℝ × X}

open scoped Classical

variable [Fintype J]

variable [T2Space X] {a : Frame X J}

theorem action (e : Coherent S) (x : a ∈ S.frames) (c : J) (k : Fraction α) (t : 0 < T)
    (l : p ∈ zone T X) (b : p ∈ a.map.source) (f : Par T V 2 α M) (n : 0 ≤ M) :
    At T a (v.atom c (V [])) p ∧
      a.op T (v.atom c (V [])) p = v.atom c (v.lead V) p + v.error c V p := by
  by_cases w : p ∈ v.carrier
  · obtain ⟨g,y⟩ := v.own c k t l w f n
    have u := (v.carrier_mem w).1
    exact ⟨At.transfer x v.frame b u g,(e _ v.frame _ x p l u b _ g).symm.trans y⟩
  have h : ∀ d, a.view (v.atom c (V [])) d =ᶠ[𝓝 (a.map p)] 0 :=
    v.other b w fun _ j d => mul_eq_zero_of_left ((v.basis_zero c d j).eq_of_nhds) _
  refine ⟨fun d => (Smooth.const 0).congr (h d),?_⟩
  rw [v.atom_zero c w,v.error_zero c w,add_zero,Frame.op]
  have r (d : J) := (a.q.act_congr (V:=0) h d (T:=T)).trans (a.q.act_zero T d)
  exact (congrArg _ (funext r)).trans (map_zero _)

omit [T2Space X] in
theorem read_output (c : J) (o : Dir) (d : J) (x : a ∈ S.frames) (k : Fraction α)
    (t : 0 < T) (z' : z ∈ a.map.target) (l : z ∈ slab T)
    (b : a.map.symm z ∈ v.a.map.source) : Local T α (a.view (v.output c o) d) z := by
  obtain ⟨m,r⟩ := S.smooth a x v.a v.frame _ (a.target.mp z') (v.a.source.mp b)
  have h (e : J) : Local T α (fun y => a.matrix v.a d e y.2 *
      v.coeff c o e (change (a.between v.a) y)) z := by
    have q : ContDiffAt ℝ 1 (fun y : Y => a.matrix v.a d e y.2) z :=
      ((r d e).comp _ contDiffAt_snd).of_le (by simp)
    have j : change (a.between v.a) z ∈ v.a.map.target := v.a.map.map_source b
    exact (Local.c1 k q).mul ((v.coeff_local c o e k t j l).comp (m.of_le (by simp)))
  apply (Local.total h).congr
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((a.map.continuousAt_symm z')
    (v.a.map.open_source.mem_nhds b))] with y u
  rw [a.change_view v.a u]
  exact Finset.sum_congr rfl fun e _ => congrArg _ (v.recover u (v.coeff c o) e).eq_of_nhds.symm

def shared (w : Patch S B) := v.a.map '' (v.carrier ∩ w.carrier)

omit [Fintype J] in
theorem shared_compact (w : Patch S B) : IsCompact (v.shared w) :=
  (v.compact_carrier.inter_right w.compact_carrier.isClosed).image_of_continuousOn
    (v.a.map.continuousOn.mono (fun _ y => (v.carrier_mem y.1).1))

omit [Fintype J] [T2Space X] in
theorem shared_mem {w : Patch S B} (g : z ∈ v.shared w) :
    z ∈ v.a.map.target ∧ v.a.map.symm z ∈ w.a.map.source := by
  obtain ⟨p,⟨u,j⟩,rfl⟩ := g
  have d := (v.carrier_mem u).1
  exact ⟨v.a.map.map_source d,by rw [v.a.map.left_inv d]; exact (w.carrier_mem j).1⟩

end Patch

end Ricci5.AtlasHeat
