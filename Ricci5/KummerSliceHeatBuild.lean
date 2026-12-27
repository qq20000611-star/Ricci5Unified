import Ricci5.KummerSliceHeatChange

/-! # Uniform estimates for the partition synthesis of first derivatives -/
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

variable {X J : Type} [TopologicalSpace X] [Fintype J] {S : Atlas X J T α}
  {a b : Frame X J} {p : ℝ × X} {u : ι → Section X J}
open scoped Classical

def Family (L : Prefixes ι T) (S : Atlas X J T α) (u : ι → Section X J) :=
  ∀ a ∈ S.frames, ∀ p ∈ zone T X, p ∈ a.map.source → InFrame L α a u p

variable [T2Space X]

theorem atom (v : Patch S B) (j : a ∈ S.frames) (c : J) (k : Fraction α)
    (m : p ∈ a.map.source) (q : ∀ z, FirstOrder L α f z) :
    InFrame L α a (fun i => v.atom c (f i)) p := by
  by_cases w : p ∈ v.carrier
  · have b := (v.carrier_mem w).1
    apply InFrame.transfer k j v.frame m b
    intro d
    have g := First.c2 (T:=T) (z:=v.a.map p) k ((v.basis_smooth c d).contDiffAt.of_le (by simp))
    apply ((q _).mul g).congr
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (v.a.map.open_target.mem_nhds (v.a.map.map_source b))] with z h
    intro i
    rw [Patch.atom,Frame.view,v.push_at (v.a.map.map_target h),v.a.map.right_inv h,
      show v.a.chart.symm z.2 = (v.a.map.symm z).2 from rfl,LinearEquiv.apply_symm_apply]
    rfl
  intro d
  apply (FirstOrder.zero _ _ _).congr
  have l : a.map.symm (a.map p) ∉ v.carrier := by rwa [a.map.left_inv m]
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((a.map.continuousAt_symm (a.map.map_source m))
    (v.compact_carrier.isClosed.isOpen_compl.mem_nhds l))] with z e
  exact fun i => by simp [Frame.view,v.atom_zero c (F:=f i) (p:=a.map.symm z) e]

variable (c : Cover S B) {P : ι → c.Index → Tower}

theorem build (k : Fraction α) (q : ∀ i : c.Index, ∀ z, FirstOrder L α (fun a => P a i []) z) :
    Family L S (fun a => c.build (P a)) := by
  intro a x p _ b d
  have e (i : c.Index) := atom i.1.val x i.2 k b (q i) d
  apply (FirstOrder.total e).congr
  filter_upwards with z
  intro a
  simp [Cover.build,Cover.decode,Frame.view,Finset.sum_apply]

end Ricci5.SliceHeat
