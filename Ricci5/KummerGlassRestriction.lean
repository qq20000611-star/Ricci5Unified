import Ricci5.KummerGlassClosed

/-! # Restriction to a common closed slab preserves all classical readings -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Glass

open Kummer.AxisHeat Parametrix AtlasHeat Upgrade Cylinder
variable {T α M N r s : ℝ} {z y : Y} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D D' : Set Y}
  {I : Type*} {p : Ultrafilter I} {f g : I → Field} {l : Filter I}

theorem Eq_slice (h : EqOn F G (slab T)) (m : r ∈ Icc 0 T) :
    slice F r = slice G r := funext fun x => h (show (r,x) ∈ slab T from m)

theorem Eq_first (h : EqOn F G (slab T)) (i : Ix) : EqOn (ds i F) (ds i G) (slab T) := by
  intro z m
  rw [ds,ds,Eq_slice h (show z.1 ∈ Icc 0 T from m)]

theorem Eq_time (h : EqOn F G (slab T)) (z : Y) :
    (fun t => F (t,z.2)) =ᶠ[𝓝[Icc 0 T] z.1] (fun t => G (t,z.2)) :=
  eventually_mem_nhdsWithin.mono fun t m => h (show (t,z.2) ∈ slab T from m)

theorem Eq_tower (h : EqOn F G (slab T)) (d : degree w ≤ 2) :
    EqOn (tower T F w) (tower T G w) (slab T) := by
  rcases cases₂ d with rfl|⟨i,rfl⟩|rfl|⟨i,j,rfl⟩
  · exact h
  · exact Eq_first h i
  · exact fun z m => (Eq_time h z).derivWithin_eq (h m)
  exact Eq_first (Eq_first h j) i

theorem Estimate.congr (u : Estimate D T α M F) (d : D ⊆ slab T) (h : EqOn F G (slab T)) :
    Estimate D T α M G := by
  refine ⟨u.nn,fun z m => ⟨?_,?_⟩,?_,?_,?_⟩
  · rw [←Eq_slice h (show z.1 ∈ Icc 0 T from d m)]
    exact (u.smooth z m).space
  · exact (u.smooth z m).time.congr_of_eventuallyEq (Eq_time h z).symm (h (d m)).symm
  · intro w q z m
    rw [←Eq_tower h q (d m)]
    exact u.bound.sup _ q _ m
  · intro w q z m y n r p v
    rw [←Eq_tower h q.le (d m),←Eq_tower h q.le (d n)]
    exact u.bound.top _ q m n p v
  intro w q z m y n r p v e
  have l : degree w ≤ 2 := by omega
  rw [←Eq_tower h l (d m),←Eq_tower h l (d n)]
  exact u.bound.time _ q m n p v e

end Ricci5.Glass
