import Ricci5.KummerCylinderUltra

/-! # Stability of Hölder and time bounds and uniform convergence on compact windows -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Cylinder

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} {l : Filter I} {f g h : I → Field} {r R : ℝ}

variable {m : Mask z r R}
open AtlasHeat

variable {p : Ultrafilter I} {β : ℝ}

theorem Controlled.around (c : Controlled l T β f z) :
    ∀ᶠ y in 𝓝[slab T] z, Controlled l T β f y := by
  obtain ⟨D,d,h⟩ := c
  filter_upwards [eventually_eventually_nhdsWithin.mpr d] with y e using ⟨D,e,h⟩

theorem Controlled.local_limit (c : Controlled p T β f z) :
    Local T β (limit p f) z := by
  obtain ⟨D,d,M,a,b⟩ := c
  have e (x) (w : x ∈ D) : Tendsto (fun i => f i x) p (𝓝 (limit p f x)) :=
    ultra_bdd (M:=M) (b.mono fun _ q => q.1 x w)
  refine ⟨D,d,M,a,fun y u => le_of_tendsto (e y u).abs (b.mono fun _ q => q.1 y u),?_⟩
  intro y h x v r t s
  exact le_of_tendsto ((e x v).sub (e y h)).abs (b.mono fun _ q => q.2 h v t s)

def TimeControl (l : Filter I) (T α : ℝ) (f : I → Field) (z : Y) :=
  ∃ D ∈ 𝓝[slab T] z, ∃ M : ℝ, 0 ≤ M ∧
    ∀ᶠ n in l, Bdd D (f n) M ∧ Tick D (f n) (1+α) M

theorem TimeControl.around (c : TimeControl l T α f z) :
    ∀ᶠ y in 𝓝[slab T] z, TimeControl l T α f y := by
  obtain ⟨D,d,h⟩ := c
  filter_upwards [eventually_eventually_nhdsWithin.mpr d] with y e using ⟨D,e,h⟩

theorem TimeControl.half (c : TimeControl p T α f z) : Half T α (limit p f) z := by
  obtain ⟨D,d,M,a,b⟩ := c
  have e (x) (w : x ∈ D) : Tendsto (fun i => f i x) p (𝓝 (limit p f x)) :=
    ultra_bdd (M:=M) (b.mono fun _ q => q.1 x w)
  refine ⟨D,d,M,a,fun y u => le_of_tendsto (e y u).abs (b.mono fun _ q => q.1 y u),?_⟩
  intro y h x v r t s j
  exact le_of_tendsto ((e x v).sub (e y h)).abs (b.mono fun _ q => q.2 h v t s j)

theorem compact_fades (c : ∀ᶠ y in 𝓝[slab T] z, Converges l T f 0 y) :
    Fades l T f z := by
  obtain ⟨r,b,d⟩ := disk_subset c
  refine ⟨_,disk_nhds b,fun ε e => ?_⟩
  apply joint_compact (D:=disk T z r) (P:=fun n y => |f n y| ≤ ε)
    (disk_compact _ _ _) inter_subset_right
  intro y m
  exact (Filter.Tendsto.abs (show Converges l T f 0 y from d m)).eventually
    (ge_mem_nhds (by simpa))

end Ricci5.Cylinder
