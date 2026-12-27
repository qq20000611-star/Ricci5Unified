import Ricci5.KummerUpgradeCompare

/-! # Joint limits on a compact subset of the closed slab -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Upgrade

open Kummer.AxisHeat Parametrix AtlasHeat
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {I : Type*} {l : Filter I} {f g : I → Field}

def joint (l : Filter I) (T : ℝ) (z : Y) := l ×ˢ 𝓝[slab T] z

def Converges (l : Filter I) (T : ℝ) (f : I → Field) (F : Field) (z : Y) :=
  Tendsto (Function.uncurry f) (joint l T z) (𝓝 (F z))

theorem joint_fst : Tendsto (Prod.fst : I × Y → I) (joint l T z) l := tendsto_fst
theorem joint_snd : Tendsto (Prod.snd : I × Y → Y) (joint l T z) (𝓝[slab T] z) := tendsto_snd

theorem joint_compact (c : IsCompact D) (d : D ⊆ slab T) {P : I → Y → Prop}
    (h : ∀ z ∈ D, ∀ᶠ p in joint l T z, P p.1 p.2) : ∀ᶠ i in l, ∀ y ∈ D, P i y := by
  refine c.induction_on (p:=fun S => ∀ᶠ i in l, ∀ y ∈ S, P i y) (by simp)
    (fun _ _ u v => v.mono (fun _ a _ b => a _ (u b))) ?_ ?_
  · intro A B u v
    filter_upwards [u,v] with i a b y j using j.elim (a y) (b y)
  intro x m
  obtain ⟨A,a,S,s,r⟩ := Filter.mem_prod_iff.mp (h x m)
  refine ⟨S,nhdsWithin_mono _ d s,?_⟩
  filter_upwards [a] with i b y n using r (show (i,y) ∈ A ×ˢ S from ⟨b,n⟩)

namespace Converges

theorem fixed (l : Filter I) (h : ContinuousWithinAt F (slab T) z) :
    Converges l T (fun _ => F) F z := h.tendsto.comp joint_snd

theorem const (a : ℝ) :
    Converges l T (fun _ _ => a) (fun _ => a) z := tendsto_const_nhds

variable (a : Converges l T f F z) (b : Converges l T g G z)

include a

theorem point (x : z ∈ slab T) : Tendsto (fun i => f i z) l (𝓝 (F z)) :=
  Tendsto.comp (show Tendsto _ _ _ from a)
    (tendsto_id.prodMk (tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds,Eventually.of_forall fun _ => x⟩))

theorem congr (h : ∀ᶠ p in joint l T z, f p.1 p.2 = g p.1 p.2) (e : F z = G z) :
    Converges l T g G z := by
  rw [Converges,←e]
  exact Tendsto.congr' h a

include b

theorem add : Converges l T (fun i y => f i y + g i y) (fun y => F y+G y) z :=
  Tendsto.add a b
theorem sub : Converges l T (fun i y => f i y - g i y) (fun y => F y-G y) z :=
  Tendsto.sub a b
theorem mul : Converges l T (fun i y => f i y * g i y) (fun y => F y*G y) z :=
  Tendsto.mul a b

end Converges

theorem Converges.total {A : Type*} [Fintype A] {f : A → I → Field} {g : A → Field}
    (a : ∀ i, Converges l T (f i) (g i) z) :
    Converges l T (fun j y => ∑ i, f i j y) (fun y => ∑ i, g i y) z :=
  tendsto_finsetSum _ fun i _ => a i

end Ricci5.Upgrade
