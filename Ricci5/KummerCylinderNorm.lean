import Ricci5.KummerCylinderFreeze

/-! # Bounds for top-order errors and strict convergence of the lower-order terms -/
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

structure Holder (D : Set Y) (α : ℝ) (F : Field) (M : ℝ) : Prop where
  sup : Bdd D F M
  osc : Osc D F α M

def Shrinks (l : Filter I) (α : ℝ) (f : I → Field) (D : Set Y) :=
  ∀ ε > 0, ∀ᶠ n in l, Holder D α (f n) ε

def StrongDecay (l : Filter I) (T α : ℝ) (f : I → Field) (z : Y) :=
  ∃ D ∈ 𝓝[slab T] z, Shrinks l α f D

theorem Holder.mono (h : Holder D α F M) (b : M ≤ N) : Holder D α F N :=
  ⟨h.sup.mono b,h.osc.mono b⟩

theorem Holder.restrict (h : Holder D α F M) {S : Set Y} (j : S ⊆ D) : Holder S α F M :=
  ⟨h.sup.restrict j,h.osc.restrict j⟩

theorem Holder.add (a : Holder D α F M) (b : Holder D α G N) : Holder D α (F+G) (M+N) :=
  ⟨a.sup.add b.sup,a.osc.add b.osc⟩

theorem Holder.sub (a : Holder D α F M) (b : Holder D α G N) : Holder D α (F-G) (M+N) :=
  ⟨a.sup.sub b.sup,a.osc.sub b.osc⟩

theorem Shrinks.restrict (p : Shrinks l α f D) {S : Set Y} (a : S ⊆ D) : Shrinks l α f S :=
  fun ε e => (p ε e).mono fun _ q => q.restrict a

theorem StrongDecay.decays (u : StrongDecay l T α f z) : Decays l T α f z := by
  obtain ⟨D,d,b⟩ := u
  exact ⟨⟨_,d,fun _ e => (b _ e).mono fun _ h => h.sup⟩,
    fun _ e => ⟨_,d,(b _ e).mono fun _ h => h.osc⟩⟩

theorem Shrinks.sub (u : Shrinks l α f D) (v : Shrinks l α g D) :
    Shrinks l α (fun n => f n-g n) D := by
  intro ε e
  filter_upwards [u _ (half_pos e),v _ (half_pos e)] with n a b
  exact (a.sub b).mono (add_halves _).le

theorem Shrinks.add (u : Shrinks l α f D) (v : Shrinks l α g D) :
    Shrinks l α (fun n => f n+g n) D := by
  intro ε e
  filter_upwards [u _ (half_pos e),v _ (half_pos e)] with n a b
  exact (a.add b).mono (add_halves _).le

theorem Shrinks.total {J : Type*} [Fintype J] {u : J → I → Field}
    (p : ∀ j, Shrinks l α (u j) D) :
    Shrinks l α (fun n => ∑ j, u j n) D := by
  classical
  suffices ∀ s : Finset J, Shrinks l α (fun n => ∑ j ∈ s, u j n) D from this _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine fun ε e => Eventually.of_forall fun _ => ⟨fun _ _ => ?_,fun _ _ _ _ _ _ _ => ?_⟩
    · simpa using e.le
    simp only [Pi.zero_apply,sub_zero,abs_zero]
    positivity
  | insert i s h ih =>
    simp only [Finset.sum_insert h]
    exact (p i).add ih

end Ricci5.Cylinder
