import Ricci5.KummerParametrixMaximum

/-! # Full-slab uniqueness for the zero-initial Euclidean solution and all its jets -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Parametrix

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word}

structure Heat (T : ℝ) (V : Tower) (F : Field) : Prop extends Solves T V F where
  cont : ContinuousOn (V []) (slab T)
  bound : ∃ M, Bdd (slab T) (V []) M

namespace Heat

theorem rough (g : Rough T α M F) (d : 0 < B) (h : T ≤ B^2) :
    Heat T (roughJet B F) F :=
  ⟨g.solves d h,par_continuous (g.heat d h) le_rfl,_,(g.all_bounds d).sup [] (by simp)⟩

theorem sub (f : Heat T V F) (g : Heat T W G) : Heat T (V-W) (F-G) := by
  obtain ⟨_,v⟩ := f.bound
  obtain ⟨_,w⟩ := g.bound
  refine ⟨⟨f.derivatives.sub g.derivatives,?_,?_⟩,f.cont.sub g.cont,_,v.sub w⟩
  · intro x
    simp [f.initial x,g.initial x]
  intro z x
  rw [P_sub,Pi.sub_apply,f.equation x,g.equation x]
  rfl

theorem add (f : Heat T V F) (g : Heat T W G) : Heat T (V+W) (F+G) := by
  obtain ⟨_,v⟩ := f.bound
  obtain ⟨_,w⟩ := g.bound
  refine ⟨⟨f.derivatives.add g.derivatives,?_,?_⟩,f.cont.add g.cont,_,v.add w⟩
  · intro x
    simp [f.initial x,g.initial x]
  intro z x
  rw [P_add,Pi.add_apply,f.equation x,g.equation x]
  rfl

theorem upper (f : Heat T V F) (n : 0 ≤ K) (h : ∀ z ∈ slab T, F z ≤ K)
    (x : z ∈ slab T) : V [] z ≤ K*z.1 := by
  obtain ⟨_,q⟩ := f.bound
  exact maximum f.derivatives f.cont q f.initial n (fun y i => (f.equation i).trans_le (h _ i)) x

theorem compare (f : Heat T V F) (g : Heat T W G) (n : 0 ≤ K)
    (h : Bdd (slab T) (F-G) K) (x : z ∈ slab T) :
    |V [] z - W [] z| ≤ K*z.1 := by
  apply abs_sub_le_iff.mpr
  refine ⟨(f.sub g).upper n (fun _ i => (le_abs_self _).trans (h _ i)) x,
    (g.sub f).upper n (fun y i => ?_) x⟩
  rw [Pi.sub_apply]
  exact (le_abs_self _).trans ((abs_sub_comm _ _).trans_le (h y i))

theorem first (f : Heat T V F) (g : Heat T W G)
    (l : degree w + 1 ≤ 2) (e : EqOn (V w) (W w) (slab T)) (i : Ix) :
    EqOn (V (some i :: w)) (W (some i :: w)) (slab T) := by
  intro z x
  have d := f.derivatives.space w l i _ x z.2
  have h := g.derivatives.space w l i _ x z.2
  exact d.unique (h.congr_of_eventuallyEq (Eventually.of_forall fun y =>
    e (show (z.1,z.2+y • Kummer.AxisHeat.e i) ∈ slab T from x)))

theorem unique (f : Heat T V F) (g : Heat T W G) (p : EqOn F G (slab T))
    (w : Word) (l : degree w ≤ 2) : EqOn (V w) (W w) (slab T) := by
  have e : EqOn (V []) (W []) (slab T) := by
    intro z x
    have k := f.compare g le_rfl (fun y a => by simp [p a]) x
    rw [zero_mul] at k
    exact sub_eq_zero.mp (abs_nonpos_iff.mp k)
  have m (i : Ix) := f.first g (by decide) e i
  cases w with
  | nil => exact e
  | cons i w =>
    cases i with
    | none =>
      simp only [degree_cons,cost] at l
      obtain rfl := word_zero (show degree w = 0 by omega)
      intro z x
      have q := (f.equation x).trans ((p x).trans (g.equation x).symm)
      have s : ∑ i, V (second i) z = ∑ i, W (second i) z :=
        Finset.sum_congr rfl fun i _ => f.first g (by simp [cost]) (m i) i x
      rw [P,P,s] at q
      change V dt z = W dt z
      linarith only [q]
    | some i =>
      simp only [degree_cons,cost] at l
      rcases short (show degree w ≤ 1 by omega) with rfl|⟨j,rfl⟩
      · exact m i
      exact f.first g (by simp [cost]) (m j) i

end Heat

end Ricci5.Parametrix
