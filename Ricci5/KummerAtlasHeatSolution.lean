import Ricci5.KummerAtlasHeatCancellation

/-! # Global classical solutions for compact systems with normalized scalar principal symbol -/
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

variable [Fintype J] {S : Atlas X J T α} {a b : Frame X J}
  {p : ℝ × X} {u v : Section X J}

structure Solution (S : Atlas X J T α) (f u : Section X J) : Prop where
  zero : ∀ x, u (0,x) = 0
  classical : ∀ a ∈ S.frames, ∀ p ∈ zone T X, p ∈ a.map.source → At T a u p
  equation : ∀ a ∈ S.frames, ∀ p ∈ zone T X, p ∈ a.map.source → a.op T u p = f p

namespace Cover
variable [T2Space X] (c : Cover S B)

theorem solve (e : Coherent S) (k : Fraction α) (t : 0 < T) (b : 0 < B) (l : T ≤ B^2)
    (f : Forcing S u) : ∃ U M, Control T α M U ∧ Solution S u (c.build U) := by
  obtain ⟨_,_,v⟩ := c.solvable k t b l
  obtain ⟨_,s⟩ := c.encoded_source k f
  obtain ⟨U,q,h,_⟩ := v s
  exact ⟨U,_,q,c.initial q,fun _ x _ j r => (c.equation e k t q h x j r).1,
    fun _ x _ j r => (c.equation e k t q h x j r).2⟩

omit [T2Space X] [Fintype J] in
theorem encode_add (u v : Section X J) (i : c.Index) (z : Y) :
    c.encode (u+v) i z = c.encode u i z + c.encode v i z := by
  simp [encode,Frame.view_add,mul_add]

theorem solve_extra (e : Coherent S) (k : Fraction α) (t : 0 < T) (b : 0 < B) (l : T ≤ B^2)
    (f : Forcing S u) (A : (c.Index → Tower) → Section X J)
    {R : (c.Index → Tower) → c.Index → Field} (low : Lower T α R)
    (j : ∀ {M U}, Control T α M U → ∀ i, EqOn (R U i) (c.encode (A U) i) (slab T)) :
    ∃ U M, Control T α M U ∧ Solution S (u + A U) (c.build U) := by
  obtain ⟨_,_,v⟩ := (c.frozen k b).inverse k t.le b l ((c.lower k t).add low)
  obtain ⟨_,s⟩ := c.encoded_source k f
  obtain ⟨U,q,h,_⟩ := v s
  have a : Satisfies T c.operator (localize T (c.encode (u+A U))) U := by
    intro i z x
    rw [h i z x]
    simp only [operator,localize,ext_eq _ x,Pi.add_apply,c.encode_add,j q i x]
    ring
  exact ⟨U,_,q,c.initial q,fun _ x _ r m => (c.equation e k t q a x r m).1,
    fun _ x _ r m => (c.equation e k t q a x r m).2⟩

end Cover

theorem compact [T2Space X] [CompactSpace X] (e : Coherent S) (k : Fraction α) (t : 0 < T)
    (f : Cover.Forcing S u) : ∃ v, Solution S u v := by
  have p : 0 < T+1 := by positivity
  obtain ⟨c⟩ := cover S k p
  obtain ⟨U,_,_,a⟩ := c.solve e k t p (by nlinarith) f
  exact ⟨_,a⟩

end Ricci5.AtlasHeat
