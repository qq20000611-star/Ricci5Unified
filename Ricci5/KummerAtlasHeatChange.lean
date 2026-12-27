import Ricci5.KummerAtlasHeatAlgebra

/-! # One fixed spatial change of variables with parabolic time unchanged -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.AtlasHeat

open Kummer.AxisHeat Parametrix
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

def change (g : E → E) (z : Y) : Y := (z.1,g z.2)

theorem change_near {g : E → E} {L : ℝ} (n : 1 ≤ L)
    (q : dist (g y.2) (g z.2) ≤ L * dist y.2 z.2)
    (u : Near z y t) : Near (change g z) (change g y) (L*t) := by
  have p : 0 ≤ L := zero_le_one.trans n
  simp only [dist_eq_norm] at q
  exact ⟨q.trans (mul_le_mul_of_nonneg_left u.space p),
    u.time.trans (pow_le_pow_left₀ u.nn (le_mul_of_one_le_left u.nn n) _)⟩

theorem Local.comp {g : E → E} (a : Local T α F (change g z))
    (h : ContDiffAt ℝ 1 g z.2) : Local T α (fun y => F (change g y)) z := by
  obtain ⟨C,D,d,u⟩ := h.exists_lipschitzOnWith
  obtain ⟨S,l,M,p,v,o⟩ := a
  have c : ContinuousAt (change g) z :=
    continuousAt_fst.prodMk_nhds (h.continuousAt.comp continuousAt_snd)
  have e : ∀ᶠ y in 𝓝[slab T] z, change g y ∈ S :=
    c.continuousWithinAt.tendsto_nhdsWithin (fun _ w => w) l
  have b : ∀ᶠ y in 𝓝[slab T] z, y.2 ∈ D :=
    mem_nhdsWithin_of_mem_nhds (continuousAt_snd d)
  let L : ℝ := max 1 C
  have g1 : 1 ≤ L := le_max_left _ _
  have f : 0 < L := zero_lt_one.trans_le g1
  refine Local.of_bounds (M:=M) (N:=M*L^α) (fun _ y => v _ y.1) ?_ (e.and b)
  intro x m y n r w a
  have i := change_near (g:=g) g1 ((u.dist_le_mul _ n.2 _ m.2).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)) a
  exact (o m.1 n.1 (mul_pos f w) i).trans_eq (by rw [Real.mul_rpow f.le w.le,mul_assoc])

theorem uniform_bound {X : Type*} [TopologicalSpace X] {S : Set X}
    (h : IsCompact S) {P : ℝ → X → Prop}
    (mono : ∀ {a b x}, a ≤ b → P a x → P b x)
    (l : ∀ x ∈ S, ∃ a : ℝ, ∀ᶠ y in 𝓝[S] x, P a y) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ x ∈ S, P a x := by
  refine h.induction_on (p:=fun s => ∃ a : ℝ, 0 ≤ a ∧ ∀ x ∈ s, P a x)
    ⟨0,le_rfl,by simp⟩ ?_ ?_ ?_
  · rintro U V i ⟨a,p,u⟩
    exact ⟨a,p,fun x w => u x (i w)⟩
  · rintro U V ⟨a,p,u⟩ ⟨b,q,v⟩
    exact ⟨max a b,p.trans (le_max_left _ _),fun x w =>
      w.elim (fun y => mono (le_max_left _ _) (u x y))
        (fun y => mono (le_max_right _ _) (v x y))⟩
  intro x k
  obtain ⟨a,e⟩ := l x k
  exact ⟨_,e,max a 0,le_max_right _ _,fun _ y => mono (le_max_left _ _) y⟩

end Ricci5.AtlasHeat
