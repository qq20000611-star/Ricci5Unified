import Ricci5.KummerLoopBrowder

/-! # Simultaneous affine equations without a continuous choice of solutions -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Loop

open Coupling
variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [T2Space X] {K : Set X}

def Blends (f : K → ℝ) :=
  ∀ y z w : K, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
    (w:X) = a • (y:X) + b • (z:X) → f w = a * f y + b * f z

structure Test (K : Set X) where
  f : K → K → ℝ
  frozen : ∀ y, Continuous (fun x => f x y)
  diagonal : Continuous (fun x => f x x)
  affine : ∀ x, Blends (f x)

def Detects (P : K → K → Prop) :=
  ∀ x : K, ¬P x x → ∃ g : Test K, 0 < g.f x x ∧ ∀ y z, P y z → g.f y z = 0

variable {P Q : K → K → Prop}

theorem Detects.fixed (d : Detects P) (kc : IsCompact K) (cv : Convex ℝ K) (ne : K.Nonempty)
    (solve : ∀ x, ∃ y, P x y) : ∃ x, P x x := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp kc
  by_contra! no
  choose f h k using fun x => d x (no x)
  let r (j : K) := (f j).f j j / 2
  have a (j : K) : 0 < r j := half_pos (h j)
  let V (j : K) := {x : K | r j < (f j).f x x}
  have t (j : K) : IsOpen (V j) := isOpen_lt continuous_const (f j).diagonal
  have c : (univ : Set K) ⊆ ⋃ j, V j := fun x _ => mem_iUnion.mpr ⟨x,half_lt_self (h x)⟩
  obtain ⟨S,m⟩ := isCompact_univ.elim_finite_subcover V t c
  let U (y : K) := ⋂ j ∈ S, {x : K | (f j).f x y < r j}
  have o (y : K) : IsOpen (U y) := isOpen_biInter_finset fun j _ =>
    isOpen_lt ((f j).frozen y) continuous_const
  have b (x : K) : ∃ y, x ∈ U y := by
    obtain ⟨y,g⟩ := solve x
    exact ⟨y,mem_iInter₂.mpr fun j _ => (k j _ _ g).trans_lt (a j)⟩
  have w (x : K) : Convex ℝ (Subtype.val '' {y : K | x ∈ U y}) := by
    rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ u v i j l
    let q : K := ⟨_,cv y.property z.property i j l⟩
    refine ⟨q,mem_iInter₂.mpr fun s ms => ?_,rfl⟩
    change (f s).f x q < r s
    rw [(f s).affine x y z q u v i j l rfl]
    have hy' : (f s).f x y < r s := mem_iInter₂.mp (show x ∈ U y from hy) s ms
    have hz' : (f s).f x z < r s := mem_iInter₂.mp (show x ∈ U z from hz) s ms
    exact (convex_Iio (r s) : Convex ℝ _) hy' hz' i j l
  obtain ⟨x,e⟩ := diagonal kc cv ne U o b w
  obtain ⟨j,n,p⟩ := mem_iUnion₂.mp (m (mem_univ x))
  exact (not_lt.mpr (le_of_lt (show r j < (f j).f x x from p))) (mem_iInter₂.mp e j n)

end Ricci5.Loop
