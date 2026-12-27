import Ricci5.KummerChartCompactness
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Directional slots and contractions in a local trivialization -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

abbrev Lin (V E : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] := V →L[ℝ] E
abbrev Dual (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := Lin V ℝ
abbrev Bi (V E : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] := Lin V (Lin V E)
abbrev Tri (V E : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] := Lin V (Bi V E)
abbrev Quad (V E : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] := Lin V (Tri V E)
abbrev Form (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := Bi V ℝ
abbrev Sharp (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := Lin (Dual V) V

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def bundle (f : V → E) (ha : ∀ x y, f (x+y) = f x + f y)
    (hs : ∀ (r : ℝ) x, f (r • x) = r • f x) : Lin V E :=
  LinearMap.toContinuousLinearMap
    ({ toFun := f, map_add' := ha, map_smul' := hs } : V →ₗ[ℝ] E)

@[simp] theorem bundle_apply (f : V → E) (ha hs) (x : V) : bundle f ha hs x = f x := rfl

macro "slots" : tactic => `(tactic|
  (intros
   repeat (apply ContinuousLinearMap.ext; intro)
   try simp only [bundle_apply,map_add,map_sub,map_neg,map_smul,smul_apply,add_apply,sub_apply,neg_apply]
   all_goals first | ((try simp only [smul_eq_mul]); ring1) | module))

macro "slot " x:ident " => " e:term : term =>
  `(bundle (fun $x => $e) (by slots) (by slots))

/-- A finite resolution of the identity. Independence is unnecessary,
    so this also works with redundant frames. -/
structure Frame (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (ι : Type*) [Fintype ι] where
  e : ι → V
  l : ι → Dual V
  expand : ∀ x, ∑ i, l i x • e i = x

omit [FiniteDimensional ℝ V] in
theorem expand_dual {ι : Type*} [Fintype ι] (b : Frame V ι) (f : Dual V) :
    ∑ i, f (b.e i) • b.l i = f := by
  ext x
  have h := congrArg f (b.expand x)
  simpa only [sum_apply,smul_apply,map_sum,map_smul,
    smul_eq_mul,mul_comm] using h

namespace Frame
variable {ι ι' : Type*} [Fintype ι] [Fintype ι'] (b : Frame V ι)

def tr (A : Lin V V) : ℝ := ∑ i, b.l i (A (b.e i))

def trace (d : Sharp V) (A : Bi V E) : E := ∑ i, A (b.e i) (d (b.l i))

omit [FiniteDimensional ℝ V] in
theorem tr_independent (c : Frame V ι') (A : Lin V V) : b.tr A = c.tr A := by
  classical
  unfold tr
  calc
    _ = ∑ i, b.l i (A (∑ j, c.l j (b.e i) • c.e j)) := by simp only [c.expand]
    _ = ∑ j, (∑ i, c.l j (b.e i) • b.l i) (A (c.e j)) := by
      simp only [map_sum,map_smul,sum_apply,smul_apply]
      exact Finset.sum_comm
    _ = _ := by simp only [expand_dual]

omit [FiniteDimensional ℝ V] in
theorem independent (c : Frame V ι') (d : Sharp V) (A : Bi V E) :
    b.trace d A = c.trace d A := by
  classical
  unfold trace
  calc
    _ = ∑ i, A (∑ j, c.l j (b.e i) • c.e j) (d (b.l i)) := by simp only [c.expand]
    _ = ∑ j, A (c.e j) (d (∑ i, c.l j (b.e i) • b.l i)) := by
      simp only [map_sum,map_smul,sum_apply,smul_apply]
      exact Finset.sum_comm
    _ = _ := by simp only [expand_dual]

end Frame

end Ricci5.Kummer.Residual
