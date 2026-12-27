import Ricci5.KummerAtlasHeatInverse

/-! # The parabolic maximum principle for a pointwise positive symbol -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Upgrade

open Kummer.AxisHeat Parametrix AtlasHeat
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J} {f : E → ℝ}

theorem line_dx (h : DifferentiableAt ℝ f (x+s • e i)) :
    HasDerivAt (fun r : ℝ => f (x+r • e i)) (dx i f (x+s • e i)) s :=
  h.hasFDerivAt.comp_hasDerivAt s (by
    simpa only [one_smul] using! ((hasDerivAt_id' s).smul_const (e i)).const_add x)

theorem diagonal (h : ∀ y, ContDiffAt ℝ 2 f y) (m : ∀ y, f y ≤ f x) (i : Ix) :
    dx i (dx i f) x ≤ 0 := by
  apply maximum_second (f:=fun s => f (x+s • e i)) (g:=fun s => dx i f (x+s • e i))
  · intro s; simpa using m (x+s • e i)
  · intro s; exact line_dx ((h _).differentiableAt (by simp))
  simpa only [zero_smul,add_zero] using!
    line_dx (s:=0) (x:=x) (i:=i) (dx_diff (h _) i)

def pos (q : Coeff J) (z : Y) := Positive (Kummer.AxisChart.mat q.A z)

theorem trace_nonpos (h : ∀ y, ContDiffAt ℝ 2 f y) (m : ∀ y, f y ≤ f z.2)
    (d : pos q z) :
    ∑ i, ∑ j, q.A i j z * dx i (dx j f) z.2 ≤ 0 := by
  obtain ⟨L,u⟩ := normalize d
  let g : E → ℝ := f ∘ L.symm
  have b (y) : ContDiffAt ℝ 2 g y := (h _).comp _ L.symm.contDiff.contDiffAt
  have a : ∀ y, g y ≤ g (L z.2) := by
    intro y; simp only [g,Function.comp_apply,L.symm_apply_apply]; exact m _
  have eq : f = g ∘ L := by funext x; simp [g]
  rw [eq]
  simp only [dx_twice_linear L (b (L z.2)),Finset.mul_sum]
  rw [swap_four]
  apply Finset.sum_nonpos
  intro i _
  have r (j : Ix) :
      ∑ k, ∑ l, q.A k l z * (dx i (dx j g) (L z.2) * L (e k) i * L (e l) j) =
        dx i (dx j g) (L z.2) * (if i=j then 1 else 0) := by
    rw [←u i j]
    simp only [Kummer.AxisChart.mat_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [r,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  exact diagonal b a i

theorem maximum (a : z ∈ slab T) (l : 0 < z.1) (d : pos q z)
    (h : ∀ y ∈ slab T, Smooth T F y) (m : ∀ y ∈ slab T, F y ≤ F z) :
    0 ≤ q.principal T F z := by
  have t : 0 ≤ rate T F z :=
    maximum_time (f:=fun t => F (t,z.2)) l a.2 (fun s p => m (s,z.2) p) (h _ a).time.hasDerivWithinAt
  have b (x) : ContDiffAt ℝ 2 (slice F z.1) x := (h (z.1,x) a).space
  exact sub_nonneg.mpr ((trace_nonpos b (fun y => m (z.1,y) a) d).trans t)

end Ricci5.Upgrade
