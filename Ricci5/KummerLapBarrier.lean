import Ricci5.FibreDualSmooth
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Strict subharmonicity of a radial exponential on any compact set
away from its center. The coordinate distance is Euclidean, while the
operator uses the given variable metric. -/
noncomputable section
open Matrix Set Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice.Bochner
variable {d : ℕ} {g : CoordinateSpace d → CoordinateMatrix d}
local notation "D" => partialDeriv
local notation "Γ" => christoffel

def radialSq (q x : CoordinateSpace d) : ℝ := ∑ i, (x i - q i)^2

def lapBarrier (q : CoordinateSpace d) (k : ℝ) (x : CoordinateSpace d) :=
  Real.exp (-k * radialSq q x)

private theorem radial_smooth (q : CoordinateSpace d) : ContDiff ℝ 2 (radialSq q) := by
  unfold radialSq
  exact ContDiff.sum (s:=Finset.univ) fun i _ =>
    ((contDiff_apply ℝ ℝ i).sub contDiff_const).pow 2

theorem lapBarrier_smooth (q : CoordinateSpace d) (k : ℝ) :
    ContDiff ℝ 2 (lapBarrier q k) :=
  (contDiff_const.mul (radial_smooth q)).exp

private theorem radial_deriv (q x : CoordinateSpace d) (i : Fin d) :
    D (radialSq q) i x = 2 * (x i - q i) := by
  let f (j : Fin d) (y : CoordinateSpace d) := y j - q j
  have H (j : Fin d) := (hasFDerivAt_apply (𝕜:=ℝ) j x).sub_const (q j)
  have h (j : Fin d) : DifferentiableAt ℝ (f j) x := (H j).differentiableAt
  change D (fun y => ∑ j, f j y ^ 2) i x = _
  simp only [sq]
  rw [partial_sum_at (f:=fun j y => f j y * f j y) (fun j => (h j).mul (h j))]
  have diff (j : Fin d) : D (f j) i x = (Pi.single i 1 : CoordinateSpace d) j := by
    rw [partialDeriv,show f j = (fun y => y j - q j) from rfl,(H j).fderiv]
    rfl
  simp only [partial_mul_at (h _) (h _),diff]
  rw [Finset.sum_eq_single i]
  · simp [f,two_mul]
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

private theorem barrier_deriv (q : CoordinateSpace d) (k : ℝ) (i : Fin d) :
    D (lapBarrier q k) i = fun y => (-2*k * (y i - q i)) * lapBarrier q k y := by
  funext x
  have h := ((radial_smooth q).differentiable (by norm_num) x).hasFDerivAt.const_mul (-k)
  have e := (Real.hasDerivAt_exp _).comp_hasFDerivAt x h
  have r := radial_deriv q x i
  unfold partialDeriv at r
  change fderiv ℝ (Real.exp ∘ fun y => -k * radialSq q y) x (Pi.single i 1) = _
  rw [e.fderiv,lapBarrier]
  simp only [_root_.smul_apply, smul_eq_mul,r]
  ring

private def drift (g : CoordinateSpace d → CoordinateMatrix d) (q x : CoordinateSpace d) :
    ℝ := ∑ i, ∑ j, (g x)⁻¹ i j * ((Pi.single i 1 : CoordinateSpace d) j -
      ∑ l, Γ g x l i j * (x l - q l))

private theorem drift_cont {x : CoordinateSpace d} (q : CoordinateSpace d)
    (h : RegularAt g x) : ContinuousAt (drift g q) x := by
  apply DifferentiableAt.continuousAt (𝕜:=ℝ)
  unfold drift
  apply DifferentiableAt.fun_sum
  intro i _
  apply DifferentiableAt.fun_sum
  intro j _
  apply ((inv_c2 h i j).differentiableAt (by norm_num)).mul
  refine DifferentiableAt.sub (differentiableAt_const _) ?_
  apply DifferentiableAt.fun_sum
  intro l _
  exact (gamma_diff h l i j).mul
    ((hasFDerivAt_apply (𝕜:=ℝ) l x).sub_const (q l)).differentiableAt

private theorem barrier_hess (g : CoordinateSpace d → CoordinateMatrix d)
    (q x : CoordinateSpace d) (k : ℝ) (i j : Fin d) :
    covHess g (lapBarrier q k) x i j = 2*k * lapBarrier q k x *
      (2*k*((x i-q i)*(x j-q j)) -
        ((Pi.single i 1 : CoordinateSpace d) j - ∑ l, Γ g x l i j * (x l-q l))) := by
  have h := ((hasFDerivAt_apply (𝕜:=ℝ) j x).sub_const (q j)).const_mul (-2*k)
  have hc := (lapBarrier_smooth q k).differentiable (by norm_num) x
  have step : D (fun y => -2*k*(y j-q j)) i x = -2*k * (Pi.single i 1 : CoordinateSpace d) j := by
    rw [partialDeriv,h.fderiv]; rfl
  rw [covHess,barrier_deriv,partial_mul_at h.differentiableAt hc,step,barrier_deriv]
  simp only [barrier_deriv]
  have e : ∑ l, Γ g x l i j * (-2*k*(x l-q l)*lapBarrier q k x) =
      -2*k * lapBarrier q k x * ∑ l, Γ g x l i j * (x l-q l) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  ring

private theorem barrier_lap (g : CoordinateSpace d → CoordinateMatrix d)
    (q x : CoordinateSpace d) (k : ℝ) :
    scalarLap g (lapBarrier q k) x = 2*k * lapBarrier q k x *
      (2*k * pair g (fun y => y-q) (fun y => y-q) x - drift g q x) := by
  simp only [scalarLap,barrier_hess,pair,contract,drift,Pi.sub_apply,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem exists_lapBarrier {q : CoordinateSpace d} {K : Set (CoordinateSpace d)}
    (hK : IsCompact K) (hne : q ∉ K) (hreg : ∀ x ∈ K, RegularAt g x) :
    ∃ k : ℝ, 0 < k ∧ ∀ x ∈ K, 0 < scalarLap g (lapBarrier q k) x := by
  let a := pair g (fun y => y-q) (fun y => y-q)
  have pos (x) (hx : x ∈ K) : 0 < a x :=
    sq_pos (hreg x hx) (b:=fun y => y-q)
      (sub_ne_zero.mpr (show x ≠ q by rintro rfl; contradiction))
  have cont : ContinuousOn (fun x => drift g q x / a x) K := by
    intro x hx
    have ca : ContinuousAt a x :=
      (sq_smooth (hreg x hx) (b:=fun y => y-q) (fun i =>
        ((contDiff_apply ℝ ℝ i).sub contDiff_const).contDiffAt)).continuousAt
    exact ((drift_cont q (hreg x hx)).div ca (pos x hx).ne').continuousWithinAt
  obtain ⟨m,hm⟩ := hK.bddAbove_image cont
  let k := max m 0 + 1
  have hk : 0 < k := by unfold k; linarith [le_max_right m (0:ℝ)]
  refine ⟨k,hk,fun x hx => ?_⟩
  have b : drift g q x / a x ≤ m := hm (mem_image_of_mem _ hx)
  have c : drift g q x / a x < 2*k := by unfold k at *; linarith [le_max_left m (0:ℝ)]
  rw [barrier_lap]
  exact mul_pos (mul_pos (by positivity) (Real.exp_pos _))
    (sub_pos.mpr ((div_lt_iff₀ (pos x hx)).mp c))

end Ricci5.LocalMetric.ShiftedSlice.Bochner
