import Ricci5.KummerCutRegular
import Ricci5.FibreRoughBochner
import Ricci5.KummerRoughFlat

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! In a flat window the Bochner identity reduces directly to a sum
of squares of partial derivatives. No smoothness beyond C² is needed. -/
noncomputable section
open Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry
open EHMaximum.RealChart Concentration.Physical.CutMetric FlatCone
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice

private theorem lap_constant {f : R → ℝ} {x : R} {L : ℝ}
    (h : ∀ᶠ z in 𝓝 x, f z = L) :
    Bochner.scalarLap (flatMetric 1) f x = 0 := by
  have eq : f =ᶠ[𝓝 x] fun _ => L := h
  have der (i : Fin 4) : partialDeriv f i =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [eq.fderiv (𝕜:=ℝ)] with z hz
    simp [partialDeriv,hz]
  have sec (i k : Fin 4) : partialDeriv (partialDeriv f k) i x = 0 := by
    simp [partialDeriv,(der k).fderiv_eq]
  simp [Bochner.scalarLap,Bochner.covHess,flat_connection,sec]

private theorem grad_zero {b : R → R} {x : R} {L : ℝ} (reg : ContDiffAt ℝ 2 b x)
    (eq : roughOne (flatMetric 1) b x = 0)
    (h : ∀ᶠ z in 𝓝 x, Bochner.pair (flatMetric 1) b b z = L) (j : Fin 4) :
    fderiv ℝ (fun z => b z j) x = 0 := by
  have lap := lap_constant h
  rw [Bochner.bochner_eq (regular_flat x) (contDiffAt_pi.mp reg),eq,
    Bochner.contract_dot,zero_dotProduct,zero_add,flat_inverse one_pos,
    inv_one,one_smul] at lap
  have sq := (mul_eq_zero.mp lap).resolve_left (by norm_num)
  have sum : ∑ i, ∑ k, (partialDeriv (fun z => b z k) i x)^2 = 0 := by
    simpa [Bochner.gradSquare,Bochner.contract,Matrix.one_apply,flat_grad,pow_two] using sq
  have row := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg (fun k _ => sq_nonneg _))).mp sum
  have zero (i : Fin 4) : partialDeriv (fun z => b z j) i x = 0 :=
    sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).mp
      (row i (Finset.mem_univ _)) j (Finset.mem_univ _))
  ext v
  have decomp : v = ∑ i, v i • (Pi.single i 1 : R) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  unfold partialDeriv at zero
  rw [decomp,map_sum]
  simp [zero]

theorem flat_parallel {b : R → R} {x : R} {L : ℝ}
    (h : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 b z ∧ roughOne (flatMetric 1) b z = 0 ∧
      Bochner.pair (flatMetric 1) b b z = L) :
    ∀ᶠ z in 𝓝 x, b z = b x := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [ball_mem_nhds x hr] with z hz
  funext j
  have bd (y : R) (hy : y ∈ ball x r) : ‖fderiv ℝ (fun t => b t j) y‖ ≤ 0 := by
    have germ : ∀ᶠ t in 𝓝 y, Bochner.pair (flatMetric 1) b b t = L :=
      by filter_upwards [isOpen_ball.mem_nhds hy] with t ht; exact (sub ht).2.2
    rw [grad_zero (sub hy).1 (sub hy).2.1 germ j,norm_zero]
  have H := (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le
    (fun _ ht => (contDiffAt_pi.mp (sub ht).1 j).differentiableAt (by norm_num))
    bd (mem_ball_self hr) hz
  simpa [sub_eq_zero] using H

end Ricci5.Kummer.RealGeometry
