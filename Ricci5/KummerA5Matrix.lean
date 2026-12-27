import Ricci5.KummerA5Frequencies
import Ricci5.KummerA5Residual

/-! # The vector inverse has the same operator norm, with the prescribed scaled coefficient orders -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {b : Pattern} {ι : Type} {P : Coefficients ι} {L : ℝ}

def Coefficients.Windows (P : Coefficients ι) (p : Params) (b : Pattern) (L : ℝ) :=
  ∀ c, b.atEvent c → ∀ ⦃u⦄, Centre p c u →
    Source (Qbox p.κ) (scaled u (p.ρ c u) (P.defect p)) p.α 0 1 (L*p.ρ c u^2) ∧
    Source (Qbox p.κ) (scaled u (p.ρ c u) P.B) p.α 0 1 (L*p.ρ c u) ∧
    ∀ i j, Source (Qbox p.κ) (scaled u (p.ρ c u) (P.C i j)) p.α 0 1 L

theorem Coefficients.local_iff (h : Fits p) : P.Local p b L ↔ P.Windows p b L := by
  constructor
  · intro a c v u m
    have f := a c v m
    rw [←window_image m h] at f
    refine ⟨?_,?_,fun i j => ?_⟩
    · simpa only [Real.rpow_two] using (source_coordinates m.pos).mp f.top
    · simpa only [Real.rpow_one] using (source_coordinates m.pos).mp f.drift
    simpa only [Real.rpow_zero,mul_one] using (source_coordinates m.pos).mp (f.reaction i j)
  intro a c v u m
  rw [←window_image m h]
  obtain ⟨i,k,l⟩ := a c v m
  refine ⟨(source_coordinates m.pos).mpr ?_,(source_coordinates m.pos).mpr ?_,
    fun x y => (source_coordinates m.pos).mpr ?_⟩
  · simpa only [Real.rpow_two] using i
  · simpa only [Real.rpow_one] using k
  simpa only [Real.rpow_zero,mul_one] using l x y

variable [Fintype ι]

theorem Jvec_norm_eq (p : Params) (b : Pattern) (ι : Type) [Fintype ι] [Nonempty ι] :
    ‖Jvec p b ι‖ = ‖J p b‖ := by
  apply le_antisymm (Jvec_norm p b ι)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  let F : Forcing p b ι := fun _ => v
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h : ‖F‖ ≤ ‖v‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => le_rfl
  exact (norm_le_pi_norm (Jvec p b ι F) i).trans
    (((Jvec p b ι).le_opNorm F).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _)))

theorem Jvec_iff (F : Forcing p b ι) (e : Solution p b ι) :
    e = Jvec p b ι F ↔ ∀ i, Initial p b (fields e i) ∧
      EqOn (heat p (fields e i)) (values F i) p.strip := by
  rw [funext_iff]
  exact forall_congr' fun i => J_iff (F i) (e i)

end Ricci5.Kummer.Terminal
