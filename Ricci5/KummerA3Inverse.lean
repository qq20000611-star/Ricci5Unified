import Ricci5.KummerA3Coercivity
import Ricci5.KummerA3Absorption

/-! # A3. The conditional projected heat inverse on moving cap domains -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap

open MeasureTheory
variable {A P X Y Z : ℕ → Type*} {s : Scales A} {a : Sites s P}
  [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)]
  [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)]
  [∀ n, NormedAddCommGroup (Z n)] [∀ n, NormedSpace ℝ (Z n)]
  {p : ∀ n, Problem (X n) (Y n) (Z n)} {K α : ℝ}
variable {ι H U E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace U] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {m : ∀ n, Material (p n) ι H}

/-- Smooth material tests on the fixed truncation, with the support
    and shell bounds read in an axial a-box. The norm of M is that
    from the scaled multiplier norm to the compatible source space. -/
structure Truncation (s : Scales A) (m : ∀ n, Material (p n) ι H)
    (U E : Type*) [MeasurableSpace U] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (α K : ℝ) (n : ℕ) where
  boxes : Boxes (m n) U E α s.σ K (s.geo n)
  centers : ∀ b ∈ boxes.charts, ∃ x, b.a = s.a n x ∧ b.L = s.L n x ∧
    b.R = s.I n x ∧ b.A = s.A n x
  modes : ‖(p n).M‖ ≤ K
  lower : Lower (p n) α

variable [∀ n, Nonempty (A n)]
theorem Truncation.multiplier {n : ℕ} (q : Truncation s m U E α K n)
    (hk : 0 ≤ K) (f w v) (sol : (p n).Solution f w v) :
    ‖v‖ ≤ constant K s.σ * (‖f‖ + s.ε n * ‖w‖) := by
  refine q.boxes.estimate ?_ s.range.1 hk (s.nn n) sol
  intro r hr
  obtain ⟨x,h₁,h₂,h₃,_⟩ := q.centers r hr
  rw [h₁,h₂,h₃]
  exact s.point n x

/-- A3. The spaces X and Y are the zero-trace domain and compatible
    data space on each strip. In particular the conclusion applies
    to compatible data supported off the lateral boundary. The
    unprojected equivalences can have unbounded inverse norms. -/
theorem projected_moving_cap_inverse
    [∀ n, CompleteSpace (X n)] [∀ n, CompleteSpace (Z n)]
    (hal : α ∈ Ioo (0:ℝ) 1) (hk : 0 < K)
    (q : ∀ n, Truncation s m U E α K n)
    (u : Cylinders a p K) (geometry : u.Geometry) :
    Tendsto s.ε atTop (𝓝 0) ∧ ∃ C : ℝ, 0 < C ∧ ∃ n₀, ∀ n ≥ n₀,
      Inverse (m n) C (constant K s.σ) (s.ε n) := by
  obtain ⟨C,pos,coer⟩ := u.coercive hk geometry
  let D := constant K s.σ
  have hp : 0 < loss C K D := loss_pos pos hk.le (constant_nn hk.le s.range.1)
  have lim : Tendsto (fun n => loss C K D * s.ε n) atTop (𝓝 0) := by
    simpa using! s.small.const_mul (loss C K D)
  refine ⟨s.small,2 * loss C K D,by positivity,eventually_atTop.mp ?_⟩
  filter_upwards [coer,lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn he
  refine inverse_of_estimate _ ((q n).lower.compact hal) ?_ ((q n).multiplier hk.le)
  exact fun f w v sol => Problem.absorb pos hk.le (s.nn n) (le_of_lt he) hn (q n).modes
    sol ((q n).multiplier hk.le f w v sol)
end Ricci5.Kummer.MovingCap
