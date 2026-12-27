import Ricci5.KummerB3Windows

/-! # From the scaled projection estimate to the global Hölder bound -/
noncomputable section
open Set Real
namespace Ricci5.Kummer.Projection

theorem ParBound.shrink {x : Axial} {r s α K L : ℝ} {f : Axial → ℝ}
    (h : ParBound (back x r) r α f K) (hs : 0 < s) (le : s ≤ r)
    (ha : 0 ≤ α) (hk : 0 ≤ K) (kl : K ≤ L) : ParBound (back x s) s α f L := by
  have sub : back x s ⊆ back x r := fun _ hy => ⟨hy.1,hy.2.trans le⟩
  refine ⟨fun _ hy => (h.value _ (sub hy)).trans kl,?_⟩
  intro y hy z hz
  have nn := pd_nn y z
  have hr := hs.trans_le le
  apply (h.osc _ (sub hy) _ (sub hz)).trans
  exact mul_le_mul kl (Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_left nn hs le) ha) (by positivity) (hk.trans kl)

theorem Terminal.away (t : Terminal) {d E : ℝ} (hd : 0 < d) :
    ∃ B ≥ 0, ∀ w : Scales, d ≤ w.a → w.ε ≤ E → w.A = w.a^t.p/w.L^2 → w.rhs ≤ B := by
  let D := max 1 (max E d⁻¹)
  have hD : 1 ≤ D := le_max_left _ _
  have hE : E ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hi : d⁻¹ ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  let q : Terminal := { t with C := D, unit := hD }
  have hc := q.coeff_pos
  refine ⟨q.coeff*(1+|log d|),by positivity,?_⟩
  intro w d₁ d₂ d₃
  have h : q.At w 1 := by
    refine ⟨one_pos,le_rfl,?_,?_,?_,d₂.trans hE,d₃⟩
    · rw [Real.one_rpow]
      exact (inv_le_iff_one_le_mul₀ w.pos).mp
        ((show w.a⁻¹ ≤ d⁻¹ by simpa using one_div_le_one_div_of_le hd d₁).trans hi)
    · rw [Real.one_rpow,mul_one]
      exact w.small_a.trans hD
    · rw [one_pow]
      exact (inv_le_iff_one_le_mul₀ w.Lpos).mp
        ((show w.L⁻¹ ≤ d⁻¹ by simpa using one_div_le_one_div_of_le hd (d₁.trans w.slow)).trans hi)
  apply (q.coarse h).trans
  rw [Real.one_rpow,one_pow,mul_one]
  apply mul_le_mul_of_nonneg_left _ hc.le
  rw [abs_of_nonpos (log_nonpos w.pos.le w.small_a),
    abs_of_nonpos (log_nonpos hd.le (d₁.trans w.small_a))]
  exact add_le_add le_rfl (neg_le_neg (log_le_log hd d₁))

end Ricci5.Kummer.Projection
open Matrix
namespace Ricci5.Kummer.Projection.Tensor
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms
open Ricci5.PeriodMoments.PeriodForm

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Ricci5.LocalMetric Ricci5.PeriodMoments.Harmonic
open scoped Matrix.Norms.Operator

open Graph
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [TopologicalSpace X]

variable {Ω : Type*} {a : Central Ω X} {i : ι} {β : κ → ℝ}
  {p : Axial → Matrix ι κ ℝ} {z : Ω → Axial} {c d : Ω → ℝ}
  {u : Ω → X → Point} {Z : Ω → X → Test}

variable {g l : Axial → ℝ} {r : Axial → ℝ → ℝ} {b : Strip a H p z i β c d u Z}
  {w : Axial → Scales} {α R T K : ℝ} {S : Set Axial}
variable [CompactSpace X] [OpensMeasurableSpace X] [CompleteSpace H]

theorem Records.global (q : Records b g l r) (t : Terminal)
    (cover : Covers a z S w R t.α) (hR : 0 < R)
    (hp : MatBig a.z 1 (fun n => p (z n)))
    (low : SmallData a.domain (fun y => u y.1 y.2))
    (hv : MatBig a.z a.rate (fun n => velocity p (z n)))
    (time : ∀ x ∈ S, x.2 < T)
    {r₀ d₀ E : ℝ} (hr : 0 < r₀) (hd : 0 < d₀)
    (near : ∀ x ∈ S, radius T x ≤ 2*r₀ → t.At (w x) (radius T x))
    (away : ∀ x ∈ S, r₀ ≤ radius T x → d₀ ≤ (w x).a ∧
      (w x).ε ≤ E ∧ (w x).A = (w x).a^t.p/(w x).L^2) :
    ∃ B ≥ 0,
      ParBound (insert (0,T) S) 1 t.α (Terminal.extend T (defect p i β g l r)) B := by
  obtain ⟨K,k,h⟩ := q.local_bounds cover hp low hv
  have nk := zero_le_one.trans k
  obtain ⟨B,hB,ub⟩ := t.away (E := E) hd
  apply t.global (w := w) hR nk (mul_pos hR hd) (mul_nonneg nk hB) hr time
  · exact fun x hx a => ⟨time x hx,near x hx a,h x hx⟩
  intro x hx a
  obtain ⟨d₁,d₂,d₃⟩ := away x hx a
  exact (h x hx).shrink (mul_pos hR hd) (mul_le_mul_of_nonneg_left d₁ hR.le)
    t.holder.le (mul_nonneg nk (w x).rhs_nn)
    (mul_le_mul_of_nonneg_left (ub _ d₁ d₂ d₃) nk)

end Ricci5.Kummer.Projection.Tensor
