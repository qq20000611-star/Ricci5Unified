import Ricci5.KummerA5Rough

/-! # A5 for L¹ data, independent of any global Hölder estimate -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {u : Point} {c ε M r : ℝ} {f : Fn}

theorem flow_initial (p : Params) (f : Fn) (x : ℝ) : flow p f 0 (p.t₀,x) = 0 := by
  simp [flow_init]

theorem adjusted_initial (p : Params) (b : Pattern) (f : Fn) : Initial p b (adjusted p b f) := by
  have e : (fun x => adjusted p b f .v (p.t₀,x)) =
      (fun x => bundle p (homogeneous p b f) .v (p.t₀,x)) := by
    ext x; simp [adjusted,tuned,duhamel,flow_initial]
  unfold Initial; rw [e]; exact fourier_initial p b _

structure WeightedL1 (p : Params) (c ε : ℝ) (f : Fn) (M : ℝ) : Prop extends Data₁ p f where
  nn : 0 ≤ M
  local_bound : ∀ u ∈ p.strip, u.1 < p.T → p.ρ c u ≤ ε → |f u| ≤ M * p.ρ c u ^ p.γ

def charge (p : Params) (f : Fn) (M : ℝ) := M + liftCost p * mass₁ p f

theorem WeightedL1.input' (a : WeightedL1 p c ε f M) (d : 0 < ε) :
    Input₁ p c (ε/spread p) f (charge p f M) :=
  a.toData₁.input d a.nn a.local_bound

theorem weak_terminal_heat (p : Params) (b : Pattern) (ε : ℝ) (d : 0 < ε) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ {f M}, WeightedL1 p b.center ε f M →
      Initial p b (adjusted p b f) ∧
      Cancels p b.center f (homogeneous p b f) ∧
      ‖adjustment p b f‖ ≤ C * charge p f M ∧
      ∀ {r}, 0 < r → r ≤ η →
        IntegralIdentity p b.center r f ∧
        TwoOrders p b.center r (flow p f - expansion p b.center (moments p b.center f))
          (C * charge p f M) ∧
        TwoOrders p b.center r (flow p f + homogeneous p b f) (C * charge p f M) := by
  obtain ⟨A,k,e⟩ := weak_both p b (ε/spread p)
  obtain ⟨B,j,t⟩ := adjustment_cost p b (ε/spread p)
  have s := spread_pos p
  have z := p.base_pos
  refine ⟨A+B,min p.base (ε/spread p/2),by positivity,by positivity,?_⟩
  intro f M a
  have h := a.input' d
  have m := h.nn
  refine ⟨adjusted_initial _ _ _,homogeneous_cancel _ _ _,(t h).trans (by gcongr; linarith),?_⟩
  intro r i l
  obtain ⟨x,y⟩ := le_min_iff.mp l
  obtain ⟨w,u,v⟩ := e h i x (by linarith)
  exact ⟨w,⟨fun n g => (u.value n g).mono (by gcongr; linarith),u.deriv⟩,
    ⟨fun n g => (v.value n g).mono (by gcongr; linarith),v.deriv⟩⟩

end Ricci5.Kummer.Terminal
