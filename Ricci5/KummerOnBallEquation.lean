import Ricci5.KummerOnBallCompactness
import Ricci5.KummerOpenJets
import Ricci5.MetricJetSubsequence

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Passage to a nonhomogeneous rough equation in the interior. The source
only has to converge pointwise. The metric can vary, provided its two-jets
converge at each interior point and the limiting metric is nondegenerate. -/
noncomputable section
open Set Metric Filter Topology Function
namespace Ricci5.Kummer.Schauder.SecondOrder
open ChartCompactness LocalMetric LocalMetric.ShiftedSlice

variable {o : E} {R α B : ℝ} {u : ℕ → E → E} {g : MetricField} {f : E → E}

theorem OnBall.solve_limit_varying {G : ℕ → MetricField} (hr : 0 < R) (ha : 0 < α)
    (h : ∀ n, OnBall (u n) o R α B)
    (jets : ∀ x ∈ ball o R, MetricTwoJetLimit atTop (fun _ : ℕ => x) x G g)
    (det : ∀ x ∈ ball o R, (g x).det ≠ 0)
    (rhs : ∀ x ∈ ball o R, Tendsto (fun n => roughOne (G n) (u n) x) atTop (𝓝 (f x))) :
    ∃ (φ : ℕ → ℕ) (v : E → E), StrictMono φ ∧ OpenC2Limit (ball o R) (u ∘ φ) v ∧
      (∀ r : ℝ, r < R → OnBall v o r α B) ∧ ∀ x ∈ ball o R, roughOne g v x = f x := by
  obtain ⟨φ,v,hm,lim,b⟩ := OnBall.extract hr ha h
  refine ⟨φ,v,hm,lim,b,?_⟩
  intro x hx
  have tx : Tendsto (fun _ : ℕ => x) atTop (𝓝 x) := tendsto_const_nhds
  have J := lim.covector isOpen_ball hx ((OnBall.open_bounds ha h).subseq hm) tx
  have eq : Tendsto (fun n => roughOne (G (φ n)) (u (φ n)) x) atTop (𝓝 (roughOne g v x)) :=
    tendsto_pi_nhds.mpr (J.rough ((jets x hx).subseq hm) (det x hx))
  exact tendsto_nhds_unique eq ((rhs x hx).comp hm.tendsto_atTop)

theorem OnBall.solve_limit (hr : 0 < R) (ha : 0 < α) (h : ∀ n, OnBall (u n) o R α B)
    (reg : ∀ x ∈ ball o R, RegularAt g x)
    (rhs : ∀ x ∈ ball o R, Tendsto (fun n => roughOne g (u n) x) atTop (𝓝 (f x))) :
    ∃ (φ : ℕ → ℕ) (v : E → E), StrictMono φ ∧ OpenC2Limit (ball o R) (u ∘ φ) v ∧
      (∀ r : ℝ, r < R → OnBall v o r α B) ∧ ∀ x ∈ ball o R, roughOne g v x = f x := by
  refine OnBall.solve_limit_varying (G:=fun _ => g) hr ha h ?_
    (fun x hx => (reg x hx).at_point.det_pos.ne') rhs
  intro x hx
  have J := (reg x hx).constantJets
  have fixed {F : E → ℝ} (d : DifferentiableAt ℝ F x) :
      FirstJetLimit atTop (fun _ : ℕ => x) x (fun _ => F) F :=
    ⟨tendsto_const_nhds,Eventually.of_forall fun _ => d,d,fun _ => tendsto_const_nhds⟩
  exact ⟨fun i j => fixed (J.entries i j).limit_diff,
    fun k i j => fixed (J.derivatives k i j).limit_diff⟩

end Ricci5.Kummer.Schauder.SecondOrder
