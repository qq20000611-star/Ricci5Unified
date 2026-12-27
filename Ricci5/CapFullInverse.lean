import Ricci5.CapFeedbackGain
import Ricci5.CapHolderInverse
import Ricci5.CapProjectedA3

/-! A full finite time projected inverse. The unprojected Dirichlet
isomorphism is only on the given finite truncation. Its operator norm
is not used as a uniform constant. The feedback is verified from the
initial, spatial and temporal estimates for the solution jet. -/
noncomputable section
namespace Ricci5.PeriodMoments.AxialHolder
variable {T L α : ℝ} {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

structure ProjectedSystem (T L α : ℝ) (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  P : X ≃L[ℝ] Y
  M : Space T L α →L[ℝ] Y
  D : Y →L[ℝ] Space T L α
  N : X →L[ℝ] Space T L α

namespace ProjectedSystem
variable (a : ProjectedSystem T L α X Y)

def feedbackMap : Space T L α →L[ℝ] Space T L α :=
  a.N.comp (a.P.symm.toContinuousLinearMap.comp a.M)

def Solves (f : Y) (w : X) (v : Space T L α) : Prop :=
  a.P w=f+a.M v ∧ v=a.D f+a.N w

structure JetEstimates (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : Prop where
  duration : 0<T
  exponent : 0<α
  subcritical : α<1
  causal : Causal a.feedbackMap
  estimates : ∃ B C γ, 0≤B ∧ 0≤C ∧ 1/2≤γ ∧ JetControl V a.feedbackMap B C γ

theorem full_inverse {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (j : a.JetEstimates V) :
    ∃ (W : Y →L[ℝ] X) (R : Y →L[ℝ] Space T L α),
      ∀ f, a.Solves f (W f) (R f) ∧ ∀ w v, a.Solves f w v → w=W f ∧ v=R f := by
  obtain ⟨B,C,γ,hb,hc,hγ,control⟩ := j.estimates
  obtain ⟨h,hh,gain⟩ := local_gain_of_jets j.exponent j.subcritical hγ hb hc control
  have unit := invertible j.duration j.exponent.le hh j.causal gain
  obtain ⟨W,R,sol⟩ := projected_dirichlet_of_unit a.P a.M a.D a.N unit
  exact ⟨W,R,fun f => ⟨⟨(sol f).1,(sol f).2.1⟩,fun w v e => (sol f).2.2 w v e.1 e.2⟩⟩

end ProjectedSystem
end Ricci5.PeriodMoments.AxialHolder
