import Ricci5.CapComponentEvolution

/-! Subtracting the two evolutions after recovering the mass derivatives
avoids the use of a nonsmooth, solution-dependent terminal test. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
noncomputable section
open Set Filter MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace ENNReal NNReal
namespace Ricci5.Parabolic
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {ι V H : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {T : ℝ}


def BlockWeak (J : V →L[ℝ] H) (A : ℝ → EnergyProduct ι V →L[ℝ] EnergyProduct ι V)
    (f : timeL2 (EnergyProduct ι V) T) (u₀ : EnergyProduct ι H) (u : timeL2 (EnergyProduct ι V) T) : Prop :=
  ∀ φ : terminalTests (EnergyProduct ι V) T,
      (∫ t, ⟪u t,A t (φ.val t)⟫_ℝ ∂timeMeasure T) -
      (∫ t, ⟪blockDiag ι J (u t),blockDiag ι J (deriv φ.val t)⟫_ℝ ∂timeMeasure T) =
      (∫ t, ⟪f t,φ.val t⟫_ℝ ∂timeMeasure T)+⟪u₀,blockDiag ι J (φ.val 0)⟫_ℝ

theorem difference_mass [TopologicalSpace.SeparableSpace V] (ht : 0<T) (J : V →L[ℝ] H)
    (A : ℝ → EnergyProduct ι V →L[ℝ] EnergyProduct ι V)
    (am : ∀ x, AEStronglyMeasurable (fun t => A t x) (timeMeasure T)) {C : ℝ}
    (ab : ∀ᵐ t ∂timeMeasure T, ‖A t‖≤C)
    {u v f : timeL2 (EnergyProduct ι V) T} {u₀ : EnergyProduct ι H}
    (hu : BlockWeak J A f u₀ u) (hv : BlockWeak J A f u₀ v) (i : ι) :
    ∃ (d : timeL2 V T) (w : timeH1 V T),
      d =ᵐ[timeMeasure T] (fun t => (u t-v t) i) ∧
      (fun t => J.adjoint (J (d t))) =ᵐ[timeMeasure T] w.toFun ∧
      w.deriv =ᵐ[timeMeasure T] (fun t => -((A t).adjoint (u t-v t)) i) ∧
      w.initial=0 := by
  obtain ⟨a,p,ae,ap,dp,ip⟩ := component_mass_evolution ht J A am ab u f u₀ hu i
  obtain ⟨b,q,be,bq,dq,iq⟩ := component_mass_evolution ht J A am ab v f u₀ hv i
  refine ⟨a-b,p-q,?_,?_,?_,?_⟩
  · filter_upwards [ae,be,Lp.coeFn_sub a b] with t ea eb e
    rw [e,Pi.sub_apply,ea,eb]
    rfl
  · have atT : ∀ᵐ t ∂timeMeasure T, t∈Icc (0:ℝ) T := ae_restrict_mem measurableSet_Icc
    filter_upwards [ap,bq,Lp.coeFn_sub a b,atT] with t hp hq e tmem
    rw [e,Pi.sub_apply,map_sub,map_sub,hp,hq]
    have h := timeH1.toFun_add (p-q) q tmem
    rw [sub_add_cancel] at h
    exact sub_eq_iff_eq_add.mpr h
  · have d : (p-q).deriv = p.deriv-q.deriv := rfl
    rw [d]
    filter_upwards [dp,dq,Lp.coeFn_sub p.deriv q.deriv] with t ep eq e
    rw [e,Pi.sub_apply,ep,eq,map_sub]
    change _= -(((A t).adjoint (u t)) i-((A t).adjoint (v t)) i)
    abel
  · change p.initial-q.initial=0
    rw [ip,iq,sub_self]

theorem time_inner_integrable (u v : timeL2 V T) :
    Integrable (fun t => 2*⟪u t,v t⟫_ℝ) (timeMeasure T) := by
  have p := (Lp.memLp u).norm.integrable_mul (Lp.memLp v).norm
  apply Integrable.const_mul
  exact p.mono' ((Lp.aestronglyMeasurable u).inner (Lp.aestronglyMeasurable v))
    (.of_forall fun t => norm_inner_le_norm _ _)

end Ricci5.Parabolic
