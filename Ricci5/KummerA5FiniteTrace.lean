import Ricci5.KummerA5Finite

/-! # The seed is unique among all forward heat solutions with a finite Fourier trace -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

/-- No frequency cap, parity restriction or independence of the listed modes. -/
def FiniteTrace (p : Params) (U : Jet) :=
  ∃ (n : ℕ) (l : Fin n → ℕ) (θ v : Fin n → ℝ), ∀ x,
    U .v (p.t₀,x) = ∑ i, v i * Real.cos ((l i:ℝ)*x+θ i)

structure FiniteSolution (p : Params) (U : Jet) : Prop where
  forward : Forward p U
  finite : FiniteTrace p U
  heat : EqOn (Terminal.heat p U) 0 p.strip

variable {p : Params} {b : Pattern} {U V : Jet}

theorem Initial.finite (i : Initial p b U) : FiniteTrace p U := by
  obtain ⟨v,a⟩ := i
  exact ⟨p.k+1,fun j => b.freq j,fun j => b.phase j,v,fun x => (congrFun a x).symm⟩

theorem FiniteSolution.analytic (h : FiniteSolution p U) :
    ∃ W, AnalyticHeat p W ∧ ∀ j, EqOn (U j) (bundle p W j) p.strip := by
  obtain ⟨n,l,θ,v,i⟩ := h.finite
  let g (j) := v j / multiplier p (l j) p.t₀
  refine ⟨_,finite_analytic p l θ g,h.forward.unique (finite_forward p l θ g) ?_ ?_⟩
  · intro x
    rw [i]
    simp only [bundle,finiteHeat,combine_apply,tone,g,pow_zero,mul_one,Nat.cast_zero,
      zero_mul,add_zero,←mul_assoc,div_mul_cancel₀ _ (multiplier_pos _ _ _).ne']
  rw [heat_bundle]; exact h.heat

theorem FiniteSolution.unique (a : FiniteSolution p U) (d : FiniteSolution p V)
    (e : ∀ x, U .v (p.T,x) = V .v (p.T,x)) : ∀ j, EqOn (U j) (V j) p.strip := by
  obtain ⟨F,i,h⟩ := a.analytic
  obtain ⟨G,k,g⟩ := d.analytic
  have l : F = G := i.unique k fun x =>
    (h .v (show (p.T,x) ∈ p.strip from p.last)).symm.trans ((e x).trans
      (g .v (show (p.T,x) ∈ p.strip from p.last)))
  subst G
  exact fun j => (h j).trans (g j).symm

theorem finite_seed (p : Params) (b : Pattern) (A : ℝ) (i : Fin 2) :
    FiniteSolution p (seed p b A i) :=
  ⟨(fourier_forward _ _ _).smul A,(seed_initial _ _ _ _).finite,
    fun _ _ => congrFun (seed_heat _ _ _ _) _⟩

theorem seed_unique_finite (a : FiniteSolution p U) (b : Pattern) (A : ℝ) (i : Fin 2)
    (h : ∀ x, U .v (p.T,x) = A * b.terminal (p.d i) x) :
    ∀ j, EqOn (U j) (seed p b A i j) p.strip :=
  a.unique (finite_seed _ _ _ _) fun x => (h x).trans (seed_trace _ _ _ _ _).symm

end Ricci5.Kummer.Terminal
