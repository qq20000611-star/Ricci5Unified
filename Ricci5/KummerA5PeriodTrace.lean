import Ricci5.KummerA5Representative

/-! # Integral coefficients and first derivatives depend only on one L¹ class -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

def circleMoments (p : Params) (f : Fn) : Coeff p :=
  fun i => periodJet p f (event p 0) i

def circleAdjustment (p : Params) (f : Fn) : Coeff p :=
  solveTable p .one (-circleMoments p f)

def circleCorrection (p : Params) (f : Fn) : Chain :=
  fourier p .one (circleAdjustment p f)

variable {p : Params} {f g : Fn} {u : Point} {M ε : ℝ}

theorem periodJet_init (p : Params) (f : Fn) (x : ℝ) (j : ℕ) :
    periodJet p f (p.t₀,x) j = 0 := by simp [periodJet,turn,prior]

theorem charge_congr (e : f =ᵐ[volume.restrict (cell p)] g) (M : ℝ) :
    charge p f M = charge p g M := by
  have i : mass₁ p f = mass₁ p g := integral_congr_ae (e.fun_comp abs)
  rw [charge,i,charge]

theorem period_ae (e : f =ᵐ[volume.restrict (cell p)] g) (m : u ∈ p.strip) (j : ℕ) :
    periodSource p f u j =ᵐ[volume.restrict (turn (prior p u))] periodSource p g u j := by
  have l : turn (prior p u) ⊆ cell p :=
    fun _ a => ⟨⟨a.1.1,a.1.2.le.trans m.2⟩,a.2.1,a.2.2.le⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset l e] with v h
  rw [periodSource,periodSource,h]

theorem periodJet_eq (e : f =ᵐ[volume.restrict (cell p)] g) (m : u ∈ p.strip)
    {j : ℕ} (s : periodic p g) (a : AbsoluteJet p g u j) :
    IntegrableOn (periodSource p f u j) (turn (prior p u)) ∧
      periodJet p f u j = flow p g j u := by
  have l := period_ae e m j
  obtain ⟨i,w⟩ := a.period_integral s
  exact ⟨i.integrable.congr l.symm,(integral_congr_ae l).trans w.symm⟩

theorem moment_values (e : f =ᵐ[volume.restrict (cell p)] g) (a : WeightedL1 p 0 ε g M)
    (d : 0 < ε) : circleMoments p f = moments p 0 g := by
  ext i
  exact (periodJet_eq e (show event p 0 ∈ p.strip from p.last) a.circ
    ((a.input' d).terminal_absolute (show i.val ≤ p.k by omega))).2

theorem circle_mixed (p : Params) (f : Fn) :
    MixedZero p 0 (expansion p 0 (circleMoments p f) 0) (circleCorrection p f 0) := by
  intro j l v
  have d := (expansion_smooth p 0 (circleMoments p f)).toCaloric
  have t : Caloric p (circleCorrection p f) := (fourier_smooth _ _ _).toCaloric
  rw [d.mixedAt_eq,t.mixedAt_eq,←mul_add]
  let i : Fin (p.k+1) := ⟨j+2*l,by omega⟩
  have w := congrFun (solveTable_apply p .one (-circleMoments p f)) i
  have h := expansion_event p 0 (circleMoments p f) i
  exact mul_eq_zero_of_right _ ((congrArg (· + circleCorrection p f (j+2*l) (event p 0)) h).trans
    (add_eq_zero_iff_eq_neg'.mpr w))

end Ricci5.Kummer.Terminal
