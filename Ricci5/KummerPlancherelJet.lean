import Ricci5.KummerWeakSymbolCompact
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Plancherel for first-order systems with a real rank-one estimate.
Real and imaginary parts are controlled separately, using the same
real frequency. No estimate for complex covectors is assumed. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

abbrev JetIndex := Fin 4 × Fin 4
abbrev FirstJet := JetIndex → ℝ
abbrev SystemMatrix := Fin 4 → JetIndex → ℝ
abbrev Wave := SchwartzMap Space ℂ

def realEnergy {ι : Type} [Fintype ι] (a : ι → ℝ) := ∑ i, (a i)^2
def complexEnergy {ι : Type} [Fintype ι] (a : ι → ℂ) := ∑ i, ‖a i‖^2
def jetAction (A : SystemMatrix) (J : FirstJet) (k : Fin 4) := ∑ i, A k i * J i
def pureJet (x y : GaugeVector) (i : JetIndex) := x i.1 * y i.2

def RankOneBound (A : SystemMatrix) (c : ℝ) : Prop :=
  ∀ x y, realEnergy (pureJet x y) ≤ c * realEnergy (jetAction A (pureJet x y))

def complexAction (A : SystemMatrix) (J : JetIndex → ℂ) (k : Fin 4) : ℂ :=
  ∑ i, (A k i : ℂ) * J i

theorem complexEnergy_split {ι : Type} [Fintype ι] (J : ι → ℂ) :
    complexEnergy J = realEnergy (fun i => (J i).re) + realEnergy (fun i => (J i).im) := by
  simp only [complexEnergy,realEnergy,Complex.sq_norm,Complex.normSq_apply,Finset.sum_add_distrib]
  simp only [sq]

theorem RankOneBound.complex {A : SystemMatrix} {c : ℝ} (h : RankOneBound A c)
    (x : GaugeVector) (y : Fin 4 → ℂ) :
    let J := fun i : JetIndex => (x i.1 : ℂ) * y i.2
    complexEnergy J ≤ c * complexEnergy (complexAction A J) := by
  intro J
  rw [complexEnergy_split,complexEnergy_split,mul_add]
  simp only [complexAction,Complex.re_sum,Complex.im_sum,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero,J]
  exact add_le_add (h x (fun i => (y i).re)) (h x (fun i => (y i).im))

def waveJet (e : Fin 4 → Space) (u : Fin 4 → Wave) (i : JetIndex) : Wave :=
  ∂_{e i.1} (u i.2)

def waveAction (A : SystemMatrix) (J : JetIndex → Wave) (k : Fin 4) : Wave :=
  ∑ i, A k i • J i

theorem waveAction_apply (A : SystemMatrix) (J : JetIndex → Wave) (k : Fin 4) (x : Space) :
    waveAction A J k x = complexAction A (fun i => J i x) k := by
  simp only [waveAction,complexAction,_root_.sum_apply,smul_apply,Complex.real_smul]

theorem fourier_waveAction (A : SystemMatrix) (J : JetIndex → Wave) (k : Fin 4) (x : Space) :
    𝓕 (waveAction A J k) x = complexAction A (fun i => 𝓕 (J i) x) k := by
  simp only [waveAction,complexAction,fourier_sum,fourier_smul,_root_.sum_apply,
    smul_apply,Complex.real_smul]

theorem fourier_waveJet (e : Fin 4 → Space) (u : Fin 4 → Wave) (x : Space) (i : JetIndex) :
    𝓕 (waveJet e u i) x =
      (inner ℝ x (e i.1) : ℂ) * (2 * Real.pi * Complex.I * 𝓕 (u i.2) x) := by
  have hg : (inner ℝ · (e i.1)).HasTemperateGrowth :=
    ((innerSL ℝ).flip (e i.1)).hasTemperateGrowth
  rw [waveJet,SchwartzMap.fourier_lineDerivOp_eq,smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply hg,smul_eq_mul,Complex.real_smul]
  ring

theorem waveEnergy_integrable {ι : Type} [Fintype ι] (u : ι → Wave) :
    Integrable (fun x => complexEnergy (fun i => u i x)) volume := by
  apply integrable_finsetSum
  intro i _
  exact MemLp.integrable_norm_pow (p:=2) (by simpa using (u i).memLp 2 volume) (by norm_num)

theorem wave_plancherel {ι : Type} [Fintype ι] (u : ι → Wave) :
    (∫ x, complexEnergy (fun i => 𝓕 (u i) x)) = ∫ x, complexEnergy (fun i => u i x) := by
  have hi (v : Wave) : Integrable (fun x => ‖v x‖^2) volume :=
    MemLp.integrable_norm_pow (p:=2) (by simpa using v.memLp 2 volume) (by norm_num)
  unfold complexEnergy
  rw [integral_finsetSum _ (fun i _ => hi (𝓕 (u i))),integral_finsetSum _ (fun i _ => hi (u i))]
  exact Finset.sum_congr rfl fun i _ => SchwartzMap.integral_norm_sq_fourier (u i)

theorem RankOneBound.schwartz {A : SystemMatrix} {c : ℝ} (h : RankOneBound A c)
    (e : Fin 4 → Space) (u : Fin 4 → Wave) :
    (∫ x, complexEnergy (fun i => waveJet e u i x)) ≤
      c * ∫ x, complexEnergy (fun k => waveAction A (waveJet e u) k x) := by
  let J := waveJet e u
  let B := waveAction A J
  rw [←wave_plancherel (waveJet e u),←wave_plancherel (waveAction A (waveJet e u)),
    ←integral_const_mul]
  apply integral_mono (waveEnergy_integrable (fun i => 𝓕 (J i)))
    ((waveEnergy_integrable (fun k => 𝓕 (B k))).const_mul c)
  intro x
  simp only [B,J,fourier_waveAction,fourier_waveJet]
  exact h.complex (fun i => inner ℝ x (e i)) (fun j => 2 * Real.pi * Complex.I * 𝓕 (u j) x)

end Ricci5.Kummer.Forms.IndependentMarking
