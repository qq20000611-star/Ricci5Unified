import Ricci5.KummerALEMaterial

/-! # Quadratic term with the true inverse metric and the differentiated strain -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.ALE

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open scoped ContDiff
variable {a b r s t w m d : ℝ} {u v : Spin} {x : Space4}

open EguchiHanson.PeriodForm OrthogonalSlice
local notation "∂" => LocalMetric.partialDeriv
variable {V Y : Space4 → Space4} {f g : Space4 → ℝ} {i j : Fin 4} {k : Fin 3}

variable {Q R : ℝ → Mat4} {C D L N : Mat4} {P G : Space4 → Mat4}

variable {B : ℝ → ℝ} {A : ℝ → Spin}

theorem inBasis_sub (C D L : Mat4) :
    inBasis C (D-L) = inBasis C D - inBasis C L := by
  simp only [inBasis,Matrix.mul_sub, Matrix.sub_mul]

theorem inBasis_smul (C D : Mat4) (d : ℝ) :
    inBasis C (d • D) = d • inBasis C D := by
  simp only [inBasis,Matrix.mul_smul,Matrix.smul_mul]

variable {U : ℝ → Spin} {f : ℝ → ℝ}

def direction (B f : ℝ → ℝ) (U : ℝ → Spin) (s : ℝ) := velocity (B s) (f s) (U s)

theorem axial_eq (q : ∀ᶠ y in 𝓝 t, HasDerivAt B (f y) y)
    (l : SpinRate (direction B f U) v t) (h : 0 < B t) (p : x ∈ chart 0) :
    axial B U t x = inBasis (E (B t) x) (acceleration (B t) (amp (B t) (x 0)) (f t)
      (tailRate (B t) (rad (B t) (x 0)) (f t)) (U t) v) := by
  let F (y : ℝ) := TT (B y) (direction B f U y)
  have a := q.self_of_nhds
  have s : ∀ᶠ y in 𝓝 t, strain B U y x = F y x := by
    filter_upwards [q,a.continuousAt.eventually (lt_mem_nhds h)] with y d e
    exact strain_eq d e p U
  have k : strain B U t =ᶠ[𝓝 x] F t :=
    ((isOpen_chart _).eventually_mem p).mono fun _ e => strain_eq a h e U
  rw [axial,change_congr s k,s.self_of_nhds]
  unfold F
  rw [change_mode a l h p]
  unfold TT sym
  rw [sandwich (E_invert h p),←inBasis_sub]
  simp only [modeRate,mode,direction,acceleration,first,add_sub_assoc]

def horizontalTerm (B : ℝ → ℝ) (U : ℝ → Spin)
    (H : ℝ → ℝ) (W : ℝ → Spin) (V t s : ℝ) (x : Space4) :=
  strain H W s x - axial B U t x - V • strain B U t x

theorem horizontal_eq {H : ℝ → ℝ} {W : ℝ → Spin}
    (q : ∀ᶠ y in 𝓝 t, HasDerivAt B (f y) y)
    (l : SpinRate (direction B f U) v t) (k : HasDerivAt H d s)
    (e : H s = B t) (h : 0 < B t) (p : x ∈ chart 0) (V : ℝ) :
    horizontalTerm B U H W V t s x = inBasis (E (B t) x)
      (baseline (B t) (amp (B t) (x 0)) (f t) d (tailRate (B t) (rad (B t) (x 0)) (f t))
        V (U t) (W s) v) := by
  rw [horizontalTerm,axial_eq q l h p,strain_eq k (e.symm ▸ h) p W,
    strain_eq q.self_of_nhds h p U,e,baseline,inBasis_sub,inBasis_sub,inBasis_smul]
  simp only [first,TT,mode]

end Ricci5.ALE
