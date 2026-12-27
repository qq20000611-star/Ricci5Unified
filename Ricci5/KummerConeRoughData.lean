import Ricci5.KummerConePhysicalWeight
import Ricci5.KummerFlatRoughLimit

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Only a shrinking part of the original chart is used. On the rescaled
side, every fixed nonzero point eventually belongs to this part. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.FlatCone
open Hopf LocalMetric LocalMetric.ShiftedSlice
open ChartCompactness
namespace Blowup
variable {a r e : ℕ → ℝ} {ν M c ρ : ℝ} {m : ℕ → Source → Mat}
  {u : ℕ → Source → Source} {v : Source → Source} {φ : ℕ → ℕ}

def punctured := {x : Source | x ≠ 0}

theorem punctured_open : IsOpen punctured :=
  isOpen_ne_fun continuous_id continuous_const

theorem punctured_ne : punctured.Nonempty := ⟨1,one_ne_zero⟩

def zoom (r : ℕ → ℝ) (m : ℕ → Source → Mat) (n : ℕ) := Dilation.metric 0 (r n) (m n)

def pull (r : ℕ → ℝ) (ν : ℝ) (u : ℕ → Source → Source) (n : ℕ) :=
  Dilation.form 0 (r n) (u n) (r n ^ ν)

def Bounds (ρ a ν M e : ℝ) (m : Source → Mat) (u : Source → Source) : Prop :=
  ∀ x : Source, x≠0 → mass x < ρ →
    weight a ν x * Dilation.dualLength (m x) (u x) ≤ M ∧
    weight a (ν+2) x * Dilation.dualLength (m x) (roughOne m u x) ≤ e

theorem at_fixed_point (hρ : 0<ρ) (hr : Tendsto r atTop (𝓝 0)) (rp : ∀ n, 0<r n)
    (hb : ∀ᶠ n in atTop, Bounds ρ (a n) ν M (e n) (m n) (u n))
    {x : Source} (hx : x≠0) :
    ∀ᶠ n in atTop,
      weight (a n/r n) ν x * Dilation.dualLength (zoom r m n x) (pull r ν u n x) ≤ M ∧
      weight (a n/r n) (ν+2) x * Dilation.dualLength (zoom r m n x)
        (roughOne (zoom r m n) (pull r ν u n) x) ≤ e n := by
  have rad : Tendsto (fun n => mass (r n • x)) atTop (𝓝 0) := by
    simpa only [mass_scale,zero_pow (by decide : 2 ≠ 0),zero_mul] using! (hr.pow 2).mul_const (mass x)
  filter_upwards [hb,rad.eventually_lt_const hρ] with n hn near
  unfold zoom pull
  rw [length_scale (rp n),forcing_scale (rp n)]
  exact hn _ (smul_ne_zero (rp n).ne' hx) near

theorem to_flat (hρ : 0<ρ) (hr : Tendsto r atTop (𝓝 0)) (rp : ∀ n, 0<r n)
    (ha : Tendsto (fun n => a n/r n) atTop (𝓝 0))
    (he : Tendsto e atTop (𝓝 0))
    (hb : ∀ᶠ n in atTop, Bounds ρ (a n) ν M (e n) (m n) (u n))
    (flat : FlatControl punctured c (zoom r m))
    (reg : OpenC2Bounds punctured (pull r ν u)) :
    FlatRoughData punctured c (zoom r m) (pull r ν u) := by
  refine ⟨reg,flat,?_⟩
  intro x hx
  have w := weight_limit ha (show x≠0 from hx) (x:=fun _ => x) tendsto_const_nhds (ν+2)
  have lim := he.div w (Real.rpow_pos_of_pos (mass_pos hx) _).ne'
  rw [zero_div] at lim
  refine squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _) ?_ lim
  filter_upwards [at_fixed_point hρ hr rp hb hx] with n hn
  exact (le_div_iff₀ (weight_pos hx _ _)).mpr ((mul_comm _ _).le.trans hn.2)

end Blowup

end Ricci5.Kummer.FlatCone
