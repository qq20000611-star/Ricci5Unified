import Ricci5.KummerTerminalHeat
import Ricci5.KummerPeriodFraming

/-! # The same mirror seed after shortening the initial time interval -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kummer.Main

open Ricci5.Kummer Ricci5.Kummer.Terminal
open Ricci5.Kummer.Terminal.Mirror Ricci5.Kummer.PeriodFrame
open scoped ContDiff Quaternion


variable {p : Params} {z b : ℝ} {hz : z ∈ Ioo 0 Real.pi}

def shorten (p : Params) (b : ℝ) (a : b < p.T) : Params := {p with t₀:=b,span:=a}

/-- Restricting the forward interval changes neither the terminal trigonometric
data nor their finite inverse heat evolution. -/
theorem shorten_seed (p : Params) (a : b < p.T) (o : Pattern) (A : ℝ) :
    seed (shorten p b a) o A = seed p o A := rfl

def background (p : Params) (hz : z ∈ Ioo 0 Real.pi) (l : ℝ) : Phase :=
  seed p (.pair z hz) (l^2)

def reference (p : Params) (hz : z ∈ Ioo 0 Real.pi) (l : ℝ) := halfScale (background p hz l)

theorem seed_base (p : Params) (hz : z ∈ Ioo 0 Real.pi) (l : ℝ) :
    background p hz l = corrected (l^2) (0 : Errors p (.pair z hz)) := by
  ext i j x
  simp [background,corrected,fields]

theorem seed_unit (p : Params) (hz : z ∈ Ioo 0 Real.pi) :
    background p hz 1 = corePair (0 : Errors p (.pair z hz)) := by
  ext i j x
  simp [background,corePair,fields]

theorem seed_size (p : Params) (hz : z ∈ Ioo 0 Real.pi) (l : ℝ) :
    background p hz l = l^2 • background p hz 1 := by
  ext i j x
  simp [background,seed]

theorem ref_sq (p : Params) (hz : z ∈ Ioo 0 Real.pi) (l : ℝ) (u : Point) :
    reference p hz l u ^ 2 = mag (background p hz l) u :=
  Real.sq_sqrt (mag_nn _ _)

theorem ref_scale (p : Params) (hz : z ∈ Ioo 0 Real.pi) {l : ℝ} (a : 0 ≤ l) (u : Point) :
    reference p hz l u = l * reference p hz 1 u := by
  unfold reference halfScale
  rw [seed_size p hz l,mag_smul,abs_of_nonneg (sq_nonneg l),
    Real.sqrt_mul (sq_nonneg l),Real.sqrt_sq a]

theorem shorten_mem (a : b < p.T) (i : p.t₀ ≤ b) : (shorten p b a).strip ⊆ p.strip :=
  fun _ h => ⟨i.trans h.1,h.2⟩

theorem shorten_cyl (a : b < p.T) (i : p.t₀ ≤ b) (u : Point) (s : ℝ) :
    cyl (shorten p b a) u s ⊆ cyl p u s :=
  fun _ h => ⟨shorten_mem a i h.1,h.2⟩

theorem eventually_slab {T : ℝ} {f : ℝ → Prop} (h : ∀ᶠ t in 𝓝[<] T, f t) :
    ∃ b : ℝ, b < T ∧ ∀ t ∈ Ico b T, f t := by
  obtain ⟨c,k,m⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h
  obtain ⟨b,v,r⟩ := exists_between (show c < T from k)
  exact ⟨b,r,fun t j => m ⟨v.trans_le j.1,j.2⟩⟩

end Ricci5.Kummer.Main
