import Ricci5.KummerHorizonRegular
import Ricci5.KummerHorizonRepresentative

/-! # Uniform elliptic limits on annuli approaching the exceptional locus -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Horizon

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame
open ALE (Spin)
open ProductAtlas BaseMetric Mark Collar
open AtlasHeat Parametrix
variable [FlatShape] {x y : E} {t r a b S T α : ℝ} {q w : C2} {v u : Spin} {j : J} {z : Y}

open Outside (ρ Above component close)
open Upgrade Cylinder Tracking
open Lens (inspectAll)
variable {d : Bool} {b₀ : Tip} {s : Fits S} {m : E} {Z : Y}

variable {I : Type*} {l : Filter I} {σ δ : I → ℝ} {V : I → Y → Spin}
  {X X' : I → E} {q₀ : I → C2}

namespace Zone
variable (zone : Zone l T α δ V z)
include zone

theorem annulus (s : Fits S) (σ : I → ℝ)
    (g : ∀ᶠ u in joint l T z, 0 < ρ (X u.1 + δ u.1 • u.2.2))
    (a : ∀ᶠ n in l, ∃ i, Above (X n) i (δ n • q₀ n))
    (j : Tendsto δ l (𝓝 0)) (k : Tendsto q₀ l (𝓝 q))
    (d : 0 < flatNorm (q+lateral z.2)) :
    Track l T α (fieldJet s V σ δ X) z frozen :=
  zone.chart s σ g a j k d (by rw [zero_pow (by norm_num : 2 ≠ 0),zero_mul]; exact sq_pos_of_pos coreRadius_pos)

omit zone in
theorem distant [l.NeBot] (g : ∀ᶠ n in l, δ n ≤ ρ (X n + δ n • z.2))
    (e : ∀ᶠ n in l, 0 < δ n)
    (a : ∀ᶠ n in l, ∃ i, Above (X n) i (δ n • q₀ n)) (k : Tendsto q₀ l (𝓝 q)) :
    0 < flatNorm (q+lateral z.2) := by
  have f : Continuous (fun x => Real.sqrt (flatNorm (x + lateral z.2))) := by
    simp only [flatNorm,Complex.normSq_eq_norm_sq]; fun_prop
  have d : 1 ≤ Real.sqrt (flatNorm (q+lateral z.2)) := by
    apply ge_of_tendsto (f.continuousAt.tendsto.comp k)
    filter_upwards [g,a,e] with n m h t
    obtain ⟨i,j⟩ := h
    have b := j.add (δ n • z.2)
    rw [displace] at b
    have u := m.trans b.rho.1
    rw [sqrt_scale t] at u
    exact (le_mul_iff_one_le_right t).mp u
  exact Real.sqrt_pos.mp (zero_lt_one.trans_le d)

end Zone

end Ricci5.Horizon
