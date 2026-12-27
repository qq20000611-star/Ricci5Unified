import Ricci5.KummerCoreArithmetic
import Ricci5.KummerPhysicalSequence

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Exclude the two noncompact alternatives in the same normalisation.
The conditions on the intermediate annuli can be tested on arbitrary
subsequences of the original degenerating family. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
variable {P : ℕ → BackgroundScale} {H : ℕ → Energy} {u f : ℕ → OneForm}
  {g : ℕ → Tip → Bool → R → Mat} {m : ℕ → Tip → R → Mat}
  {ν M ε : ℝ} {e : ℕ → ℝ} {c : Tip → ℝ} {y : ℕ → Resolved}

open FlatCone.Blowup

structure ConeControl (P : ℕ → BackgroundScale) (ν : ℝ) (H : ℕ → Energy) (u f : ℕ → OneForm)
    (m : ℕ → Tip → R → Mat) (d : Tip → ℝ) : Prop where
  positive : ∀ b, 0<d b
  equation : ∀ n, ConeEquation (H n) (u n) (f n) (m n)
  annuli : ∀ (b : Tip) (φ : ℕ → ℕ), StrictMono φ →
    ∀ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) → (∀ n,0<r n) →
      Tendsto (fun n => (P (φ n)).a/r n) atTop (𝓝 0) →
      FlatCone.FlatControl punctured (d b) (zoom r (fun n => m (φ n) b)) ∧
      OpenC2Bounds punctured (pull r ν (fun n => lifted (u (φ n)) b))

variable {d : Tip → ℝ}

theorem ConeControl.exclude (h : ConeControl P ν H u f m d) (nrm : Normalized P ν H u f M e)
    (he : 0<ε) (peak : ∀ᶠ n in atTop, ε ≤ size (P n) ν (H n) (u n) (y n))
    {φ : ℕ → ℕ} (hm : StrictMono φ) (marks : ConeMarks (P ∘ φ) (y ∘ φ)) : False := by
  obtain ⟨b,i,r,z,p,hr,ha,hz,unit,_,site⟩ := marks
  have rp : ∀ n,0<r n := fun n => (site n).1
  obtain ⟨flat,reg⟩ := h.annuli b φ hm r hr rp ha
  have hp : coord p ≠ 0 := by
    intro h₀
    rw [← mass_coord,h₀] at unit
    norm_num [Hopf.mass] at unit
  have N := nrm.subseq hm
  have bound : ∀ᶠ n in atTop, Bounds (coreRadius^2) (P (φ n)).a ν M (e (φ n))
      (m (φ n) b) (lifted (u (φ n)) b) := by
    filter_upwards [N.bound,N.force] with n hn kn
    exact (h.equation _).bounds hn kn b
  have small := no_peak (by core_bound) (h.positive b) N.lo N.hi hr rp ha
    N.small bound flat reg hp ((coord.continuous.tendsto p).comp hz) he
  obtain ⟨n,hn,kn⟩ := (small.and (hm.tendsto_atTop.eventually peak)).exists
  exact (kn.trans_eq ((h.equation (φ n)).at_site (P:=P (φ n)) (ν:=ν) (site n))).not_gt hn

theorem exterior_only (h : CapControl P ν H u f g c) (k : ConeControl P ν H u f m d)
    (nrm : Normalized P ν H u f M e) (he : 0<ε)
    (peak : ∀ᶠ n in atTop, ε ≤ size (P n) ν (H n) (u n) (y n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ FlatMarks (P ∘ φ) (y ∘ φ) := by
  obtain ⟨φ,hm,flat | cone⟩ := h.away nrm he peak
  · exact ⟨φ,hm,flat⟩
  · exact (k.exclude nrm he peak hm cone).elim

end Physical
end Ricci5.Kummer.Concentration
