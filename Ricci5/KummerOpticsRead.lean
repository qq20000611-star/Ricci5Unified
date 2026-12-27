import Ricci5.KummerOpticsSpectrum
import Ricci5.KummerReadingExists
import Ricci5.KummerCapLensLimit
import Ricci5.KummerCapLensScope

/-! # An elliptic limit for every sequence of observations -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Optics

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Cylinder Upgrade Weighted
variable {I : Type*} {l : Filter I} {α M t T r R : ℝ} {x : E} {z y : Y}
  {f g : I → Field} {F : Field} {b : Bool}

open Kummer Kummer.Main Panel Reading CapLens ProductAtlas
open Stage (Scope Series)
open Kummer.CanonicalForm Kummer.CapMetric
open ALE (Spin)
variable [FlatShape] {L : Setup} {a : Stage L} {c : ℝ} {j : J} {n : ℕ}
    {U W : Tensor} {p : Ultrafilter ℕ} {B : ℕ → Stage L}
    {P : ∀ i, Probe (B i)} {C : ∀ i, Core (B i)}
    {A : ∀ i, RingAt (B i)} {e : 0 ≤ c+1}

def chart (c : ℝ) : RingAt a → Reader FiveManifold J :=
  Sum.elim (fun q => q.reader c) (fun q => q.reader c)
def radius : RingAt a → ℝ := Sum.elim Probe.radius Core.radius

theorem alternatives (p : Ultrafilter ℕ) (A : ∀ n, RingAt (B n)) :
    (∃ P : ∀ n, Probe (B n), ∀ᶠ n in p, Sum.inl (P n) = A n) ∨
    ∃ C : ∀ n, Core (B n), ∀ᶠ n in p, Sum.inr (C n) = A n := by
  classical
  by_cases h : ∀ᶠ i in p, (A i).isLeft = true
  · refine Or.inl ⟨fun i => (A i).getLeft?.getD (Classical.arbitrary _),?_⟩
    filter_upwards [h] with i k
    cases u : A i <;> simp [u] at k ⊢
  refine Or.inr ⟨fun i => (A i).getRight?.getD (Classical.arbitrary _),?_⟩
  filter_upwards [Ultrafilter.eventually_not.mpr h] with i k
  cases u : A i <;> simp [u] at k ⊢

theorem spectra (A : ∀ n, RingAt (B n)) (m : Tendsto (fun n => (B n).l) p (𝓝[>] 0)) (c : ℝ) :
    ∃ Q, Spectrum p L.p.α (fun n => (chart c (A n)).law) Q := by
  rcases alternatives p A with ⟨P,j⟩|⟨C,j⟩
  · have h : (fun n => ((P n).reader c).law) =ᶠ[p] fun n => (chart c (A n)).law :=
      j.mono fun n k => congrArg (fun x => (chart c x).law) k
    rcases Probe.alternatives p P m with d|⟨o,η,τ,w,q₀,d⟩
    · exact ⟨Horizon.euclidean,Spectrum.congr
        ⟨fun u => d.control u,fun u => d.limit u,fun _ => Probe.flat_positive _⟩ h⟩
    exact ⟨Twisted.limitLaw ((o,η),τ,w),Spectrum.congr
      ⟨fun u => d.control u,fun u => d.limit u,fun u => d.positive u⟩ h⟩
  have h : (fun n => (C n).law) =ᶠ[p] fun n => (chart c (A n)).law :=
    j.mono fun n k => congrArg (fun x => (chart c x).law) k
  obtain ⟨o,w,d⟩ := Core.extract p m C
  exact ⟨_,Spectrum.congr ⟨fun _ => d.control _,fun _ => d.limit _,
    fun _ => Core.limit_positive L d.band w _⟩ h⟩

end Ricci5.Optics
