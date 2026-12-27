import Ricci5.KummerOpticsLimits
import Ricci5.KummerOpticsRedirect

/-! # Uniform recentering theorem for the full observation system -/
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

variable (w : GroupData (L:=L) e p n) (a₀ : ∀ i, RingAt (w.index i))

open Microscope (atTime)
variable {σ δ : ℕ → ℝ}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ → V} {q : V}
  {φ : V → E → E}

def pointTime : RingAt a → ℝ := Sum.elim Probe.t Core.t
def time (i : ℕ) := (w.index i).T

def quantity (b : Bool) (i : ℕ) := if b then w.F i else w.U i
def values (b : Bool) (j : J) (i : ℕ) (y : Y) :=
  factor b (radius (a₀ i)) * (chart c (a₀ i)).view (quantity w b i) j y
def rechart (σ δ : ℕ → ℝ) (φ : V → E → E) (d : ℕ → V) :=
  redirect (time w) σ δ (fun i => pointTime (a₀ i)) (fun i => radius (a₀ i)) φ d

theorem admits (A : RingAt a) : Admits a.T (radius A) (pointTime A) := by
  rcases A with A|A
  · exact A.valid.admits
  exact A.admits

theorem begins (A : RingAt a) (c : ℝ) :
    (chart c A).initial = early (radius A) (pointTime A) := by cases A <;> rfl

theorem center_good (k : ∀ᶠ i in p, early (radius (a₀ i)) (pointTime (a₀ i)) = b)
    (m : region b ∈ 𝓝[slab 1] z) (b' : Bool) (j : J) :
    Good p 1 L.p.α z b' (values w a₀ b' j) := by
  cases b'
  · have eq : values w a₀ false j = Sample.read (sample w a₀) j := by
      funext i y
      simp only [values,factor,Bool.false_eq_true,ite_false,one_mul,quantity]; rfl
    rw [eq]
    apply unit L.p.holder m
    filter_upwards [k] with i u
    rw [← show (sample w a₀ i).initial = b from (begins _ c).trans u]
    exact ⟨smooth w a₀ i j,bound w a₀ i j⟩
  have eq : values w a₀ true j = load w a₀ w.F j := rfl
  rw [eq]
  apply inhom m w.decay
  filter_upwards [k] with i u
  rw [← show (sample w a₀ i).initial = b from (begins _ c).trans u]
  exact data w a₀ j i

theorem recenter (k : Timed p T (time w) σ δ z) (e : 0 < T)
    (h : ∀ᶠ i in p, pointTime (a₀ i) = atTime (σ i) (δ i) z)
    (l : Tendsto (fun i => δ i/radius (a₀ i)) p (𝓝 r))
    (s : Tendsto d p (𝓝 q)) (m : ContDiffAt ℝ ∞ (Function.uncurry φ) (q,z.2))
    (u : φ q z.2 = 0) (b : Bool) (j : J) :
    Good p T L.p.α z b (Lens.via (rechart w a₀ σ δ φ d) (values w a₀ b j)) := by
  have a : Target p (time w) σ δ (fun i => pointTime (a₀ i)) (fun i => radius (a₀ i)) z r :=
    ⟨Eventually.of_forall fun i => admits (a₀ i),h,l⟩
  obtain ⟨t,_,g,k₀,m₀⟩ := location a
  exact (center_good w a₀ k₀ m₀ b j).pull (a.redirects k L.p.holder g s m u) L.p.holder e

end Ricci5.Optics
