import Ricci5.KummerMetricFromHessians

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The local inputs in all three regions use second derivative Hölder
bounds on the rescaled metric components alone. The uniformly bounded
third derivative case is an immediate consequence. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm
open FlatCone.Blowup
open Schauder Schauder.SecondOrder Schauder.SecondOrder.Frame
variable {D : ℕ → Geometry} {ν α : ℝ} {u f : ℕ → OneForm} {p : R}

open MetricBounds
variable {c d : Tip → ℝ} {C : ℝ} {family : Set Geometry}

structure ScaledHessians (D : ℕ → Geometry) (α : ℝ) : Prop where
  cap : ∀ b i, LocalHessians univ α
    (fun n => CapBlowup.rescale (D n).scale ((D n).cap b i))
  flat : LocalHessians Exterior.domain α (fun n => (D n).flat)
  cone : ∀ (b : Tip) (φ : ℕ → ℕ), StrictMono φ →
    ∀ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) → (∀ n,0<r n) →
      Tendsto (fun n => (D (φ n)).scale.a/r n) atTop (𝓝 0) →
      LocalHessians punctured α (zoom r (fun n => (D (φ n)).cone b))

structure ScaledThird (D : ℕ → Geometry) : Prop where
  cap : ∀ b i, LocalThird univ
    (fun n => CapBlowup.rescale (D n).scale ((D n).cap b i))
  flat : LocalThird Exterior.domain (fun n => (D n).flat)
  cone : ∀ (b : Tip) (φ : ℕ → ℕ), StrictMono φ →
    ∀ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) → (∀ n,0<r n) →
      Tendsto (fun n => (D (φ n)).scale.a/r n) atTop (𝓝 0) →
      LocalThird punctured (zoom r (fun n => (D (φ n)).cone b))

theorem ScaledThird.hessians (M : ScaledThird D) (hb : α≤1) : ScaledHessians D α :=
  ⟨fun b i => (M.cap b i).hessians hb,M.flat.hessians hb,
    fun b φ hm r hr rp ht => (M.cone b φ hm r hr rp ht).hessians hb⟩

theorem cap_jets (L : Limits D c d C) (h : Shrinking D) (b : Tip) (i : Bool) (p : E) :
    MovingJets p (fun n => CapBlowup.rescale (D n).scale ((D n).cap b i)) (scaledCap (c b)) := by
  intro φ hφ x hx
  have small : CapBlowup.SmallCorrection (fun n => (D (φ n)).scale) (c b)
      (fun n => (D (φ n)).cap b) := by
    intro j K compact
    obtain ⟨t,ht,H⟩ := L.cap b j K compact
    exact ⟨t ∘ φ,ht.comp hφ,hφ.eventually H⟩
  exact small.metric (h.ratio.comp hφ) i x p hx

theorem ScaledHessians.metrics (M : ScaledHessians D α) (ha : 0≤α) (hb : α≤1)
    (h : Shrinking D) (L : Limits D c d C) (eq : ∀ n, Equations (D n) (u n) (f n)) :
    ScaledMetrics D α := by
  constructor
  · intro b i
    exact (M.cap b i).charts ha hb (fun x _ => scaledCap_pos (L.cap_pos b) x)
      (fun x _ => cap_jets L h b i x) (fun x _ => cap_positive eq h b i x)
  · exact M.flat.charts ha hb (fun x _ => FlatCone.flat_pos L.flat_pos x)
      (fun _ hp _ ht _ hx => (reindex_flat L.flat ht).jets Exterior.domain_open hp hx)
      (fun _ hp => outer_positive eq h hp)
  · intro b φ hm r hr rp ht
    have flat := L.cone b φ hm r hr rp ht
    exact (M.cone b φ hm r hr rp ht).charts ha hb
      (fun x _ => FlatCone.flat_pos (L.cone_pos b) x)
      (fun _ hp _ hψ _ hx => (reindex_flat flat hψ).jets punctured_open hp hx)
      (fun _ hp => cone_positive (D:=D ∘ φ) (u:=u ∘ φ) (f:=f ∘ φ)
        (fun n => eq (φ n)) b hr rp hp)

theorem ScaledHessians.interior (M : ScaledHessians D α) (ha : 0<α) (hb : α<1)
    (lo : 0<ν) (h : Shrinking D) (L : Limits D c d C)
    (prob : ∀ n, Problem (D n) ν α (u n) (f n) 1) (B : ∀ n, atWeight (D n) ν (u n) 1) :
    InteriorBounds D ν u := by
  have eq := fun n => (prob n).equation
  have m := M.metrics ha.le hb.le h L eq
  have X := (m.data ha.le lo h L prob B).inputs ha h eq c d C
  exact X.bounds ha hb h L

end Physical
end Ricci5.Kummer.Concentration
