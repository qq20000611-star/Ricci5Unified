import Ricci5.KummerAveragingBand

/-! # Reducing the moving projection to estimates of its two normalized factors -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Averaging

open MeasureTheory Kummer.AxisHeat AtlasHeat Parametrix Cylinder Upgrade
open Metric
variable {I : Type*} {l : Filter I} {p : Ultrafilter ℕ}
    {T α t r M : ℝ} {z y : Y} {f g : I → Field} {D : Set Y}

open EguchiHanson EguchiHanson.PeriodForm EguchiHanson.AngularForms
open EguchiHanson.AngularForms.FrameJet hiding Field
open VolumeRead (price)
open ALE (rad amp Spin)
variable {a b w s : ℝ} {q : EulerShell} {A B R g₀ : ℕ → ℝ}
    {o : ℕ → EulerShell} {K : Transverse.Kernel}

variable {f₀ : ℕ → Field} {Q : ℕ → Y → Space4 → Mat4} {g d : ℕ → ℝ}

def Coefficients (p : Ultrafilter ℕ) (T α : ℝ) (A : ℕ → ℝ) (f₀ : ℕ → Field)
    (K : Transverse.Kernel) (d : ℕ → ℝ) (z : Y) :=
  ∀ o : ℕ → EulerShell, (∀ᶠ i in p, NearBand A o i) → ∀ i j,
    Controlled p T α (fun n y => (radius (A n) (o n))^4 / A n^2 * d n *
      K.eval i j ((o n).1,f₀ n y)) z

def Entries (p : Ultrafilter ℕ) (T α : ℝ) (A : ℕ → ℝ) (f₀ : ℕ → Field)
    (Q : ℕ → Y → Space4 → Mat4) (g : ℕ → ℝ) (z : Y) :=
  ∀ o : ℕ → EulerShell, (∀ᶠ i in p, NearBand A o i) → ∀ i j,
    Controlled p T α (fun n y => (radius (A n) (o n)) / A n * g n *
      CapTest.adapt (f₀ n y) (Q n y) (coords (o n)) i j) z

theorem Frame.density (h : Frame p T A f₀ z)
    (k : Coefficients p T α A f₀ K d z) (f : Entries p T α A f₀ Q g z)
    (s : ∀ᶠ i in p, coords (o i) ∈ ALE.box) :
    Controlled p T α (fun i y => (d i*g i/A i^2 * K.test (f₀ i y) (Q i y) (o i)) /
      majorant (A i) (o i)) z := by
  by_cases u : ∀ᶠ i in p, radius (A i) (o i) ≤ 5*Real.sqrt (A i)
  · have a : ∀ᶠ i in p, NearBand A o i := s.and u
    have b (i j) := (k o a i j).mul (f o a i j)
    apply (Controlled.total (fun i => Controlled.total (b i))).congr
    filter_upwards with x
    rw [ratio (h.pos _),Transverse.Kernel.test]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  apply (Controlled.const 0).congr
  filter_upwards [h.off (Ultrafilter.eventually_not.mpr u) K Q] with x r
  rw [r,mul_zero,zero_div]

theorem Frame.mean (h : Frame p T A f₀ z)
    (k : Coefficients p T α A f₀ K d z) (f : Entries p T α A f₀ Q g z)
    (t : ∀ᶠ v in joint p T z, Integrable (K.test (f₀ v.1 v.2) (Q v.1 v.2)) VolumeRead.fixed) :
    Controlled p T α (fun i y => d i*g i/A i^2 * K.read (f₀ i y) (Q i y)) z := by
  have a := estimate (α:=α) (S:=fun _ => {q | coords q ∈ ALE.box})
    (F:=fun i y x => d i*g i/A i^2 * K.test (f₀ i y) (Q i y) x)
    (P:=fun i => majorant (A i)) (M:=Real.pi^2) h.escapes (Eventually.of_forall fun _ => VolumeRead.ae_chart)
    (t.mono fun _ r => r.const_mul _) (Eventually.of_forall fun i =>
      let e := volume (h.pos i)
      ⟨e.1,e.2.1,fun x _ => e.2.2 x⟩) (fun _ u => h.density k f u)
  simpa only [integral_const_mul,Transverse.Kernel.read] using a

end Ricci5.Averaging
