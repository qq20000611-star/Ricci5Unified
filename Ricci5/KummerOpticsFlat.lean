import Ricci5.KummerOpticsRecenter

/-! # Exterior measurements pulled back at an arbitrary physical zoom -/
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

open Outside (ρ component project duration)
open Lens (zoom)
open Microscope (atTime Focus)
variable (w : GroupData (L:=L) e p n)
variable {σ δ g₀ : ℕ → ℝ} {X : ℕ → E} {s C₀ C₁ : ℝ}

def shiftAt (x : E) (r : ℝ) (z : Y) := x+r • z.2
def relative (u : E) (r : ℝ) (x : E) := r • (x-u)

def window (σ δ g : ℕ → ℝ) (X : ℕ → E) (b : Bool) (j : J) (i : ℕ) (y : Y) :=
  factor b (δ i)*g i*component (quantity w b i) j ((zoom (σ i) (δ i) (X i)).act y)

theorem read_inl (q : Probe a) (b : Bool) (U : Tensor) (c : ℝ) (j : J) (y : Y) :
    factor b (radius (Sum.inl q)) * (chart c (Sum.inl q)).view U j y =
      factor b q.radius * (q.gain c * component U j ((zoom q.shift q.radius q.x).act y)) := rfl

omit [FlatShape] in
theorem move_zoom {σ δ t : ℝ} (h : 0 < R) (X : E) (z y : Y) :
    (zoom (Reading.start T R t) R (shiftAt X δ z)).act
      ((Lens.move (fun _ : Unit => offset T R t σ) (fun _ => (δ/R)^2)
        (relative z.2) (fun _ => δ/R) ()).act y) =
    (zoom σ δ X).act y := by
  apply Prod.ext
  · change Reading.start T R t + R^2*(offset T R t σ + (δ/R)^2*y.1) = σ+δ^2*y.1
    rw [clock_eq h,offset,mul_div_cancel₀ _ (sq_pos_of_pos h).ne',add_sub_cancel]
  change X+δ • z.2+R • ((δ/R) • (y.2-z.2)) = X+δ • y.2
  rw [smul_smul,mul_div_cancel₀ _ h.ne',smul_sub]
  abel

theorem rechart_eq (q : ∀ i, Probe (w.index i)) (z : Y) (i : ℕ)
    (h : (q i).x = shiftAt (X i) (δ i) z) (b : Bool) (j : J) (y : Y) :
    Lens.via (rechart w (fun n => Sum.inl (q n)) σ δ (relative z.2)
      (fun n => δ n/(q n).radius)) (values w (fun n => Sum.inl (q n)) b j) i y =
    factor b (q i).radius * ((q i).gain c *
      component (quantity w b i) j ((zoom (σ i) (δ i) (X i)).act y)) := by
  let m := rechart w (fun n => Sum.inl (q n)) σ δ (relative z.2)
    (fun n => δ n/(q n).radius) i
  have d : (zoom (q i).shift (q i).radius (q i).x).act (m.act y) =
      (zoom (σ i) (δ i) (X i)).act y := by
    rw [h]
    exact move_zoom (T:=(w.index i).T) (σ:=σ i) (δ:=δ i) (t:=(q i).t)
      (q i).positive (X i) z y
  exact (read_inl (q i) b (quantity w b i) c j (m.act y)).trans (by rw [d])

end Ricci5.Optics
