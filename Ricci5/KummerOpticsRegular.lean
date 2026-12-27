import Ricci5.KummerOpticsDisplace

/-! # The regular case of the exterior estimate including the original boundary -/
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

variable (Q : ∀ i, Probe (w.index i))

def far (z : Y) :=
  ∀ᶠ i in p, Mark.scale ((Q i).current z) ≤ ρ (shiftAt (Q i).x (Q i).radius z)

theorem regular (h : z ∈ slab 1) (m : ‖z.2‖ ≤ 2) (d : far w Q z)
    (b : Bool) (j : J) :
    Good p 1 L.p.α z b (values w (fun i => Sum.inl (Q i)) b j) := by
  have a : Exterior w (fun i => (Q i).shift) (fun i => (Q i).radius)
      (fun i => (Q i).gain c) (fun i => (Q i).x) z := by
    refine ⟨?_,⟨1,?_⟩,⟨2*(3:ℝ)^(c+1),Eventually.of_forall fun i => charge (Q i) e h m⟩⟩
    · filter_upwards [d] with i v
      refine ⟨(Q i).valid.clear m,(Q i).valid.maps h,?_⟩
      change Mark.scale ((w.index i).path _ (Circle.exp (((Q i).x+(Q i).radius • z.2) 0))) ≤ _
      rw [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
      exact v
    filter_upwards with i
    rw [one_mul]; exact (Q i).place m
  apply (exterior w (timed_probe w Q h) one_pos a b j).congr
  filter_upwards with y
  rw [values,read_inl]
  exact mul_assoc _ _ _

end Ricci5.Optics
