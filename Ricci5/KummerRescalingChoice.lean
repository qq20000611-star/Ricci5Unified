import Ricci5.KummerRescalingAnchor

/-! # Centering with a representative angle on the compact interval -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Rescaling

open Kummer.AxisHeat ProductAtlas AtlasHeat Parametrix Cylinder Upgrade Optics
variable {I : Type*} {l : Filter I} {T α : ℝ} {x : E} {z : Y} {b : Bool}
variable {P V W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {F : I → E → V} {G : I → E → W} {v : V} {w : W} {d : I → V} {k : V → W}

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open Reading Panel CapLens
open BaseMetric (height lateral)
open Microscope (atTime angle)
open CapScale (dilate)
variable [FlatShape] {L : Setup} {c : ℝ} {n : ℕ} {j : J} {p : Ultrafilter ℕ} {e : 0 ≤ c+1}
    {σ δ g₀ θ R : ℕ → ℝ} {a u r s t κ : ℝ} {q q' : C2} {H : ℕ → E → C2}
    {i₀ : Tip} {d₀ : Bool}

variable {W₀ : GroupData (L:=L) e p n}
variable (m : Anchor W₀ T σ δ θ g₀ z r)

omit [FlatShape] in
theorem clock_eq (L : Setup) (t : ℝ) (h : Circle.exp u = Circle.exp s) :
    L.ρ (t,u) = L.ρ (t,s) := by
  obtain ⟨k,l⟩ := Circle.exp_eq_exp.mp h
  rw [l]
  exact ((Kummer.Terminal.Mirror.σ_circ L.p L.z t).int_mul k) s

structure Centered (W₀ : GroupData (L:=L) e p n) (σ δ θ : ℕ → ℝ) (z : Y) (H : ℕ → E → C2)
    (i₀ : Tip) (d₀ : Bool) (C : ∀ i, Core (W₀.index i)) (i : ℕ) : Prop where
  time : (C i).t = atTime (σ i) (δ i) z
  angle : Circle.exp (C i).u = Circle.exp (Microscope.angle (θ i) (δ i) z)
  anchor : (C i).p = H i z.2
  tip : (C i).b = i₀
  side : (C i).d = d₀

include m in
theorem Anchor.pick (h : Profile p z.2 H q) (d : ‖q‖ < 4) (i₀ : Tip) (d₀ : Bool) :
    ∃ C : ∀ i, Core (W₀.index i), ∀ᶠ i in p, Centered W₀ σ δ θ z H i₀ d₀ C i := by
  classical
  let y := fun i => Circle.exp (angle (θ i) (δ i) z)
  let C := fun i => if a : atTime (σ i) (δ i) z ∈ Icc 0 (W₀.index i).T ∧ ‖H i z.2‖ ≤ 4 then
    (⟨_,((y i) : ℂ).arg,i₀,d₀,H i z.2,a.1,abs_le.mp (Complex.abs_arg_le_pi _),a.2⟩ :
      Core (W₀.index i)) else Classical.arbitrary _
  refine ⟨C,?_⟩
  filter_upwards [m.timed.center,h.at_center.norm.eventually (ge_mem_nhds d)] with i a f
  have r : atTime (σ i) (δ i) z ∈ Icc 0 (W₀.index i).T ∧ ‖H i z.2‖ ≤ 4 := ⟨a,f⟩
  constructor <;> simp only [C,dite_eq_left r]
  exact Circle.exp_arg _

end Ricci5.Rescaling
