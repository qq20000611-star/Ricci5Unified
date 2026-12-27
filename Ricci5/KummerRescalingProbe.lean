import Ricci5.KummerRescalingIncoming

/-! # Uniform estimates for every enlarged exterior measurement -/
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

variable {C : ∀ i, Core (W₀.index i)} {n₀ : ℕ} {y : Y}
    {Φ : ℕ → E → E} {A : Stage L} {U : Tensor}

open Outside (Above ρ component)
open Kummer.EHBolt Kummer.Forms

open Microscope (Focus)
open Kummer.Terminal Terminal.Mirror

variable {X : ℕ → E} {q₀ : ℕ → C2}

theorem outer_good (Q : ∀ i, Probe (W₀.index i)) (h : z ∈ slab 1) (d : ‖z.2‖ ≤ 2)
    (b : Bool) (j : J) : Good p 1 L.p.α z b (values W₀ (fun i => .inl (Q i)) b j) := by
  by_cases u : far W₀ Q z
  · exact Optics.regular W₀ Q h d u b j
  obtain ⟨r,m⟩ := crossing Q h d u
  let σ := fun i => (Q i).shift
  let δ := fun i => (Q i).radius
  let X := fun i => (Q i).x
  let R := mass W₀ σ δ (fun i => X i 0) z
  obtain ⟨q₀,q,k,v⟩ := Horizon.axis_limit p X δ (fun i => (Q i).valid.regular)
    (fun i => (Q i).positive) (Eventually.of_forall fun i => (Q i).scale)
  obtain ⟨i₀,e⟩ := (Ultrafilter.eventually_exists_iff
    (P:=fun b i => Above (X i) b (δ i • q₀ i)) (f:=p)).mp (Eventually.of_forall v)
  have a := Horizon.Zone.distant (z:=z) (X:=X) (δ:=δ)
    (Eventually.of_forall fun i => (Q i).place d) m.timed.pos (Eventually.of_forall v) k
  let H := fun i y => (δ i/R i) • (q₀ i + lateral y)
  have g : Profile p z.2 H (r • (q+lateral z.2)) := by
    refine .mk (fun v : ℝ × C2 => fun y => v.1 • (v.2 + lateral y)) (m.scale.prodMk_nhds k) ?_
    unfold Function.uncurry lateral; fun_prop
  obtain ⟨d₀,l⟩ := choose_side (q:=r • (q+lateral z.2)) (by
    rw [Annular.flatNorm_scale]; exact mul_pos (sq_pos_of_pos m.positive) a)
  have s : ∀ᶠ y in joint p 1 z, Above (X y.1 + δ y.1 • y.2.2) i₀ (R y.1 • H y.1 y.2.2) := by
    filter_upwards [joint_fst.eventually e] with y f
    have u : 0 < R y.1 := positive W₀ σ δ _ z _
    have w := f.add (δ y.1 • y.2.2)
    rw [Horizon.displace] at w
    unfold H
    rw [smul_smul,mul_div_cancel₀ _ u.ne']
    exact w
  apply (incoming m g l s b j).congr
  filter_upwards with y
  rw [Optics.values,read_inl]
  exact mul_assoc _ _ _

end Ricci5.Rescaling
