import Ricci5.KummerEchoSilence

/-! # Vanishing reaction in all exterior observations -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Echo

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics Rescaling
open Reading Panel CapLens
open ALE (Spin)
open PeriodFrame (magnitude)
open Microscope (angle atTime Grid Focus)
open AxialFamily (patch fits)
open Tracking (Track)
variable [FlatShape] {L : Setup} {n : ℕ} {p : Ultrafilter ℕ} {c : ℝ} {e : 0 ≤ c+1}
    {σ θ δ g R : ℕ → ℝ} {z y : Y} {T r t u α : ℝ} {b : Bool} {i : ℕ} {j : J}
    {v : Spin} {i₀ : Tip} {d₀ : Bool}
variable {w : GroupData (L:=L) e p n}
variable (m : Anchor w T σ δ θ g z r)

open Outside (Above ρ component)
open Kummer.EHBolt Kummer.Forms
open BaseMetric (lateral)
open Kummer.Terminal Terminal.Mirror
variable {X : ℕ → E} {H : ℕ → E → C2} {q : C2}

open Weighted
theorem flat_limit (Q : ∀ i, Probe (w.index i)) (s₀ : z ∈ Weighted.region b)
    (j : J) : Decays p 1 L.p.α (load w (fun i => .inl (Q i)) (feedback w) j) z := by
  have h := Weighted.sub b s₀
  have d := (within s₀).le
  by_cases u : closeProbe Q
  case neg => exact silent Q s₀ u j
  obtain ⟨r,m⟩ := close_anchor Q h d u
  let σ := fun i => (Q i).shift
  let δ := fun i => (Q i).radius
  let X := fun i => (Q i).x
  let R := mass w σ δ (fun i => X i 0) z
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
    have u : 0 < R y.1 := positive w σ δ _ z _
    have w := f.add (δ y.1 • y.2.2)
    rw [Horizon.displace] at w
    unfold H
    rw [smul_smul,mul_div_cancel₀ _ u.ne']
    exact w
  apply (arriving m g l s j).congr
  filter_upwards with y
  exact mul_assoc ((Q y.1).radius^2) ((Q y.1).gain c) _

end Ricci5.Echo
