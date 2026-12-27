import Ricci5.KummerInsertCore
import Ricci5.KummerInsertFar

/-! # All exterior readings and uniform convergence after insertion -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Insert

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

open Echo
variable {K : ℕ → Tip → BaseMetric.Path}

variable (dK : Small w K)

open Outside (Above ρ component)
open Kummer.EHBolt Kummer.Forms
open BaseMetric (lateral)
open Kummer.Terminal Terminal.Mirror
variable {X : ℕ → E} {H : ℕ → E → C2} {q : C2}

def reading (w : GroupData (L:=L) e p n) (K : ℕ → Tip → BaseMetric.Path) (σ δ : ℕ → ℝ) (X : ℕ → E)
    (i : ℕ) (y : Y) :=
  live (component (put w K i)) ((Lens.zoom (σ i) (δ i) (X i)).act y)

include dK in
theorem arriving (m : Anchor w T σ δ (fun i => X i 0) g z r) (h : Profile p z.2 H q)
    (g₁ : lead d₀ q ≠ 0)
    (v : ∀ᶠ y in joint p T z, Above (X y.1 + δ y.1 • y.2.2) i₀
      (mass w σ δ (fun i => X i 0) z y.1 • H y.1 y.2.2))
    (j : J) : Decays p T L.p.α (fun i y => (δ i)^2*g i*reading w K σ δ X i y j) z := by
  let R := mass w σ δ (fun i => X i 0) z
  have f := Reframe.encode_smooth g₁
  have a := affine m dK (h.comp f) (R:=R) (s:=1) (by
    apply tendsto_const_nhds.congr'
    filter_upwards with i
    exact (div_self (positive w σ δ (fun i => X i 0) z i).ne').symm) one_pos i₀ d₀
  apply (h.derivative f).matrix (D:=fun i _ => (δ i)^2*g i)
    (V:=reading w K σ δ X)
    (U:=fun i y => Reframe.record (R i) i₀ d₀ (put w K i) (atTime (σ i) (δ i) y)
      (angle (X i 0) (δ i) y) (encodeFlat d₀ (H i y.2)))
    (b:=true) L.p.holder m.pos a _ j
  filter_upwards [v,away h g₁ T,chart_entry (collapse w σ δ (fun i => X i 0) z) (h.comp f) T]
    with y s k d
  have u := positive w σ δ (fun i => X i 0) z y.1
  have t : flatNorm (R y.1 • H y.1 y.2.2) < coreRadius^2 := by
    rw [←(encode_pullbacks d₀ (Reframe.lead_ne u k)).1,Reframe.encode u,Reframe.size_eq]
    exact d
  exact Reframe.affine s u k t _ _

open Weighted
include dK in
theorem flat_limit (Q : ∀ i, Probe (w.index i)) (s₀ : z ∈ Weighted.region b)
    (j : J) : Decays p 1 L.p.α (load w (fun i => .inl (Q i)) (put w K) j) z := by
  have h := Weighted.sub b s₀
  have d := (within s₀).le
  by_cases u : closeProbe Q
  case neg => exact silent (K:=K) Q s₀ u j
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
  apply (arriving dK m g l s j).congr
  filter_upwards with y
  exact mul_assoc ((Q y.1).radius^2) ((Q y.1).gain c) _

include dK in
theorem negligible_put (A : ∀ i, RingAt (w.index i)) (b : Bool) :
    negligible w A b (put w K) := by
  intro z s j
  rcases alternatives p A with ⟨Q,h⟩|⟨C,h⟩
  · apply (flat_limit dK Q s j).congr
    filter_upwards [joint_fst.eventually h] with y t
    rw [load,load,t]
  apply (bolt dK C (Weighted.sub b s) (within s).le j).congr
  filter_upwards [joint_fst.eventually h] with y t
  rw [load,load,t]

end Ricci5.Insert
