import Ricci5.KummerRescalingComplete

/-! # Extract the central affine scale from two-sided bounds -/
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

theorem extract (t : 0 < T) (k : Timed p T (time W₀) σ δ z)
    (l : ∃ C > 0, ∀ᶠ i in p, mass W₀ σ δ θ z i ≤ C*δ i)
    (u : ∃ C, ∀ᶠ i in p, δ i ≤ C * mass W₀ σ δ θ z i)
    (a : ∃ M, ∀ᶠ i in p, |g₀ i * (clock L σ δ θ z i)^(c+1) / mass W₀ σ δ θ z i| ≤ M) :
    ∃ r, Anchor W₀ T σ δ θ g₀ z r := by
  obtain ⟨C,q,v⟩ := l
  obtain ⟨D,j⟩ := u
  obtain ⟨r,m,e⟩ := ultra_compact (p:=p) (u:=fun i => δ i/mass W₀ σ δ θ z i)
    (isCompact_Icc (a:=C⁻¹) (b:=D)) (by
      filter_upwards [v,j] with i f h
      have y := positive W₀ σ δ θ z i
      exact ⟨(le_div_iff₀ y).mpr ((inv_mul_le_iff₀ q).mpr f),(div_le_iff₀ y).mpr h⟩)
  exact ⟨r,t,k,(inv_pos.mpr q).trans_le m.1,e,a⟩

theorem small_all (W₀ : GroupData (L:=L) e p n) :
    ∀ᶠ i in p, ∀ f : Focus (W₀.index i), 4*f.mass ≤ f.extent := by
  have d := ((L.price_zero (d:=1/2) (by norm_num) 1).comp W₀.small).const_mul 2
  rw [mul_zero] at d
  filter_upwards [d.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with i a f
  linarith [f.mass_root,(div_le_iff₀ f.long).mp (f.root_bound.trans a)]

theorem small_move {f : Focus A} (h : z ∈ slab 1) (d : ‖z.2‖ ≤ 2)
    (g : Admits A.T s f.t) (k : 4*s ≤ f.extent) :
    let t := Reading.start A.T s f.t
    let b := Microscope.sample f t s z (g.maps h)
    f.mass/8 ≤ b.mass ∧ b.mass ≤ 8*f.mass ∧ b.size ≤ 2*f.size := by
  intro t b
  have a : Close f.pin b.pin (2*s) := by
    rw [Focus.close]
    constructor
    · change |f.u + s*z.2 0 - f.u| ≤ _
      rw [add_sub_cancel_left,abs_mul,abs_of_pos g.pos,mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((Real.norm_eq_abs _).symm.trans_le ((PiLp.norm_apply_le _ _).trans d)) g.pos.le
    change |t+s^2*z.1-f.t| ≤ _
    have u : 0 ≤ z.1 ∧ z.1 ≤ 1 := h
    rw [abs_le]
    dsimp [t]
    constructor <;> nlinarith [g.left,g.right,mul_nonneg (sq_nonneg s) u.1,
      mul_le_of_le_one_right (sq_nonneg s) u.2]
  obtain ⟨l,u⟩ := f.nearby b a (by linarith)
  exact ⟨l,u,by linarith [f.less,enlarge_size f b a]⟩

end Ricci5.Rescaling
