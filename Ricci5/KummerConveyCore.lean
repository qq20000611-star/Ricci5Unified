import Ricci5.KummerConveyPair

/-! # Uniform control across distinct affine scales -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Convey

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens Rescaling
open Outside (ρ component project duration Above)
open Microscope (atTime angle Focus Grid)
open Kummer.Terminal Terminal.Mirror Kummer.EHBolt Kummer.Forms
open BaseMetric (lateral height)
variable [FlatShape] {L : Setup} {c : ℝ} {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1}
    {w : Batch (L:=L) e p n} {B : ℕ → Stage L} {a : Stage L} {i : ℕ}
    {σ δ θ g : ℕ → ℝ} {X : ℕ → E} {z : Y} {t r : ℝ} {j : J} {U : Tensor}

namespace Pair
variable (k : Pair w B)
include k

theorem core (C : ∀ i, Core (B i)) (h : z ∈ slab 1) (d : ‖z.2‖ ≤ 2) :
    ∃ r, Anchor w.toArchive 1 (fun i => (C i).shift) (fun i => (C i).radius)
      (fun i => (C i).u) (fun i => (C i).gain c) z r := by
  have K := k
  let σ := fun i => (C i).shift
  let δ := fun i => (C i).radius
  let θ := fun i => (C i).u
  let R := mass w.toArchive σ δ θ z
  have b₀ : ∀ᶠ i in p, (C i).mass/32 ≤ R i ∧ R i ≤ 32*(C i).mass ∧
      clock L σ δ θ z i ≤ 2*(C i).clockSize := by
    filter_upwards [k.inner] with i j
    have k : 4*(C i).radius ≤ (C i).focus.extent := by
      have l : shrink L ≤ 1/32 := min_le_left _ _
      have g : 4*(C i).mass ≤ (C i).focus.extent := j (C i).focus
      rw [Core.radius]
      nlinarith [(C i).positive]
    let f := (C i).focus
    let v := Microscope.sample f (σ i) (δ i) z ((C i).maps h)
    have g : f.mass/8 ≤ v.mass ∧ v.mass ≤ 8*f.mass ∧ v.size ≤ 2*f.size :=
      small_move (f:=f) h d (C i).admits k
    have a : v.mass/4 ≤ R i ∧ R i ≤ 4*v.mass := K.transfer v
    exact ⟨by change f.mass/32 ≤ R i; linarith [g.1],by change R i ≤ 32*f.mass; linarith [g.2.1],g.2.2⟩
  have k : Timed p 1 (Optics.time w.toArchive) σ δ z :=
    ⟨Eventually.of_forall fun i => (C i).admits.pos,h,(joint_snd.eventually
      self_mem_nhdsWithin).mono fun y e => K.time ((C y.1).maps e)⟩
  apply extract (W₀:=w.toArchive) (θ:=θ) one_pos k
  · refine ⟨32/shrink L,div_pos (by norm_num) (shrink_pos L),?_⟩
    filter_upwards [b₀] with i j
    change R i ≤ 32/shrink L * (shrink L*(C i).mass)
    rw [←mul_assoc,div_mul_cancel₀ _ (shrink_pos L).ne']
    exact j.2.1
  · refine ⟨32*shrink L,?_⟩
    filter_upwards [b₀] with i j
    change shrink L*(C i).mass ≤ _ * R i
    nlinarith [mul_le_mul_of_nonneg_left j.1 (shrink_pos L).le]
  refine ⟨32*(2:ℝ)^(c+1),?_⟩
  filter_upwards [b₀] with i j
  rw [mul_div_assoc]
  exact Optics.cost (r:=clock L σ δ θ z i) (C₀:=32) (C₁:=2) e (C i).positive.le (C i).clock_pos (Real.sqrt_nonneg _) (positive w.toArchive σ δ θ z i)
    (by change (C i).mass ≤ 32 * R i; linarith [j.1]) j.2.2 (by norm_num)

theorem core_good (C : ∀ i, Core (B i)) (h : z ∈ slab 1) (d : ‖z.2‖ ≤ 2)
    (b : Bool) (j : J) :
    Good p 1 L.p.α z b (view w (fun i => .inr (C i)) b j) := by
  obtain ⟨r,m⟩ := k.core C h d
  obtain ⟨i₀,h₁⟩ := (Ultrafilter.eventually_exists_iff (f:=p)
    (P:=fun b' n => (C n).b = b')).mp (Eventually.of_forall fun _ => ⟨_,rfl⟩)
  obtain ⟨d₀,h₂⟩ := (Ultrafilter.eventually_exists_iff (f:=p)
    (P:=fun d' n => (C n).d = d')).mp (Eventually.of_forall fun _ => ⟨_,rfl⟩)
  obtain ⟨o,q,a⟩ := Core.extract p k.small C
  have t : Profile p z.2 (fun i y => (C i).p+shrink L • lateral y)
      (q+shrink L • lateral z.2) := by
    refine .mk (fun u y => u+shrink L • lateral y) a.plane ?_
    unfold lateral Function.uncurry; fun_prop
  have k := (m.scale.div_const (shrink L))
  have v := m.resize t (R:=fun i => (C i).mass) (a:=r/shrink L) (by
    apply k.congr'
    filter_upwards with i
    rw [Core.radius]
    have := shrink_pos L
    field_simp) (div_pos m.positive (shrink_pos L)) i₀ d₀
  apply (v b j).congr
  filter_upwards [joint_fst.eventually h₁,joint_fst.eventually h₂] with y e₁ e₂
  change _ = factor b (C y.1).radius * (C y.1).read c (quantity w.toArchive b y.1) j y.2
  rw [normed,e₁,e₂,Rescaling.field,mul_assoc]

end Pair

end Ricci5.Convey
