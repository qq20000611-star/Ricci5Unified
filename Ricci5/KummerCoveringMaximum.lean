import Ricci5.KummerCoveringCriterion

/-! # Paying the Ricci source with a radial potential in each chart -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Covering

open Kummer Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas
open Kummer.CapMetric (fibreSquare)
open ALE (Spin)
open AxialFamily (patch fits)
open BaseMetric (height lateral Good)
open Nonlinear (Solution)
open Epoch (region stop line)
variable [FlatShape] {A B : Site} {L : Kummer.Main.Setup} {l t C K c : ℝ}
    {z : Y} {w : ℝ × FiveManifold} {P : FiveManifold} {v : Spin} {x y : C2}

open GaugeBound
variable {s₀ : Solution L l} {H : ℝ × FiveManifold → ℝ}
omit [FlatShape] in
theorem payment {u e q : ℝ} (h : 0 < u) (p : 0 < c) (k : 0 < C) (a : u*q ≤ C)
    (d : e ≤ K-c/u) : 2*q + (2*C/c)*e ≤ (2*C/c)*K := by
  have r : q ≤ C/u := (le_div_iff₀ h).mpr (by rwa [mul_comm])
  have s : 2*(C/u)+(2*C/c)*(K-c/u) = (2*C/c)*K := by
    field_simp
    ring
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left r (by norm_num))
    (mul_le_mul_of_nonneg_left d (by positivity))) s.le

variable (b : Estimate s₀ H c K) (j : Identified s₀) (k : 0 < C) (e : Energy s₀ C)
include b j k e

theorem Estimate.upper :
    Upper (Weld.atlas s₀).atlas
      (fun p => value (Weld.atlas s₀).atlas p + (2*C/c)*H p) ((2*C/c)*K) := by
  intro p a
  obtain ⟨A,q,d,g⟩ := b.chart p a
  let R := Weld.place s₀ A
  have r : R ∈ (Weld.atlas s₀).patches := ⟨A,rfl⟩
  have f := R.map.map_source q
  obtain ⟨m,v⟩ := (Weld.atlas s₀).solve R r _ f
  have w : p ∈ R.active m := ⟨q,v⟩
  have u : R.tile m ∈ (Weld.atlas s₀).atlas.tiles := ⟨R,r,m,rfl⟩
  have y := (R.tile m).maps w
  have x := (R.tile m).inv w
  have t : ((R.tile m).chart p).1 ∈ Ioo 0 (stop L) := a
  obtain ⟨o,h⟩ := local_test u t y
  obtain ⟨i,l⟩ := Channel.Patch.potential w d
  refine ⟨_,u,_,y,x,o.add (i.scale (2*C/c)),?_⟩
  apply (o.cost_add (i.scale (2*C/c)) (R.tile m).metric).trans_le
  rw [h,i.cost_scale,l]
  have z : R.map p ∈ region L A := f
  have b' := payment (factor_pos s₀ z) b.pos k (e A _ z) g
  rw [← j A p q m v] at b'
  exact b'

theorem Estimate.bound (a : t ∈ Ioo 0 (stop L)) :
    ∃ M, World.Bounded (Weld.atlas s₀).atlas t M := by
  obtain ⟨U,d⟩ := (b.upper j k e).uniform a
  obtain ⟨M,m⟩ := (lower (Weld.atlas s₀).atlas).uniform a
  refine ⟨max M U,?_⟩
  intro t' h i A n x v
  have r : value (Weld.atlas s₀).atlas (t',A.read (t',x)) =
      LocalMetric.scalar (A.metric t') x := GaugeBound.read n h v
  have s := b.nonneg (t',A.read (t',x)) h
  have l : t' ∈ Ico t (stop L) := ⟨i,h.2⟩
  have g := (d t' l (A.read (t',x))).trans (le_max_right M U)
  have q := (m t' l (A.read (t',x))).trans (le_max_left M U)
  rw [← r]
  have pos := b.pos
  exact abs_le.mpr ⟨by linarith only [q],
    (le_add_of_nonneg_right (mul_nonneg (by positivity : 0 ≤ 2*C/c) s)).trans g⟩

end Ricci5.Covering
