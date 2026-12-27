import Ricci5.KummerAtlasHeatChart

/-! # Smooth changes of frame for classical sections -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.AtlasHeat

open Kummer.AxisHeat Parametrix
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {X : Type*} [TopologicalSpace X] {J : Type*}

variable [Fintype J] {S : Atlas X J T α} {a b : Frame X J}
  {p : ℝ × X} {u v : Section X J}

open scoped Classical

theorem linear_sum (L : (J → ℝ) ≃ₗ[ℝ] (J → ℝ)) (x : J → ℝ) (c : J) :
    L x c = ∑ d, L (Pi.single d 1) c * x d := by
  have a : x = ∑ d, x d • Pi.single d 1 := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = L (∑ d, x d • Pi.single d 1) c := by rw [←a]
    _ = _ := by simp [Finset.sum_apply,mul_comm]

theorem Frame.change_view (a b : Frame X J) (h : a.map.symm z ∈ b.map.source)
    (u : Section X J) (c : J) :
    a.view u c z = ∑ d, a.matrix b c d z.2 * b.view u d (change (a.between b) z) := by
  change _ = ∑ d, a.matrix b c d z.2 * b.view u d (b.map (a.map.symm z))
  simp only [b.view_at u _ h]
  rw [←show (a.rotate b z.2) (b.pick (a.map.symm z).2 (u (a.map.symm z))) c = a.view u c z by
    change a.pick (a.chart.symm z.2) ((b.pick (a.chart.symm z.2)).symm
      (b.pick (a.chart.symm z.2) (u (a.map.symm z)))) c = _
    rw [LinearEquiv.symm_apply_apply]
    rfl]
  exact linear_sum _ _ c

theorem Smooth.total {f : J → Field} (q : ∀ i, Smooth T (f i) z) :
    Smooth T (fun y => ∑ i, f i y) z := by
  have r (L : Finset J) : Smooth T (fun y => ∑ i ∈ L, f i y) z := by
    induction L using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact Smooth.const 0
    | insert i L e h =>
      simp only [Finset.sum_insert e]; exact (q i).add h
  exact r _

theorem At.transfer (i : a ∈ S.frames) (j : b ∈ S.frames) (f : p ∈ a.map.source)
    (g : p ∈ b.map.source) (h : At T b u p) : At T a u p := by
  have l : a.map.symm (a.map p) ∈ b.map.source := by rwa [a.map.left_inv f]
  obtain ⟨d,r⟩ := S.smooth a i b j _ (a.target.mp (a.map.map_source f)) (b.source.mp l)
  intro c
  have w (e : J) : Smooth T (fun y => a.matrix b c e y.2 *
      b.view u e (change (a.between b) y)) (a.map p) := by
    have q : ContDiffAt ℝ 2 (fun y : Y => a.matrix b c e y.2) (a.map p) :=
      ((r c e).comp _ contDiffAt_snd).of_le (by simp)
    have m := h e
    rw [←a.convert_at b f] at m
    exact (Smooth.of_c2 q).mul (m.comp (d.of_le (by simp)))
  apply (Smooth.total w).congr
  filter_upwards [(a.map.continuousAt_symm (a.map.map_source f)) (b.map.open_source.mem_nhds l)]
    with y t
  exact a.change_view b t u c

end Ricci5.AtlasHeat
