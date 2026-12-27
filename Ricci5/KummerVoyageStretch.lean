import Ricci5.KummerVoyageNeck

/-! # Exclusion of a nonzero neck sample -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Voyage

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens
open ALE (Spin)
open Outside (ρ component project duration)
open Outer (gauge off physical)
open Microscope (atTime angle Focus Grid)
open Panel.Stage.Series (Scene)
open AxialFamily (patch fits)
open Lens (zoom inspect inspectAll)
variable {z y : Y} {x : E} {t r s d T M α κ : ℝ} {j : J} {i : Ix}
    {F : Field} {U : J → Field}
variable [FlatShape] {L : Setup} {c : ℝ} {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1}
    {w : Batch (L:=L) e p n} {a : Stage L}
    {σ δ θ g R : ℕ → ℝ} {X : ℕ → E} {q : C2} {b : Bool}
open Kummer.Terminal Terminal.Mirror
open Outside (Above foot)
open BaseMetric (lateral height)
variable {x' : E} {U₀ : Tensor} {i₀ : Tip} {u v l B : ℝ}

namespace Path
variable (k : Path w σ g X)
include k

theorem neck (d : Scene L c n) (a : Tendsto (rad X) p (𝓝 0))
    (s : Tendsto (fun i => rad X i / size L σ X i) p (𝓝 0))
    (r : Tendsto (fun i => (k.focus i).mass / rad X i) p (𝓝 0)) : Vanish w σ g X := by
  obtain ⟨ε,u,v⟩ := k.margin
  obtain ⟨θ,b,T,t,h⟩ := Ages.choose (D:=time w.toArchive) (τ:=σ) (Eventually.of_forall k.pos)
    u (Eventually.of_forall v)
  have l : Neck.Stretch w θ (rad X) k.focus b T t := ⟨h,a,s,r⟩
  obtain ⟨Z,z,m,c₀,q⟩ := k.window h
  obtain ⟨_,y⟩ := k.ratio k.slow (fun i => le_add_of_nonneg_right (k.pos i).le)
  intro j
  have j₀ := y.mul (l.zero d m c₀ j)
  rw [mul_zero,tendsto_zero_iff_norm_tendsto_zero] at j₀
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply j₀.congr'
  filter_upwards with i
  change ‖g i * ((size L σ X i)^(c+1)/rad X i) *
    (rad X i/(size L σ X i)^(c+1) *
      w.exterior j i (Survey.coord θ (rad X) (Neck.center k.focus) (Z i) i))‖ =
    ‖g i * w.exterior j i (σ i,X i)‖
  have u := k.pos i
  have o := Real.rpow_pos_of_pos (k.slow i) (c+1)
  rw [←mul_assoc, mul_assoc (g i),div_mul_div_cancel₀ u.ne',div_self o.ne',mul_one,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul (g i) (w.exterior j i (σ i,X i)),q i j]

theorem outside (d : Scene L c n)
    (u : Tendsto (fun i => (k.focus i).mass / rad X i) p (𝓝 0)) : Vanish w σ g X := by
  obtain ⟨r,v,h⟩ := k.compact
  rcases v.eq_or_lt with a|a
  · subst r
    rcases Microscope.split_scales p (size L σ X) (rad X) (Eventually.of_forall k.slow)
        (Eventually.of_forall k.pos) with m|⟨B,b,l⟩
    · exact k.neck d h m u
    exact k.terminal d h ((l.eventually (ge_mem_nhds (lt_add_one B))).mono fun i j =>
      (div_le_iff₀ (k.pos i)).mp j) (by positivity)
  exact k.exterior d h a

end Path

end Ricci5.Voyage
