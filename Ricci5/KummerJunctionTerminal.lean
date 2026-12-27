import Ricci5.KummerJunctionPoint
import Ricci5.KummerJunctionSlope

/-! # Exterior observations at distances comparable to the cap radius -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Junction

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens
open Outside (ρ component project duration Above)
open Microscope (atTime angle Focus Grid)
open Panel.Stage.Series (Scene)
open Lens (zoom inspect inspectAll)
open Voyage (Path rad size Vanish)
open Heart (scale gain)
open Kummer.EHBolt Kummer.Forms
variable {z : Y} {x : E} {t r s T M u v : ℝ} {j : J}
variable [FlatShape] {L : Setup} {c : ℝ} {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1}
    {w : Batch (L:=L) e p n} {a : Stage L} {σ g : ℕ → ℝ} {X : ℕ → E}
    {q : C2} {b : Bool} {i₀ : Tip} {d₀ : Bool} {f : ∀ i, Focus (w.index i)} {Q : ℕ → C2}

variable (k : Path w σ g X)
include k

theorem balance (h : Tendsto (fun i => rad X i / (k.focus i).mass) p (𝓝 r)) :
    ∃ a, Tendsto (fun i => g i / SpanGauge.price c (k.focus i) (k.focus i).mass) p (𝓝 a) := by
  obtain ⟨a,u⟩ := k.ratio k.slow (fun i => le_add_of_nonneg_right (k.pos i).le)
  refine ⟨_,(u.mul h).congr fun i => ?_⟩
  have m := k.pos i
  have t := k.slow i
  have y := (k.focus i).positive
  change g i * ((size L σ X i)^(c+1)/rad X i) * (rad X i/(k.focus i).mass) =
    g i / ((k.focus i).mass / (size L σ X i)^(c+1))
  field_simp

theorem close (h : Tendsto (fun i => rad X i / (k.focus i).mass) p (𝓝 r)) (d : 0 < r) :
    Vanish w σ g X := by
  have a := interior k (half_pos d) ((h.eventually (le_mem_nhds (half_lt_self d))).mono
    fun i l => (le_div_iff₀ (k.focus i).positive).mp l)
  obtain ⟨Q,q,b,hq,m,y⟩ := represent k h d
  obtain ⟨i₀,e₀⟩ := side m
  obtain ⟨_,l⟩ := balance k h
  have u := sample a ((Reframe.encode_smooth e₀).continuousAt.tendsto.comp hq) b i₀
  have v := move ((jac_cont e₀).tendsto.comp hq) u l
  intro j
  apply ((tendsto_pi_nhds.mp v) j).congr'
  filter_upwards [y,eventually_ok e₀ hq] with i o e'
  have s := Reframe.affine o.1 (k.focus i).positive e' o.2 (w.U i) (σ i)
  have n : 0 < SpanGauge.price c (k.focus i) (k.focus i).mass :=
    div_pos (k.focus i).positive (Real.rpow_pos_of_pos (k.focus i).pos _)
  simp only [Function.comp_apply,jac,BoltSample.coeff,map_smul,smul_smul,div_mul_cancel₀ _ n.ne']
  exact congrArg (fun G : Fibre => g i * G j) s.symm

end Ricci5.Junction
