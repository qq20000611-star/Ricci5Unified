import Ricci5.KummerJunctionSample

/-! # A nonzero point of the uniform cap scale represents a close exterior observation -/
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

theorem represent (a : Tendsto (fun i => rad X i / (k.focus i).mass) p (𝓝 r)) (d : 0 < r) :
    ∃ Q : ℕ → C2, ∃ q : C2, ∃ b : Tip, Tendsto Q p (𝓝 q) ∧ 0 < flatNorm q ∧
      ∀ᶠ i in p, Above (X i) b ((k.focus i).mass • Q i) ∧
        flatNorm ((k.focus i).mass • Q i) < coreRadius^2 := by
  obtain ⟨Q,q,h,u⟩ := Horizon.axis_limit p X (scale k.focus) k.pos
    (fun i => (k.focus i).positive)
    ((a.eventually (ge_mem_nhds (lt_add_one r))).mono fun i e =>
      (div_le_iff₀ (k.focus i).positive).mp e)
  choose b hb using u
  obtain ⟨i₀,i⟩ := finite (p:=p) b
  have c : Continuous flatNorm := by unfold flatNorm; fun_prop
  refine ⟨Q,q,i₀,h,Real.sqrt_pos.mp (d.trans_le ?_),?_⟩
  · apply le_of_tendsto_of_tendsto a (c.sqrt.continuousAt.tendsto.comp h)
    filter_upwards with j
    have m := (hb j).rho.1
    rw [Heart.scale,Horizon.sqrt_scale (k.focus j).positive,mul_comm] at m
    exact (div_le_iff₀ (k.focus j).positive).mpr m
  have f : Tendsto (fun j => flatNorm ((k.focus j).mass • Q j)) p (𝓝 0) := by
    have v := c.continuousAt.tendsto.comp ((Heart.small w k.focus).smul h)
    simpa only [Heart.scale,Function.comp_def,zero_smul,show flatNorm 0 = 0 by simp [flatNorm]] using v
  filter_upwards [i,f.eventually (gt_mem_nhds (sq_pos_of_pos coreRadius_pos))] with j l m
  exact ⟨l ▸ hb j,m⟩

theorem interior (u : 0 < s) (h : ∀ᶠ i in p, s*(k.focus i).mass ≤ rad X i) :
    Interior w k.focus := by
  obtain ⟨d,v,m⟩ := k.margin
  refine ⟨d*s^2,by positivity,?_⟩
  filter_upwards [h] with i l
  have q := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_pos u (k.focus i).positive).le l 2) v.le
  rw [mul_pow,←mul_assoc] at q
  exact ⟨q.trans (m i).1,(add_le_add_right q _).trans (m i).2⟩

end Ricci5.Junction
