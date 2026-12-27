import Ricci5.KummerVoyageEliminate

/-! # All paths with slow scale comparable to or smaller than the radius vanish -/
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

theorem horizon (i : ℕ) : (w.index i).last ≤ size L σ X i := by
  apply le_of_sq_le_sq _ (k.slow i).le
  rw [(w.index i).squared,size,base_sq (k.marked i)]
  linarith [sq_nonneg (Mirror.q L.z (X i 0)),(k.interior i).2]

theorem terminal (d : Scene L c n) (a : Tendsto (rad X) p (𝓝 0))
    (s : ∀ᶠ i in p, size L σ X i ≤ B * rad X i) (b : 0 < B) : Vanish w σ g X := by
  let u := fun i => (w.index i).last
  obtain ⟨t,h,q⟩ := ultra_compact (p:=p) (u:=fun i => u i / rad X i)
    (isCompact_Icc (a:=0) (b:=B)) (by
      filter_upwards [s] with i r
      exact ⟨div_nonneg (w.index i).positive.le (k.pos i).le,
        (div_le_iff₀ (k.pos i)).mpr ((k.horizon i).trans r)⟩)
  rcases h.1.eq_or_lt with m|m
  · subst t
    have w₀ : Event.EndScale w (rad X) 0 := ⟨Eventually.of_forall k.pos,a,q⟩
    have l : Touch w σ g X (rad X) 1 0 :=
      ⟨k,w₀,k.pos,tendsto_const_nhds.congr' (Eventually.of_forall
        fun i => (div_self (k.pos i).ne').symm),one_pos,B,b,s⟩
    apply l.eliminate
    rw [zero_pow (by decide : 2 ≠ 0),neg_zero]
    exact Event.intermediate w d w₀
  have j : Tendsto (fun i => rad X i / u i) p (𝓝 t⁻¹) := by
    simpa only [inv_div] using q.inv₀ m.ne'
  have y := inv_pos.mpr m
  have l : Touch w σ g X u t⁻¹ 1 := by
    refine ⟨k,Event.last w,fun i => (w.index i).positive,j,y,B*(t⁻¹+1),by positivity,?_⟩
    filter_upwards [s,j.eventually (ge_mem_nhds (lt_add_one t⁻¹))] with i r h
    rw [mul_assoc]
    exact r.trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ (w.index i).positive).mp h) b.le)
  apply l.eliminate
  rw [one_pow]
  exact Event.ultimate w d

end Path

end Ricci5.Voyage
