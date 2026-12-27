import Ricci5.KummerNeckZero

/-! # Following a point deep in the neck -/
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

def focus (k : Path w σ g X) (i : ℕ) : Focus (w.index i) :=
  ⟨σ i,X i 0,Ioo_subset_Icc_self (k.interior i)⟩

theorem representative :
    ∃ H : ℕ → C2, ∃ q : C2, Tendsto H p (𝓝 q) ∧ (∀ i, ∃ b, Above (X i) b (rad X i • H i)) ∧
      0 < flatNorm q := by
  obtain ⟨H,q,h,v⟩ := Horizon.axis_limit p X (rad X) k.pos k.pos
    (t:=1) (Eventually.of_forall fun i => le_of_eq (one_mul _).symm)
  refine ⟨H,q,h,v,Real.sqrt_pos.mp (zero_lt_one.trans_le ?_)⟩
  have a : Continuous (fun x : C2 => Real.sqrt (flatNorm x)) := by
    unfold flatNorm; fun_prop
  apply ge_of_tendsto (a.continuousAt.tendsto.comp h)
  filter_upwards with i
  obtain ⟨_,f⟩ := v i
  have m := f.rho.1
  rw [Horizon.sqrt_scale (k.pos i),mul_comm] at m
  exact (le_of_mul_le_mul_right ((one_mul _).le.trans m) (k.pos i))

theorem window (k₀ : Ages.Interval p (time w.toArchive) σ θ (rad X) b T t) :
    ∃ Z : ℕ → Y, ∃ z ∈ Pipe.inside b T, Tendsto Z p (𝓝 z) ∧
      ∀ i j, |w.exterior j i (σ i,X i)| =
        |w.exterior j i (Survey.coord θ (rad X) (Neck.center k.focus) (Z i) i)| := by
  obtain ⟨H,q,h,v,a⟩ := k.representative
  have r : 0 < ‖off (flat (q,0))‖ := by simpa [Outer.radius] using normal t 0 q a
  refine ⟨_,(t,flat (q,0)),⟨k₀.member,k₀.start,r⟩,
    k₀.spot.prodMk_nhds (flat.continuous.continuousAt.tendsto.comp
      (h.prodMk_nhds (tendsto_const_nhds (x:=(0:ℝ))))),?_⟩
  intro i j
  obtain ⟨i₀,v₀⟩ := v i
  change |component (w.U i) j _| =
    |component (w.U i) j (θ i+rad X i^2*((σ i-θ i)/rad X i^2),
      axisPt (X i 0) + rad X i • flat (H i,0))|
  rw [mul_div_cancel₀ _ (sq_pos_of_pos (k.pos i)).ne',add_sub_cancel]
  exact (observe (w.reply i).symmetric (k.pos i) v₀ (by rw [mul_zero,add_zero]) _ _).symm

end Path

end Ricci5.Voyage
