import Ricci5.KummerHeartPast
import Ricci5.KummerHeartTrace

/-! # The one-sided time derivative also vanishes at initial time -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Heart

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
open Microscope (actual sample Turning Wide)
open BaseMetric (lateral height)
variable {V : Spin} {η : ℝ} {A : ℕ → Stage L} {F₀ : ∀ i, Focus (A i)}
    {τ : ℕ → ℝ}
open Rescaling (Anchor Profile mass clock)
open CapScale (dilate)
open Microscope (phase)
variable {f : ∀ i, Focus (w.index i)} {i₀ : Tip} {d₀ : Bool} {v : Spin}

variable (U : J → Field)

def evolution (H : Horizon.State) (U : J → Field) (j : J) (z : Y) :=
  (∑ i, ∑ k, (Horizon.matrix H).A i k z * ds i (ds k (U j)) z) +
    ∑ d, (Horizon.matrix H).contract j d (U d) z

section
omit [FlatShape]

theorem solve {H : Horizon.State} (a : Horizon.eval H U j z = 0) :
    Puncture.tempo (U j) z = evolution H U j z := by
  unfold Horizon.eval at a
  unfold evolution
  linarith

theorem zero (H : Horizon.State) (q : ∀ j x, U j (0,x) = 0) (j : J) (x : E) :
    evolution H U j (0,x) = 0 := by
  simp [evolution,Coeff.contract,q,ds_zero (q _),ds_zero (ds_zero (q _) _)]

theorem evolves (H : Horizon.State) (k : Fraction α)
    (q : ∀ j, Second 1 α (U j) (0,x)) (j : J) :
    ContinuousWithinAt (evolution H U j) (slab 1) (0,x) := by
  unfold evolution Coeff.contract
  refine Tendsto.add (tendsto_finsetSum _ fun i _ =>
    tendsto_finsetSum _ fun l _ => ?_) (tendsto_finsetSum _ fun d _ => ?_)
  · exact (tendsto_const_nhds (x:=(Horizon.matrix H).A i l (0,x))).mul
      (((q j).space l).one i |>.cont k).tendsto
  exact ((tendsto_const_nhds (x:=(Horizon.matrix H).D j d (0,x))).mul
    ((q d).value.zero.cont k).tendsto).add (tendsto_finsetSum _ fun i _ =>
      (tendsto_const_nhds (x:=(Horizon.matrix H).B j d i (0,x))).mul
        (((q d).value.one i).cont k).tendsto)

end

theorem initial_rate (k : Fraction α) (e : 0 < T) (q : ∀ j, Second 1 α (U j) (0,x))
    (a : ∀ j x, U j (0,x) = 0)
    (d : ∀ t ∈ Ioo 0 T, Horizon.eval (state v (t,x)) U j (t,x) = 0) :
    rate 1 (U j) (0,x) = 0 := by
  have h : Tendsto (fun y : ℝ => (y,x)) (𝓝[>] 0) (𝓝[slab 1] (0,x)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id.prodMk_nhds tendsto_const_nhds),?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds zero_lt_one)] with y b c using ⟨le_of_lt b,le_of_lt c⟩
  have r := (evolves U (state v (0,x)) k q j).tendsto.comp h
  rw [zero U _ a] at r
  apply tendsto_nhds_unique (((q j).time.cont k).tendsto.comp h)
  apply r.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds e),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with y b u g
  exact (solve U (d y ⟨b,u⟩)).symm.trans (Puncture.tempo_eq (z:=(y,x)) ⟨b,g⟩)

end Ricci5.Heart
