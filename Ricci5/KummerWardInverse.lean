import Ricci5.KummerPondState
import Ricci5.KummerPondBound

/-! # Recovering local regularity in an observation cylinder up to either time face -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Ward

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens
open Outside (ρ component project duration Above)
open Microscope (atTime angle Focus Grid)
open Kummer.EHBolt Kummer.Forms
open BaseMetric (lateral height)
open Convey (Expanded Zone)
variable [FlatShape] {L : Setup} {c M l T : ℝ} {a : Stage L} {z : Y}
    {P : FiveManifold} {t r u : ℝ} {x : E} {j : J} {U V F : Tensor}
open Lens (zoom inspect)
open Pond (read states)
variable {I : Type*} {p : Ultrafilter I} {d : Filter I} {v : I → Tensor}
    {f : I → Field} {α : ℝ} {A B : Site} {y : E}

omit [FlatShape] in
theorem lands (a : Admits T r t) (d : Filter I) (x : E) :
    Lens.lands d T 1 (fun _ => (0-Reading.start T r t)/r^2)
      (fun _ => (r⁻¹)^2) (t,x) := by
  let s := Reading.start T r t
  have b : Tendsto (fun y : I × Y => y.2.1) (joint d T (t,x)) (𝓝 t) :=
    continuousAt_fst.tendsto.comp (joint_snd.mono_right nhdsWithin_le_nhds)
  have k : ∀ᶠ y in joint d T (t,x), s ≤ y.2.1 := by
    rcases a.time.1.eq_or_lt with h|h
    · filter_upwards [joint_snd.eventually self_mem_nhdsWithin] with y m
      exact (a.left.trans h.ge).trans m.1
    have m := a.lower h
    have l : 0 ≤ Weighted.start (early r t) := by unfold Weighted.start; split <;> norm_num
    have v := (lt_div_iff₀ (sq_pos_of_pos a.pos)).mp (l.trans_lt m)
    rw [zero_mul] at v
    exact b.eventually (le_mem_nhds (sub_pos.mp v))
  have q : ∀ᶠ y in joint d T (t,x), y.2.1 ≤ s+r^2 := by
    rcases a.time.2.eq_or_lt with h|h
    · filter_upwards [joint_snd.eventually self_mem_nhdsWithin] with y m
      exact m.2.trans (h.ge.trans a.right)
    have m := (div_lt_iff₀ (sq_pos_of_pos a.pos)).mp (a.upper h)
    exact b.eventually (ge_mem_nhds (by unfold s; linarith : t < s+r^2))
  filter_upwards [k,q] with y g h
  have e : (0-s)/r^2+(r⁻¹)^2*y.2.1 = (y.2.1-s)/r^2 := by rw [inv_pow]; ring
  change (0-s)/r^2+(r⁻¹)^2*y.2.1 ∈ Icc (0:ℝ) 1
  rw [e]
  exact ⟨div_nonneg (sub_nonneg.mpr g) (sq_nonneg _),(div_le_one (sq_pos_of_pos a.pos)).mpr
    (by linarith)⟩

omit [FlatShape] in
theorem inspect_jet (a : Admits T r t) (b : 0 < T) (k : Fraction α) (g : 0 < M)
    (h : JetBound d 1 α (fun i => inspect M (Reading.start T r t) r x (f i))
      (Reading.center T r t,0)) : JetBound d T α f (t,x) := by
  let m := Reading.reverse 0 (Reading.start T r t) r x
  have l : Lens.Strong d T 1 α (fun _ => m) (t,x) (m.act (t,x)) :=
    Lens.zooms k tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds (lands a d x)
  have e : m.act (t,x) = (Reading.center T r t,0) := by
    simp only [m,Reading.reverse,zoom,Lens.Map.act,Lens.Map.clock,Lens.dilation,neg_add_cancel,
      Reading.center,inv_pow]
    congr 1
    ring
  rw [e] at l
  apply ((Lens.factors k (tendsto_const_nhds (x:=M⁻¹)) _ _).mul (l.jet h k b) b k).congr
  filter_upwards with z
  change M⁻¹ * (M * f z.1 ((zoom _ r x).act (m.act z.2))) = _
  rw [inv_mul_cancel_left₀ g.ne',Reading.undo 0 _ _ a.pos]
  simp [Puncture.slide]

end Ricci5.Ward
