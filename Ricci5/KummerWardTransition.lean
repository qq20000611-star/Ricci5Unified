import Ricci5.KummerWardInverse

/-! # Reconstruction under fixed space maps and changes of atlas frame -/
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
theorem spatial (b : 0 < T) (k : Fraction α) {φ : E → E} (g : ContDiffAt ℝ ∞ φ z.2)
    (h : JetBound d T α f (z.1,φ z.2)) :
    JetBound d T α (fun i y => f i (y.1,φ y.2)) z := by
  let m : Lens.Map := ⟨0,1,φ⟩
  have a : Lens.Strong d T T α (fun _ => m) z (0+1*z.1,φ z.2) := by
    refine Lens.moving (φ:=fun (_ : ℝ) => φ) k (tendsto_const_nhds (x:=0))
      tendsto_const_nhds tendsto_const_nhds (g.comp ((0:ℝ),z.2) contDiffAt_snd) ?_
    filter_upwards [joint_snd.eventually self_mem_nhdsWithin] with y e
    rw [one_mul,zero_add]
    exact e
  rw [one_mul,zero_add] at a
  apply (a.jet h k b).congr
  filter_upwards with u
  simp [Lens.via,m,Lens.Map.act,Lens.Map.clock]

def LocalJets (d : Filter I) (T α : ℝ) (v : I → Tensor) (A : Site) (t : ℝ)
    (P : FiveManifold) :=
  ∀ j, JetBound d T α (fun i => A.take (v i) j) (t,A.chart P)

theorem change (b : 0 < T) (k : Fraction α) (m : P ∈ A.chart.source)
    (n : P ∈ B.chart.source) (h : LocalJets d T α v B t P) :
    LocalJets d T α v A t P := by
  let φ := A.convert B
  have e : φ (A.chart P) = B.chart P := by simp [φ,Site.convert,A.chart.left_inv m]
  have s := Site.at_source m n
  have g (j : J) : Optics.Good d T α (t,A.chart P) false
      (fun i y => B.take (v i) j (y.1,φ y.2)) := by
    apply spatial (z:=(t,A.chart P)) b k s
    change JetBound _ _ _ _ (t,φ (A.chart P))
    rw [e]; exact h j
  have r : Rescaling.Profile d (A.chart P) (fun _ y => fderiv ℝ φ y)
      (fderiv ℝ φ (A.chart P)) :=
    (Rescaling.Profile.fixed d _).comp (k:=fderiv ℝ φ) (s.fderiv_right (by simp))
  intro j
  apply (Rescaling.matrix k b r (b:=false) g j).congr
  have a := A.chart.map_source m
  have y : Tendsto (fun q : I × Y => q.2.2) (joint d T (t,A.chart P)) (𝓝 (A.chart P)) :=
    continuousAt_snd.tendsto.comp (joint_snd.mono_right nhdsWithin_le_nhds)
  filter_upwards [y.eventually (A.chart.open_target.mem_nhds a),
    y.eventually ((A.chart.continuousAt_symm a).eventually
      (B.chart.open_source.mem_nhds (show A.chart.symm (A.chart P) ∈ B.chart.source by
        rwa [A.chart.left_inv m])))] with q u l
  have w : A.jac B (A.chart.symm q.2.2) = fderiv ℝ φ q.2.2 := by
    rw [Site.jac,A.chart.right_inv u]
  change assign (fderiv ℝ φ q.2.2) (live (B.take (v q.1))
    (q.2.1,B.chart (A.chart.symm q.2.2))) j = _
  rw [Site.take_at _ l,←w,←Site.pick_convert (A.chart.map_target u) l,LinearEquiv.symm_apply_apply]
  rfl

end Ricci5.Ward
