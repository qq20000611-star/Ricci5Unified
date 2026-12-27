import Ricci5.KummerTransverseDrift

/-! # Continuity on compact radial sectors in stationary affine coordinates -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Transverse

open Kummer.AxisHeat Parametrix AtlasHeat SliceHeat MeasureTheory
open ProductAtlas (Mild)
variable {T α M N C r : ℝ} {z y : Y} {D U : Set Y}
  {ι X : Type} [TopologicalSpace X] {L : Prefixes ι T} {f g : X → ι → Field}
  {x : X} {K S : Set X}

open EguchiHanson EguchiHanson.PeriodForm
open EguchiHanson.AngularForms.FrameJet hiding Field
open Kummer Kummer.CanonicalForm Kummer.Residual BoltFrame
open VolumeRead (opening Profile)
variable {b w : ℝ} {u : Space4} {q : EulerShell} {d : Bool}
  {i j : Fin 4} {p : C2}

open ALE (rad amp Spin)
variable {H : ι → Y → Bool → C2 → Form C2} {B : Field}
  {A : Bool → C2 → Form C2} {Q : Space4 → Mat4}

variable {J : Kernel}
open EguchiHanson.AngularForms

open Kummer.PeriodFrame
open scoped Quaternion
variable {ξ v : Spin} {A₀ : Y → Spin} {u₀ v₀ : ι → Field} {P : ι → Y → Spin}
  {H' : ι → Y → Bool → C2 → Form C2}

variable {I : Type} [TopologicalSpace I] {S₀ : Set I} {c : I → ℝ}
  {W : I → Bool → C2 → Form C2}

theorem opened (h : Continuous (A false)) :
    VolumeRead.OpenField (material A) := by
  intro x m
  have e := smooth_point (den_pos m false).ne'
  have j := (show ContDiffAt ℝ 1 (fderiv ℝ (point false)) x from
    e.fderiv_right (by simp)).continuousAt
  have q := h.continuousAt.comp e.continuousAt
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro l
  change ContinuousAt (fun y => A false (point false y)
    (fderiv ℝ (point false) y (Spatial.unit i)) (fderiv ℝ (point false) y (Spatial.unit l))) x
  exact (q.clm_apply (j.clm_apply continuousAt_const)).clm_apply (j.clm_apply continuousAt_const)

def Observed (S₀ : Set I) (c : I → ℝ) (W : I → Bool → C2 → Form C2) :=
  ContinuousOn c S₀ ∧ (∀ t ∈ S₀, 0 < c t ∧ Real.sqrt (c t) ≤ 1/144 ∧ Match (W t)) ∧
  ∀ d, ContinuousOn (fun y : I × C2 => W y.1 d y.2) (S₀ ×ˢ univ)

theorem Observed.input (l : Observed S₀ c W) {t : I} (k : t ∈ S₀) : Input (W t) := by
  refine ⟨(l.2.1 _ k).2.2,opened ?_⟩
  refine continuousOn_univ.mp ?_
  exact (l.2.2 false).comp (f:=fun y : C2 => (t,y))
    (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨k,mem_univ _⟩)

variable [FlatShape]

def onSide (c : I → ℝ) (W : I → Bool → C2 → Form C2) (d : Bool) (i j : Fin 4)
    (v : I × Space4) :=
  inspect (tensor (W v.1)) d (rad (c v.1) (v.2 0)) v.2 i j

theorem Observed.side (l : Observed S₀ c W) (d : Bool) (i j : Fin 4) :
    ContinuousOn (onSide c W d i j) (S₀ ×ˢ sector d) := by
  intro y m
  have k := (l.2.1 _ m.1).1
  have t : den d y.2 ≠ 0 := by
    have w : 1/2 ≤ (den d y.2)^2 := m.2.2
    intro h
    rw [h] at w
    norm_num at w
  have q : ContinuousWithinAt (fun z : I × Space4 => c z.1) (S₀ ×ˢ sector d) y :=
    l.1.comp continuousOn_fst (fun _ h => h.1) _ m
  have r := (smooth_point t).continuousAt.comp (f:=Prod.snd (α:=I)) continuousAt_snd
  have p := ((l.2.2 d) (y.1,point d y.2) ⟨m.1,mem_univ _⟩).comp (x:=y) (f:=fun z : I × Space4 => (z.1,point d z.2))
    (continuousWithinAt_fst.prodMk_nhds r.continuousWithinAt)
    (show MapsTo (fun z : I × Space4 => (z.1,point d z.2)) (S₀ ×ˢ sector d) (S₀ ×ˢ univ)
      from fun _ e => ⟨e.1,mem_univ _⟩)
  exact (p.clm_apply ((moving k t i).continuousAt.comp_continuousWithinAt (f:=fun z : I × Space4 => (z.2,c z.1))
    (continuousWithinAt_snd.prodMk_nhds q))).clm_apply
    ((moving k t j).continuousAt.comp_continuousWithinAt (f:=fun z : I × Space4 => (z.2,c z.1)) (continuousWithinAt_snd.prodMk_nhds q))

end Ricci5.Transverse
