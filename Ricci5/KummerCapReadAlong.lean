import Ricci5.KummerCapReadStation

/-! # Uniformity of a chart family on each oriented patch of a cap -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapRead

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open Kummer.Residual (Form)
open ProductAtlas AtlasHeat Parametrix
open BaseMetric (lateral height)
variable {T α S t r s : ℝ} {z y : Y} {x : E} {p q i j : C2}
  {a a' : Arc} {b b' : Tip} {d d' : Bool} {c : J}

open SliceHeat
variable {ι : Type} {L : Prefixes ι T} {f : ι → Field}
  {A : Form C2} {M : ℝ}

variable [FlatShape] {H : ι → View} {D : ι → Data} {U : Tensor}
  {W : ι → Tensor} {F : View} {R : Data}

def Estimates (L : Prefixes ι T) (α : ℝ) (D : ι → Data) : Prop :=
  ∀ (a : Site) (z : Y), z.2 ∈ a.chart.target → z ∈ slab T → ∀ c,
    Uniform L α (fun i => D i a c) z

omit [FlatShape] in
theorem held {h : C2 → ℝ} (e : ContinuousAt h p) :
    Transverse.Coefficient T α (fun q _ => h q) p z := by
  have l : ∀ᶠ q in 𝓝 p, |h q| < |h p|+1 := e.abs.eventually (gt_mem_nhds (by linarith))
  refine ⟨_,l,_,univ_mem,|h p|+1,by positivity,fun q k =>
    ⟨fun _ _ => le_of_lt k,fun _ _ _ _ _ _ _ => ?_⟩⟩
  rw [sub_self,abs_zero]
  positivity

theorem Estimates.block (h : Estimates L α D) (a : Site) (v : (station p z).2 ∈ a.chart.target)
    (u : z ∈ slab T) (i j : C2) (S : ℝ) :
    Transverse.Germ L α (fun q l y =>
      (keep S q • CapRead.block (live (D l a) (station q y))) i j) p z := by
  simp only [_root_.smul_apply,smul_eq_mul,CapRead.sum,live]
  apply Transverse.Germ.mul _ (held (keep_smooth S).continuous.continuousAt)
  apply Transverse.Germ.sum
  intro c
  exact (germ (p:=p) (z:=z) (h a _ v u c)).mul (held continuousAt_const)

theorem Estimates.control (h : Estimates L α D) (u : z ∈ slab T)
    (g : ∀ l, Model T S b (D l) (H l)) (w : Collar.Fits S) :
    Transverse.Controlled L α (fun l => lift (H l)) z := by
  intro d p i j
  by_cases k : p ∈ affineDomain
  · obtain ⟨a,m⟩ := arc_at (height z.2)
    have v := h.block (site b d a) (p:=p) (place b d k m) u i j S
    have n : Continuous (fun y : Y => height y.2) := by unfold height; fun_prop
    have e := n.continuousAt (x:=z) (a.map.open_target.mem_nhds m)
    refine v.congr (affineDomain_open.mem_nhds k)
      (inter_mem (mem_nhdsWithin_of_mem_nhds e) self_mem_nhdsWithin) ?_
    intro q l c y r
    dsimp only
    rw [lift,(g c).chart y.1 r.2 a _ r.1 d _ l]
    rfl
  refine (Transverse.Germ.zero L α p z).congr (off w k) self_mem_nhdsWithin ?_
  intro q l a y r
  dsimp only
  change keep S q = 0 at l
  by_cases m : q ∈ affineDomain
  · rw [lift,(g a).chart y.1 r _ _ (arc_at _).choose_spec d _ m,l,zero_smul]
    rfl
  rw [lift,((g a).away q m).self_of_nhds _ r]
  rfl

end Ricci5.CapRead
