import Ricci5.KummerCapLensTransfer

/-! # Uniform second derivatives for a converging family of cap frames -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapLens

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas AtlasHeat Parametrix Upgrade
open CapRead (realPoint site place entry)
open BaseMetric (lateral height)
variable [FlatShape] {b : Tip} {d : Bool} {p q : C2} {U W : Tensor}
  {x : E} {z : Y} {a : Arc} {r s t T α : ℝ}

open Cylinder
variable {D : E →L[ℝ] E} {V H : J → Field} {B : E ≃L[ℝ] E}

variable {I : Type*} {l : Filter I} {f : I → ℝ}

omit [FlatShape] in
theorem varying (h : 0 < r) (a : Tendsto f l (𝓝 r)) (T : ℝ) (z : Y)
    (k : Fraction α) :
    Lens.Strong l T T α
      (Lens.move (fun _ => 0) (fun _ => 1) (fun (D : E →L[ℝ] E) y => D y)
        (fun i => frame (f i))) z (change (frame r) z) := by
  have j : Lens.lands l T T (fun _ => 0) (fun _ => 1) z := by
    unfold Lens.lands
    simp only [one_mul,zero_add]
    exact joint_snd.eventually self_mem_nhdsWithin
  have p := Lens.moving (φ:=fun (D : E →L[ℝ] E) y => D y) k
    ((frame_cont h).tendsto.comp a) tendsto_const_nhds tendsto_const_nhds
    (by unfold Function.uncurry; fun_prop) j
  simpa only [one_mul,zero_add,change,Function.comp_def] using p

theorem converge (g : 0 < r) (a : Tendsto f l (𝓝 r))
    (m : lateral (frame r z.2) ∈ affineDomain) (h : RegularField T α U)
    (k : Fraction α) (p : 0 < T) (e : z ∈ slab T) (j : J) :
    Envelope l T α (fun i => carry (f i) b d U j) z := by
  let M := Lens.move (fun _ => 0) (fun _ => 1) (fun (D : E →L[ℝ] E) y => D y)
    (fun i => frame (f i))
  have u (c) : JetBound l T α (fun i y => slice b d U c (change (frame (f i)) y)) z := by
    have v : Second T α (slice b d U c) (change (frame r) z) := second m h e c
    have eq : (fun i y => slice b d U c (change (frame (f i)) y)) =
        Lens.via M (fun _ => slice b d U c) := by
      funext i y
      simp only [Lens.via,Function.comp_apply,M,Lens.move,Lens.Map.act,Lens.Map.clock,change,one_mul,zero_add]
    rw [eq]
    exact (varying g a T z k).jet ((stationary l v).bound k) k p
  exact (view_jet (A:=fun i => frame (f i))
    (F:=fun i c y => slice b d U c (change (frame (f i)) y)) p k
    ((frame_cont g).tendsto.comp a) u j).envelope

end Ricci5.CapLens
