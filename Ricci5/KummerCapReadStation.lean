import Ricci5.KummerCapReadDerivative

/-! # Restriction to parallel axial lines is nonexpanding in parabolic distance -/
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

def station (p : C2) (y : Y) : Y := (y.1,flat (p,height y.2))

theorem angle_line (r : ℝ) : flat (0,r) = r • e 0 := by
  have q : flat (0,1) = e 0 := by
    rw [← HeatGauge.eu_axis]
    apply congrArg HeatGauge.eu
    funext i
    fin_cases i <;> rfl
  rw [← q,← map_smul]
  simp

theorem contraction (p : C2) (h : Near z y r) : Near (station p z) (station p y) r := by
  refine ⟨?_,h.time⟩
  change ‖flat (p,height y.2)-flat (p,height z.2)‖ ≤ r
  rw [←map_sub,Prod.mk_sub_mk,sub_self,angle_line,norm_smul,norm_e,mul_one]
  exact (PiLp.norm_apply_le (y.2-z.2) 0).trans h.space

theorem joint : Continuous (fun x : C2 × Y => station x.1 x.2) := by
  unfold station height
  fun_prop

theorem germ (u : Uniform L α f (station p z)) :
    Transverse.Germ L α (fun q a y => f a (station q y)) p z := by
  obtain ⟨D,d,M,m,b⟩ := u
  obtain ⟨U,v,h⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp d
  have e := joint.continuousAt (x:=(p,z)) v
  rw [nhds_prod_eq] at e
  obtain ⟨P,q,V,l,t⟩ := mem_prod_iff.mp e
  refine ⟨_,q,_,mem_nhdsWithin_of_mem_nhds l,_,m,fun x i a => ?_⟩
  have g : MapsTo (station x) (V ∩ slab (L.time a)) (D ∩ slab (L.time a)) :=
    fun y j => ⟨h ⟨t (show (x,y) ∈ P ×ˢ V from ⟨i,j.1⟩),L.sub a j.2⟩,j.2⟩
  exact ⟨fun _ w => (b a).1 _ (g w),fun _ k _ n _ r c =>
    (b a).2 (g k) (g n) r (contraction _ c)⟩

theorem restrict (h : Uniform L α f z) (a : ι) : Local (L.time a) α (f a) z := by
  obtain ⟨D,d,M,m,b⟩ := h
  exact ⟨_,inter_mem (nhdsWithin_mono _ (L.sub a) d) self_mem_nhdsWithin,_,
    mul_nonneg m (L.nn a),b a⟩

end Ricci5.CapRead
