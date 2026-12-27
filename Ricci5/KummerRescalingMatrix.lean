import Ricci5.KummerRescalingProfile

/-! # Recovering tensor components under a moving change of basis -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Rescaling

open Kummer.AxisHeat ProductAtlas AtlasHeat Parametrix Cylinder Upgrade Optics
variable {I : Type*} {l : Filter I} {T α : ℝ} {x : E} {z : Y} {b : Bool}
variable {P V W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {F : I → E → V} {G : I → E → W} {v : V} {w : W} {d : I → V} {k : V → W}

variable {A : I → E → End} {B : End} {U : J → I → Field}

theorem Profile.jet {F : I → E → ℝ} {s : ℝ} (h : Profile l z.2 F s)
    (t : ℝ) (e : Fraction α) : JetBound l t α (fun i y => F i y.2) z := by
  cases h with
  | mk φ d f => exact Lens.static_jet t e d f

theorem Profile.entry (h : Profile l x A B) (i j : Ix) :
    Profile l x (fun n y => A n y (e i) j) (B (e i) j) :=
  h.comp (k:=fun D : End => D (e i) j) (by
    exact (EuclideanSpace.proj j : E →L[ℝ] ℝ).contDiff.contDiffAt.comp _
      (contDiffAt_id.clm_apply contDiffAt_const))

theorem matrix (k : Fraction α) (t : 0 < T) (h : Profile l z.2 A B)
    (g : ∀ j, Good l T α z b (U j)) (j : J) :
    Good l T α z b (fun n y => assign (A n y.2) (fun i => U i n y) j) := by
  simp only [assign,LinearMap.coe_mk,AddHom.coe_mk,value_sum]
  apply Good.total t
  intro i
  apply Good.total t
  intro m
  have d := (g (key i m)).mul ((h.entry j.val.2 m).jet T k) k t
  apply (d.mul ((h.entry j.val.1 i).jet T k) k t).congr
  filter_upwards with y
  exact congrArg (_ * ·) (mul_comm _ _)

end Ricci5.Rescaling
