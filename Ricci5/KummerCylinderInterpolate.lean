import Ricci5.KummerCylinderInterior

/-! # Compact interpolation below the endpoint exponent -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Cylinder

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} {l : Filter I} {f g h : I → Field} {r R : ℝ}

variable {m : Mask z r R}
open AtlasHeat

variable {β : ℝ}

theorem gain_power (M : ℝ) (b : α < β) (p : 0 < ε) :
    ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ → M * h^β ≤ ε * h^α := by
  have v := sub_pos.mpr b
  have t : ContinuousAt (fun h : ℝ => M * h^(β-α)) 0 :=
    continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr v.le))
  obtain ⟨δ,w,g⟩ := Metric.mem_nhds_iff.mp (t.eventually (ge_mem_nhds
    (show M * (0:ℝ)^(β-α) < ε by simpa [Real.zero_rpow v.ne'])))
  refine ⟨δ,w,fun h u d => ?_⟩
  have a : M * h^(β-α) ≤ ε := g (show h ∈ ball 0 δ by
    simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos u])
  have e := mul_le_mul_of_nonneg_right a (show 0 ≤ h^α by positivity)
  rwa [mul_assoc,←Real.rpow_add u,sub_add_cancel] at e

theorem interpolate (a : 0 < α) (b : α < β) (d : UniformlyZero l f D)
    (c : ∀ᶠ n in l, Osc D (f n) β M) : Shrinks l α f D := by
  intro ε v
  obtain ⟨δ,w,u⟩ := gain_power M b v
  filter_upwards [d _ v,d _ (show 0 < ε * δ^α / 2 by positivity),c] with n q i j
  refine ⟨q,?_⟩
  intro x e y h r t l
  rcases lt_or_ge r δ with g | g
  · exact (j e h t l).trans (u r t g)
  exact (abs_sub _ _).trans ((add_le_add (i _ h) (i _ e)).trans
    ((add_halves _).trans_le (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow w.le g a.le) v.le)))

theorem Fades.interpolate (p : Fades l T f z) (h : Controlled l T β f z)
    (a : 0 < α) (b : α < β) : StrongDecay l T α f z := by
  obtain ⟨D,d,c⟩ := p
  obtain ⟨V,v,M,_,e⟩ := h
  refine ⟨_,inter_mem d v,Cylinder.interpolate (M:=M) a b (c.restrict inter_subset_left) ?_⟩
  exact e.mono fun _ g => g.2.restrict inter_subset_right

end Ricci5.Cylinder
