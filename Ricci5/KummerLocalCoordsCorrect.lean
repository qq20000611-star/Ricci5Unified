import Ricci5.KummerLocalCoordsSource

/-! # A local heat corrector with arbitrarily small gradient at the chosen point -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.LocalCoords

open Kummer.AxisHeat Parametrix Upgrade Compensate HeatJet Bochner Bootstrap HeatChange
open AtlasHeat hiding Square
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {b : Ix → Field} {r : ℝ} {φ : Ix → Field}

theorem choose_radius (s C : ℝ) (w : 0 < s) (k : Fraction α) (e : 0 < ε) :
    ∃ r ∈ Ioc (0:ℝ) 1, r^2 < s ∧ C*r^α < ε := by
  have h : ContinuousAt (fun r : ℝ => C*r^α) 0 :=
    continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr k.pos.le))
  have d : ∀ᶠ r in 𝓝 (0:ℝ), r^2 < s :=
    (continuousAt_id.pow 2) (gt_mem_nhds (by simpa))
  have a : ∀ᶠ r in 𝓝 (0:ℝ), C*r^α < ε :=
    h (gt_mem_nhds (by simpa [Real.zero_rpow k.pos.ne']))
  exact (show ∀ᶠ r in right, r ∈ Ioc (0:ℝ) 1 ∧ r^2 < s ∧ C*r^α < ε from
    Eventually.and (Ioc_mem_nhdsGT zero_lt_one) (mem_nhdsWithin_of_mem_nhds (d.and a))).exists

theorem Global.correct (g : Global T α B q b) (m : slab T ∈ 𝓝 z) (w : 0 < z.1)
    (s : Good T α F) (e : 0 < ε) :
    ∃ G : Field, (∀ y, Second T α G y) ∧ (∀ j, |ds j G z| < ε) ∧
        ∀ᶠ y in 𝓝 z, q.principal T G y = F y + advect b G y := by
  have l := mem_of_mem_nhds m
  have t : 0 < T := w.trans_le l.2
  obtain ⟨C,_,f⟩ := g.inverse
  obtain ⟨M,p,a,c⟩ := Ready.bounded s g.frac
  obtain ⟨r,d,j,h⟩ := choose_radius _ (C*(3*M)) w g.frac e
  let v := z.1-r^2
  have b₀ : v ∈ Icc 0 T := ⟨sub_nonneg.mpr j.le,(sub_le_self _ (sq_nonneg _)).trans l.2⟩
  have o := ramp_source v d.1 d.2 g.frac p a c
  obtain ⟨u,n,q₀,_⟩ := f o
  refine ⟨u () [],fun _ => Tower.second g.frac (n.par ()) n.nn t,fun i => ?_,?_⟩
  · have x : ∀ y ∈ slab v, extend T (ramp v r * F) y = 0 := fun y y₀ => by
      rw [ext_eq _ (shrink b₀.2 y₀),Pi.mul_apply,ramp_off y₀,zero_mul]
    have v₁ : |z.1-v| ≤ r^2 := by unfold v; rw [sub_sub_cancel,abs_of_nonneg (sq_nonneg _)]
    refine (g.gradient n q₀ l b₀ x d.1 v₁ i).trans_lt ?_
    rw [Real.rpow_add d.1,Real.rpow_one]
    exact lt_of_eq_of_lt (by have := d.1.ne'; field_simp) h
  filter_upwards [m,ramp_on d.1] with y y₀ x
  rw [actual g.frac t n q₀ y₀,ext_eq _ y₀,Pi.mul_apply,show ramp v r y = 1 from x,one_mul]

end Ricci5.LocalCoords
