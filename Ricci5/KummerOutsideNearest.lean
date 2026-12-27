import Ricci5.KummerOutsideEverywhere
import Ricci5.KummerOuterTips
import Ricci5.KummerCapLensDomain

/-! # Physical points near any periodic exceptional line -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Outside

open Kummer Kummer.AxisHeat
open Kummer.AxisHeat.ProductLattice (tail)
open ProductAtlas
open Kummer.CanonicalForm (C2)
variable [FlatShape] {x y v : E} {t r s a T : ℝ} {p : Torus} {b : Tip}

variable {A B : Site} {u w : E} {P : FiveManifold} {g : G} {U F : Tensor}
open BaseMetric (lateral height)

variable {R D : J → Field} {j : J} {z : Y}

open AtlasHeat Parametrix
open Outer (aligned angles drive pulse)
variable {α c : ℝ} {n : ℕ}

variable {v₀ : Modes n}

variable {S : ℝ} {f : BaseMetric.Path} {c₀ : Collar.Fits S} {W : Tensor}
open Kummer.PeriodFrame (magnitude)
open ALE (Spin)

open Kummer.CanonicalForm Kummer.CapMetric CapRead
variable {q q' : C2} {d : Bool} {n₀ : ALE.Spin} {c₁ : Arc}

open Outer (physical)

def Above (x : E) (b : Tip) (q : C2) := foot x = halfPeriod b + Kummer.periods q

theorem Above.add (m : Above x b q) (y : E) :
    Above (x+y) b (q+lateral y) := by
  unfold Above at *
  rw [foot_add,m,foot_lat y,map_add,add_assoc]

theorem Above.rho (m : Above x b q) :
    ρ x ≤ Real.sqrt (flatNorm q) ∧ (Real.sqrt (flatNorm q) ≤ physical.ι →
      ρ x = Real.sqrt (flatNorm q)) := by
  have e : ρ x = ρ (flat (q,0)) := half b (by rw [foot_lat (flat _),lateral,flat.symm_apply_apply]; exact m)
  rw [e,←norm q 0,Real.sqrt_sq (norm_nonneg _),Outer.off_norm]
  refine ⟨?_,physical.chart _⟩
  simpa only [normal_zero,sub_zero] using! physical.upper (flat (q,0)) physical.marks.zero_mem

theorem closest (h : 0 < ρ x) : ∃ b q, Above x b q ∧ Real.sqrt (flatNorm q) ≤ 2*ρ x := by
  have k : ∃ v ∈ physical.marks, ‖normalPart x - normalPart v‖ < 2*ρ x := by
    by_contra! j
    have e : 2*ρ x ≤ ρ x := physical.lower j
    linarith
  obtain ⟨v,m,a⟩ := k
  have g : ρ v = 0 := physical.zero_iff _ |>.mpr ⟨v,m,0,by simp⟩
  obtain ⟨b,d,_⟩ := (Outer.physical_tips v).mp g
  refine ⟨b,lateral (x-v),?_,?_⟩
  · change halfPeriod b = foot v at d
    rw [Above,d,←foot_lat,foot_sub]; abel
  rw [←norm (lateral (x-v)) (height (x-v)),BaseMetric.split,Real.sqrt_sq
    (norm_nonneg _),Outer.off_norm,normal_sub]
  exact a.le

theorem Above.stem (m : Above x b q) (g : 0 < ρ x) (k : flatNorm q < coreRadius^2) :
    ∃ d, Stem x b q d := by
  by_cases h : q.1 = 0
  · refine ⟨true,g,m,?_,k⟩
    change q.2 ≠ 0
    intro u
    have v := g.trans_le m.rho.1
    simp [flatNorm,h,u] at v
  exact ⟨false,g,m,h,k⟩

end Ricci5.Outside
