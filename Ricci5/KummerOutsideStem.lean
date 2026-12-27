import Ricci5.KummerOutsideHeat
import Ricci5.KummerCapReadSite

/-! # Lifting an arbitrary regular point of the cone into a genuine affine chart -/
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

structure Stem (x : E) (b : Tip) (q : C2) (d : Bool) : Prop where
  pos : 0 < ρ x
  shift : foot x = halfPeriod b + Kummer.periods q
  lead_ne : lead d q ≠ 0
  small : flatNorm q < coreRadius^2

namespace Stem
variable (h : Stem x b q d)
include h

theorem inside : encodeFlat d q ∈ affineDomain :=
  show radiusSq (encodeFlat d q) < coreRadius^2 from
    ((encode_pullbacks d h.lead_ne).1).trans_lt h.small

theorem present : project x = realPoint b d (encodeFlat d q) (x 0) := by
  refine Prod.ext (eq_of_regular_blowdown ((positive _).mp h.pos) ?_) rfl
  rw [actual _ _ h.inside]
  have k := ChartIndex.blowdown_param (.cap b d) (⟨encodeFlat d q,h.inside⟩ : affineDomain)
  change blowdown (chartParam b d _) = flatParam b d (encodeFlat d q) at k
  rw [k,flatParam_encode _ _ _ h.lead_ne,←h.shift]
  exact blowdown_lift _ _

theorem placed (_k : x 0 ∈ c₁.map.target) :
    (site b d c₁).chart.symm (flat (encodeFlat d q,x 0)) = project x :=
  (realPoint_eq _ _ _ _ _).trans h.present.symm

theorem mem (k : x 0 ∈ c₁.map.target) : project x ∈ (site b d c₁).chart.source :=
  h.present.symm ▸ entry b d h.inside k

theorem chart (k : x 0 ∈ c₁.map.target) :
    (site b d c₁).chart (project x) = flat (encodeFlat d q,x 0) := by
  rw [←h.placed k,(site b d c₁).chart.right_inv (place b d h.inside k)]

end Stem

end Ricci5.Outside
