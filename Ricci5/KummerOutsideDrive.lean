import Ricci5.KummerOutsidePulse

/-! # Actual compact source with half-lattice symmetry and zero late forcing -/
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

def control (r a T : ℝ) (n : ℕ) : Modes n →ₗ[ℝ] Tensor :=
  descend.comp (input r a T n)

structure Fits (r : ℝ) : Prop where
  pos : 0 < r
  small : 2*r < Outer.physical.ι

theorem fits : ∀ᶠ r in 𝓝[>] (0:ℝ), Fits r := by
  filter_upwards [self_mem_nhdsWithin,Ioo_mem_nhdsGT (half_pos Outer.physical.injective)] with r m h
  exact ⟨m,by linarith [h.2]⟩

theorem admissible (d : Fits r) (k : Fraction α) (v : Modes n) (a T L : ℝ) :
    Forcing L α (control r a T n v) := by
  refine (periodic r a T v).source (fun j => ?_) d.pos (fun x l t => ?_) k L
  · exact ((gate_smooth d.pos d.small).comp contDiff_snd).mul (smooth_base a T v j)
  funext j
  change gate r x * base a T v j (t,x) = 0
  rw [gate_inside d.pos l.le,zero_mul]

theorem symmetric (r a T : ℝ) (v : Modes n) : ProductAtlas.Symmetric (control r a T n v) :=
  (periodic r a T v).symmetric

theorem view (r a T : ℝ) (v : Modes n) (h : 0 < ρ x) (j : J) (t : ℝ) :
    observe (control r a T n v) j (t,x) = gate r x * base a T v j (t,x) :=
  congrFun ((periodic r a T v).up h t) j

theorem stop (h : 0 < T) (u : t ∉ Icc (T/4) (T/2)) (r a : ℝ) (v : Modes n) (P : FiveManifold) :
    control r a T n v (t,P) = 0 := by
  have l : A6.Time.Ramp 0 T (T/4) (T/2) := ⟨by linarith,by linarith,by linarith⟩
  by_cases m : blowdown P.1 ∈ Kummer.regular
  · obtain ⟨x,k,rfl⟩ := project_onto P m
    apply (frame x).injective
    rw [map_zero]
    funext j
    change observe (control r a T n v) j (t,x) = 0
    rw [view _ _ _ _ k,base,pulse,l.support u,zero_mul,mul_zero]
  exact exceptional m (input r a T n v) t

end Ricci5.Outside
