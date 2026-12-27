import Ricci5.KummerB2Direction

/-! # Uniqueness among all smooth vertical fields, directly in the atlas -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {m n k : ℕ} {Ω ι Λ : Type*} {R r : ℝ}
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {U : Region Ω m} {S : Set Λ} {A : Atlas Λ ι V} {ν δ : ℝ}

namespace Marking
variable {M : Marking A Ω m}
variable {a : Ω → ℝ}
variable {c : Ω → Param m → ℝ}

open MeasureTheory
open Schauder.SecondOrder.Change
variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] {ρ : Radii a M.s}
  {P : M.Volumes U ρ Y}

namespace Geometry
variable (Q : Geometry P)

variable {B : M.Correction U} {w : Ω} {p : Param m}
  (s : Solved (a:=a) (ν:=ν) B c) (hp : p ∈ U.dom w)
  {Z : ι → X → X}

def Vertical (c : Ω → Param m → ℝ) (w : Ω) (p : Param m) (Z : ι → X → X) :=
  (Q.cover w).Vector (fun i => M.fibre c w i p) Z ∧
    ∀ i x, x ∈ ball (0:X) A.R → ContDiffAt ℝ ∞ (Z i) x

theorem Vertical.lower (g : M.Glue) (h : M.SmoothMetric U) (b : Scalar U a c)
    (hp : p ∈ U.dom w) (z : Q.Vertical c w p Z) :
    ∃ v, ∀ i x, x ∈ ball (0:X) A.R →
      M.cov w i v x = lowerField (M.fibre c w i p) (Z i) x := by
  let W i := lowerField (M.fibre c w i p) (Z i)
  have e i : M.W 1 w i = M.cov w i := by rw [Marking.W,Real.rpow_one,cov]
  have sm i j x (hx : x ∈ ball (0:X) A.R) :
      ContDiffAt ℝ ∞ (fun y => W i y j) x := by
    have a k : ContDiffAt ℝ ∞ (fun y => M.fibre c w i p y j k) x :=
      ((b.entries h j k).joint.smooth_x hp hx i).const_smul (M.s w i ^ 2)
    exact ContDiffAt.sum (s:=Finset.univ) fun k _ => (a k).mul (contDiffAt_pi.mp (z.2 i x hx) k)
  have pair i x (hx : x ∈ ball (0:X) A.R) k y (hy : y ∈ ball (0:X) A.R) :
      M.Pair w i x k y (W i x) (W k y) := by
    by_cases a : (Q.cover w).chart i x = (Q.cover w).chart k y
    · have u : (Q.cover w).chart i x ∈ (Q.cover w).patch k := ⟨y,hy,a.symm⟩
      have t : (Q.cover w).Tr i k x = y := by
        rw [Cover.Tr,Function.comp_apply,a,
          ((Q.cover w).chart k).left_inv ((Q.cover w).source _ hy)]
      obtain ⟨v,hv⟩ := Q.onto w k y hy (W k y)
      have d : W i x = pullForm ((Q.cover w).Tr i k) (W k) x :=
        (z.1.change _ _ _ hx u).2.self_of_nhds
      refine ⟨v,?_,by rw [e,hv]⟩
      rw [e,Q.form w _ _ _ hx u v,d,pullForm,pullForm,t,hv]
    exact Q.separate w i x hx k y hy a _ _
  obtain ⟨v,hv⟩ := g.weighted w 1 W sm pair
  exact ⟨v,fun i x hx => by rw [← e]; exact hv _ _ hx⟩

variable [FlatShape]
include s hp

theorem vertical (l) : Q.Vertical c w p (fun i => B.vector w i l p) :=
  ⟨Q.vector s.metric s.scalar hp s.bounds s.exponent_pos l,
    fun i x hx => s.bounds.smooth s.metric ρ s.exponent_pos w p hp i x hx l⟩

theorem unique_field (g : M.Glue) (sep : M.Separated) (l) (z : Q.Vertical c w p Z)
    (eq : ∀ i x, x ∈ ball (0:X) A.R →
      roughOne (M.fibre c w i p) (lowerField (M.fibre c w i p) (Z i)) x =
      bianchi (M.fibre c w i p) (ShiftedSlice.variation (M.fibre c w i) l p) x)
    (i x) (hx : x ∈ ball (0:X) A.R) :
    Z i x = B.vector w i l p x := by
  obtain ⟨v,hv⟩ := Vertical.lower Q g s.metric s.scalar hp z
  have r : M.Intrinsic c l w p v := by
    intro j y hy
    have t : M.cov w j v =ᶠ[𝓝 y] lowerField (M.fibre c w j p) (Z j) :=
      eventually_of_mem (isOpen_ball.mem_nhds hy) (hv j)
    rw [roughOne_germ _ t,eq j y hy]
  have u := (B.unique sep s.scalar s.metric w p hp l v).mp r
  have a := hv i x hx
  rw [u,map_smul] at a
  have m := s.scalar.fibre_pos (M:=M) w p hp i x hx
  apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
    m.det_pos.ne'.isUnit)
  exact a.symm.trans (B.lower _ _ _ _ _ _ hx).symm

end Geometry
end Marking
end Ricci5.Kummer.AxialGauge
