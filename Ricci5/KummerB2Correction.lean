import Ricci5.KummerB2Overlap
import Ricci5.KummerB2Parameters

/-! # Smooth vertical corrections from the actual marked Bianchi source -/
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
variable {M : Marking A Ω m} {u v : Ω → Param m → V}
variable {a : Ω → ℝ}
variable {c : Ω → Param m → ℝ}

structure Correction (M : Marking A Ω m) (U : Region Ω m) where
  b : Fin m → Ω → Param m → V
  equation : ∀ l, M.Represents U l (M.image (b l))
  injective : ∀ w p, p ∈ U.dom w → Function.Injective (M.L w p)

def rescale (a : Ω → ℝ) (ν : ℝ) (v : Ω → Param m → V) (w : Ω) (p : Param m) :=
  (a w ^ (1+ν))⁻¹ • v w p

theorem rescale_field (r : Radii a M.s) (ν : ℝ) (u : Ω → Param m → V)
    (j w p i x) :
    M.field ν (rescale a ν u) j w p i x = M.read w i (u w p) x j / speed a M.s ν w i := by
  simp only [field,W,rescale,LinearMap.smul_apply,map_smul,Pi.smul_apply,smul_eq_mul,speed]
  have x₀ := Real.rpow_pos_of_pos (r.pos w) (1+ν)
  have s₀ := Real.rpow_pos_of_pos (r.spos w i) ν
  field_simp

theorem Represents.rescale_load {l : Fin m} (e : M.Represents U l (M.image u))
    (r : Radii a M.s) (ν : ℝ) (j) :
    OnRegion U A.R (M.load ν (rescale a ν u) j)
      (fun w p i x => M.source l w p i x j / target a M.s ν w i) := by
  rintro ⟨t,i⟩ x hx
  have p := r.pos t.w
  have s := r.spos t.w i
  simp only [sample,load,field,image,rescale,W,LinearMap.smul_apply,map_smul,Pi.smul_apply,
    smul_eq_mul,← e t.w t.p t.mem i x hx,target,power,Real.div_rpow p.le s.le]
  rw [show ν+2=1+ν+1 by ring,Real.rpow_add_one s.ne']
  field_simp

variable [shape : FlatShape]
theorem Inside.correction (t : M.Inside U S) (z : A.Solvable S) (g : M.Glue)
    (e : M.Changes U) (h : M.Inputs U a) (r : Radii a M.s) :
    Nonempty (M.Correction U) := by
  obtain ⟨B,b⟩ := t.exists_linear z
  choose f hf using e.section_exists g h r
  refine ⟨fun l w p => B w p (f l w p),?_,fun w p hp => (z.bijective _ (t _ _ hp)).1⟩
  intro l w p hp i x hx
  unfold image
  rw [(b w p hp _ _).mpr rfl]
  exact hf l w p hp i x hx

namespace Correction
variable (B : M.Correction U)

theorem bound (t : M.Inside U S) (z : A.Solvable S) (g : M.Glue)
    (h : M.Inputs U a) (r : Radii a M.s) (v : ν ∈ Ioo (0:ℝ) 2) (l j) :
    Rated U A.R (speed a M.s ν) (fun w p i x => M.read w i (B.b l w p) x j) := by
  have k (i) : Mixed U A.R (M.load ν (rescale a ν (B.b l)) i) :=
    Mixed.congr (h.source_target r v.2 l i) ((B.equation l).rescale_load r ν i).symm
  have d := t.inverse z h.metric.coefficients g v k j
  exact d.congr fun _ _ _ => rescale_field r _ _ _ _ _ _ _

end Correction
end Marking
end Ricci5.Kummer.AxialGauge
