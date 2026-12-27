import Ricci5.KummerB2Residue
import Ricci5.KummerB2Strong

/-! # A priori estimates for sections, secants and quadratic errors -/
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

variable {b : Fin m → Ω → Param m → V}

theorem term_bound (d : ∀ j, Spatial U A.R (M.field ν u j)) (j s) :
    Spatial U A.R (M.term ν u j s) := Uniform.jets (d _) _

theorem comm_bound (c : M.Coefficients U) (d : ∀ j, Spatial U A.R (M.field ν u j)) (j) :
    Uniform A.R (M.comm ν u j (U:=U)) :=
  Uniform.sum fun s => Uniform.mul (c j s 0).lipschitz (term_bound d j s).before

theorem err_bound (c : M.Coefficients U) (d : ∀ j, Spatial U A.R (M.field ν u j)) (j) :
    Uniform A.R (M.err ν u j (U:=U)) :=
  Uniform.sum fun s => Uniform.mul (c j s 1).second (term_bound d j s).before

variable [shape : FlatShape]

theorem Inside.control {I : Type*} (a : M.Inside U S) (z : A.ChartEstimate S ν)
    (t : I → U.Pt) (v : I → V)
    (f : IX → I × ι → X → ℝ) (df : ∀ j, Uniform A.R (f j))
    (eq : ∀ j (l : I) i x, x ∈ ball (0:X) A.R →
      M.W (ν+2) (t l).w i (M.L (t l).w (t l).p (v l)) x j = f j (l,i) x) (j) :
    Uniform A.R (fun y : I × ι => fun x => M.W ν (t y.1).w y.2 (v y.1) x j) := by
  let τ l := M.idx (t l).w (t l).p
  have h : ∀ l, τ l ∈ S := fun l => a _ _ (t l).mem
  have k : Controlled A.R (A.fields (ν+2) τ (fun l => A.op (τ l) (v l))) := by
    intro i
    refine (df i).congr ?_
    rintro ⟨l,s⟩ x hx
    simp only [Atlas.fields,τ,M.weighted]
    exact (eq i l s x hx).symm
  refine (z.control (v:=v) h k j).congr ?_
  rintro ⟨l,s⟩ x _
  simp only [Atlas.fields,τ,M.weighted]

theorem Inside.spatial (a : M.Inside U S) (z : A.ChartEstimate S ν)
    (h : ∀ j, Spatial U A.R (M.load ν u j)) (j) : Spatial U A.R (M.field ν u j) :=
  a.control z id (fun l => u l.w l.p) _ h (fun _ _ _ _ _ => rfl) j

theorem Inside.basic (a : M.Inside U S) (z : A.ChartEstimate S ν) (c : M.Coefficients U)
    (h : ∀ j, Basic U A.R (M.load ν u j)) (j) : Basic U A.R (M.field ν u j) := by
  have d := a.spatial z (u:=u) (fun j => (h j).values)
  refine ⟨d j,?_⟩
  have k := a.control z Region.Edge.right (quot u)
    (fun j t x => slope U (M.load ν u j) t x - M.comm ν u j t x)
    (fun j => Uniform.sub (h j).lipschitz (comm_bound c d j)) (M.quot_load ν u) j
  exact k.congr fun t x _ => M.quot_field ν u j t.1 t.2 x

theorem Inside.second (a : M.Inside U S) (z : A.ChartEstimate S ν) (c : M.Coefficients U)
    (h : ∀ j, Second U A.R (M.load ν u j) (da (M.load ν u j)))
    (d : ∀ j, Spatial U A.R (M.field ν u j))
    (db : ∀ l j, Spatial U A.R (M.field ν (b l) j)) (e : M.Linearized U ν u b) (j) :
    Second U A.R (M.field ν u j) (fun l => M.field ν (b l) j) := by
  have k := a.control z Region.Edge.right (residue u b) (fun j t x =>
      rem U (M.load ν u j) (da (M.load ν u j)) t x - M.err ν u j t x -
        ∑ l, t.1.dir l * M.comm ν (b l) j t x)
    (fun j => (Uniform.sub (h j) (err_bound c d j)).sub
      (Uniform.sum fun l => (Uniform.const (a:=fun t : U.Edge × ι => t.1.dir l)
        zero_le_one (fun t => t.1.dir_le l)).mul (comm_bound c (db l) j)))
    e.residue_load j
  exact k.congr fun t x _ => M.residue_field ν u b j t.1 t.2 x

end Marking
end Ricci5.Kummer.AxialGauge
