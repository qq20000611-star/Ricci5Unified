import Ricci5.KummerOuterCaloric

/-! # Finite spatial multi-indices in each normal parity -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Outer

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
open Metric
variable {z y : Y} {x : E} {b c d C D M T : ℝ} {F G H : Field} {i : Dir} {w : Word}

variable {v : N} {n m : ℕ}

variable {U V : Tower}

abbrev Multi := Ix → ℕ
def weightOf (p : Multi) : ℕ := ∑ i, p i
def signOf (p : Multi) : ℝ := ∏ i, reflectSign i ^ p i
def Key (n : ℕ) (s : ℝ) := {p : Multi // weightOf p ≤ n ∧ s * signOf p = 1}

instance (n : ℕ) (s : ℝ) : Fintype (Key n s) := by
  have b (p : Key n s) (i : Ix) : p.val i ≤ n :=
    (Finset.single_le_sum (f:=p.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans p.property.1
  let g : Key n s → Ix → Fin (n+1) := fun p i => ⟨_, Nat.lt_succ_of_le (b p i)⟩
  have a : Function.Injective g := by
    intro p q h
    exact Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))
  exact Fintype.ofInjective g a

def multi (l : List Ix) : Multi := fun i => l.count i
def letters (l : List Ix) : Word := l.map some
def spell (p : Multi) : List Ix :=
  (Finset.univ : Finset Ix).toList.flatMap fun i => List.replicate (p i) i

theorem spelled (p : Multi) : multi (spell p) = p := by
  have a (l : List Ix) (j : Ix) : (l.flatMap fun i => List.replicate (p i) i).count j =
      p j * l.count j := by
    induction l with
    | nil => simp
    | cons i l h =>
      by_cases b : i = j <;> simp [h,List.count_replicate,b,mul_add,add_comm]
  ext j
  rw [multi,spell,a,List.count_eq_one_of_mem (Finset.nodup_toList _) (by simp),mul_one]

theorem weight_multi (l : List Ix) : weightOf (multi l) = degree (letters l) := by
  induction l with
  | nil => simp [weightOf,multi,letters]
  | cons i l h =>
    simp only [weightOf,multi,letters,List.count_cons,beq_iff_eq,Finset.sum_add_distrib,
      List.map_cons,degree_cons,cost] at *
    simp [h,add_comm]

theorem sign_multi (l : List Ix) : signOf (multi l) = inversion.char (letters l) := by
  induction l with
  | nil => simp [signOf,multi,letters,Motion.char]
  | cons i l h =>
    have e (j : Ix) : reflectSign j ^ (if i = j then 1 else 0 : ℕ) =
        if i = j then reflectSign j else 1 := by split <;> simp
    simp only [signOf,multi,letters,List.count_cons,beq_iff_eq,pow_add,e,Finset.prod_mul_distrib,
      List.map_cons,Motion.char] at *
    simp [h,Motion.sign,inversion,mul_comm]

theorem spell_perm (l : List Ix) : (letters (spell (multi l))).Perm (letters l) :=
  List.Perm.map some (List.perm_iff_count.mpr (fun i => congrFun (spelled (multi l)) i))

end Ricci5.Outer
