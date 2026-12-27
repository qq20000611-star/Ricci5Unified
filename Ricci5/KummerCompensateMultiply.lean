import Ricci5.KummerCompensateDefect

/-! # Exact commutator for rough sources under multiplication -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Compensate

open Kummer.AxisHeat Parametrix AtlasHeat Upgrade
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {f g : ℝ → Field} {A B' L : Field}

def correction (T : ℝ) (q : Coeff J) (i : Ix) (A F G H : Field) : Field :=
  forcing T q A F H - ds i A * G

theorem Defect.mul (a : Defect T α q i f F G H z)
    (b : Second T α A z) (r : Elliptic T α q z)
    (p : 0 < T) (k : Fraction α) (m : z ∈ slab T) :
    Defect T α q i (fun s => A * f s) (A*F) (A*G) (correction T q i A F G H) z := by
  have e := principal_local r b
  have c := cross_local r b.value
  have l := Converges.fixed right (b.value.zero.cont k)
  refine ⟨b.value.mul a.first,b.value.zero.mul a.rough,?_,?_,l.mul a.value,fun j => ?_,?_⟩
  · exact (((b.value.zero.mul a.rest).add (e.mul a.first.zero)).sub
      (Local.total fun j => (c j).mul (a.first.one j))).sub ((b.value.one i).mul a.rough)
  · filter_upwards [joint_snd.eventually b.smooth,a.smooth,
      joint_snd.eventually (show ∀ᶠ y in 𝓝[slab T] z, ContinuousWithinAt A (slab T) y from
        by
          obtain ⟨D,d,M,_,_,v⟩ := b.value.zero
          filter_upwards [eventually_eventually_nhdsWithin.mpr d,self_mem_nhdsWithin] with y s n
          exact (v.cont k.pos y (mem_of_mem_nhdsWithin n s)).mono_of_mem_nhdsWithin s)]
      with y x h t using ⟨x.mul h.1,t.mul h.2⟩
  · have w := Converges.fixed right ((b.value.one j).cont k)
    refine ((w.mul a.value).add (l.mul (a.space j))).congr ?_
      (dx_mul (b.value.near.self_of_nhdsWithin m) (a.first.near.self_of_nhdsWithin m) j).symm
    filter_upwards [joint_snd.eventually b.smooth,a.smooth] with y x h using (x.ds_mul h.1 j).symm
  have g := (diff_first k b.value i).mul (shifted i (a.rough.cont k))
  have u := (Converges.fixed right (e.cont k)).mul a.value
  have v := Converges.total fun j => (Converges.fixed right ((c j).cont k)).mul (a.space j)
  apply ((((l.mul a.equation).add u).sub v).sub g).congr _ rfl
  filter_upwards [joint_snd.eventually b.smooth,a.smooth,
    joint_snd.eventually self_mem_nhdsWithin] with y x h d
  simp only [Pi.sub_apply,q.principal_mul x h.1 p d,diff,Pi.mul_apply,Shifted]
  ring

end Ricci5.Compensate
