import Ricci5.KummerUpgradeJoint

/-! # Comparison identifies a locally approximated solution without any estimates on its top derivatives -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Upgrade

open Kummer.AxisHeat Parametrix AtlasHeat
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {I : Type*} {l : Filter I} {f g : I → Field}

theorem compact_error (c : IsCompact D) (d : D ⊆ slab T) (h : ∀ z ∈ D, Converges l T f F z)
    (a : ContinuousOn F D) (e : 0 < ε) :
    ∀ᶠ i in l, ∀ y ∈ D, |f i y-F y| ≤ ε := by
  have w (z) (j : z ∈ D) : ∀ᶠ p in l ×ˢ 𝓝[D] z, |f p.1 p.2 - F p.2| ≤ ε := by
    have b : Tendsto (Function.uncurry f) (l ×ˢ 𝓝[D] z) (𝓝 (F z)) :=
      (show Tendsto _ _ _ from h z j).mono_left (Filter.prod_mono le_rfl (nhdsWithin_mono _ d))
    have q := (b.sub ((a z j).tendsto.comp tendsto_snd)).abs
    exact q.eventually (ge_mem_nhds (by simpa using e))
  refine c.induction_on (p:=fun S => ∀ᶠ i in l, ∀ y ∈ S, |f i y-F y| ≤ ε)
    (by simp) (fun _ _ u v => v.mono (fun _ b _ h => b _ (u h))) ?_ ?_
  · intro A B u v
    filter_upwards [u,v] with i a b y j using j.elim (a y) (b y)
  intro x m
  obtain ⟨A,a,S,s,r⟩ := Filter.mem_prod_iff.mp (w x m)
  refine ⟨S,s,?_⟩
  filter_upwards [a] with i b y n using r (show (i,y) ∈ A ×ˢ S from ⟨b,n⟩)

theorem identify [l.NeBot] (d : Adapted T q) (t : 0 < T)
    (s : Trial T G) (e : EqOn (q.principal T G) H (slab T)) (a : ContinuousOn H D)
    (c : IsCompact D) (u : D ⊆ slab T)
    (k : ∀ᶠ i in l, Trial T (f i))
    (r : ∀ z ∈ D, Converges l T (fun i => q.principal T (f i)) H z)
    (b : ∀ᶠ i in l, ∀ z ∈ slab T, z ∉ D → q.principal T (f i) z = H z)
    (h : ∀ z ∈ slab T, Tendsto (fun i => f i z) l (𝓝 (F z))) : EqOn F G (slab T) := by
  intro z x
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply le_of_forall_gt_imp_ge_of_dense
  intro ε v
  have p : 0 < ε/T := div_pos v t
  apply le_of_tendsto ((h z x).sub_const (G z)).abs
  filter_upwards [k,compact_error c u r a p,b] with i y w m
  apply le_trans _ (div_mul_cancel₀ ε t.ne').le
  apply Trial.compare t d y s p.le _ x
  intro z j
  rw [e j]
  by_cases i' : z ∈ D
  · exact w z i'
  rw [m _ j i',sub_self,abs_zero]; exact p.le

end Ricci5.Upgrade
