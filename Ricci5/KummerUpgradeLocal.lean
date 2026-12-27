import Ricci5.KummerUpgradeTransport

/-! # Interior and homogeneous initial-face regularity with no frozen-coordinate assumption -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Upgrade

open Kummer.AxisHeat Parametrix AtlasHeat
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {I : Type*} {l : Filter I} {f g : I → Field}

def Start (l : Filter I) (T : ℝ) (f : I → Field) (z : Y) :=
  ∀ᶠ p in joint l T z, p.2.1 = 0 → f p.1 p.2 = 0

theorem Start.inside (h : 0 < z.1) : Start l T f z := by
  have u : ∀ᶠ y in 𝓝[slab T] z, 0 < y.1 :=
    mem_nhdsWithin_of_mem_nhds (continuousAt_fst (lt_mem_nhds h))
  filter_upwards [joint_snd.eventually u] with p e q using (e.ne' q).elim

theorem normalized [l.NeBot] (k : Fraction α) (p : 0 < T) (h : z ∈ slab T)
    (a : ∀ᶠ y in 𝓝[slab T] z, Data l T α q f F G y)
    (d : Start l T f z) (e : ∀ i j, q.excess i j z = 0) : Second T α F z ∧ q.principal T F z = G z := by
  obtain ⟨U,u,W,w,r⟩ := Filter.mem_prod_iff.mp d
  have b : 0 < T+1 := by positivity
  obtain ⟨s,x,m⟩ := choose_box k b h (a.mono fun _ e => e.elliptic) e
    (a.and (show ∀ᶠ y in 𝓝[slab T] z, y ∈ W from w))
  apply x.gain k p b (by nlinarith) (fun y j => (m y j).1) _ h
  filter_upwards [u] with i q y j
  exact r (show (i,y) ∈ U ×ˢ W from ⟨q,(m y j).2⟩)

theorem upgrade [l.NeBot] (k : Fraction α) (p : 0 < T) (h : z ∈ slab T)
    (a : ∀ᶠ y in 𝓝[slab T] z, Data l T α q f F G y)
    (d : Start l T f z) : Second T α F z ∧ q.principal T F z = G z := by
  obtain ⟨L,r⟩ := normalize (a.self_of_nhdsWithin h).elliptic.1
  let y := change L z
  let f' := fun i => f i ∘ change L.symm
  have x : y ∈ slab T := h
  have c : ∀ᶠ w in 𝓝[slab T] y, Data l T α (q.transform L) f'
      (F ∘ change L.symm) (G ∘ change L.symm) w := by
    have m := change_lim (T:=T) (z:=y) (g:=L.symm) L.symm.continuous.continuousAt
    rw [show change L.symm y = z from change_inv L z] at m
    filter_upwards [m.eventually a,self_mem_nhdsWithin] with w u t using u.transform L k t
  have i : Start l T f' y := by
    have m := joint_map L.symm (l:=l) (T:=T) (z:=y)
    rw [show change L.symm y = z from change_inv L z] at m
    exact m.eventually d
  have v : ∀ i j, (q.transform L).excess i j y = 0 := by
    intro i j
    simp only [Coeff.excess,Coeff.transform,y,change_inv]
    exact sub_eq_zero.mpr (r i j)
  have q' := normalized k p x c i v
  have e := q'.1.comp (g:=L) (z:=z) k L.contDiff.contDiffAt
  have u : Second T α F z := by simpa only [Function.comp_apply,change_inv] using e
  refine ⟨u,?_⟩
  have w := q'.2
  have b : Smooth T F (change L.symm y) := by
    rw [show change L.symm y = z from change_inv L z]
    exact u.smooth.self_of_nhdsWithin h
  rw [principal_change L b,Function.comp_apply,show change L.symm y = z from change_inv L z] at w
  exact w

end Ricci5.Upgrade
