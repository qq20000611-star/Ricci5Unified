import Ricci5.KummerAtlasHeatChain

/-! # Local parabolic C²⁺ᵅ regularity in every frame of the atlas -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.AtlasHeat

open Kummer.AxisHeat Parametrix
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {X : Type*} [TopologicalSpace X] {J : Type*}

variable [Fintype J] {S : Atlas X J T α} {a b : Frame X J}
  {p : ℝ × X} {u v : Section X J}

def StrongAt (T α : ℝ) (a : Frame X J) (u : Section X J) (p : ℝ × X) :=
  ∀ c, Second T α (a.view u c) (a.map p)

theorem StrongAt.transfer (k : Fraction α) (t : 0 < T)
    (i : a ∈ S.frames) (j : b ∈ S.frames) (f : p ∈ a.map.source)
    (g : p ∈ b.map.source) (h : StrongAt T α b u p) : StrongAt T α a u p := by
  have l : a.map.symm (a.map p) ∈ b.map.source := by rwa [a.map.left_inv f]
  obtain ⟨d,r⟩ := S.smooth a i b j _ (a.target.mp (a.map.map_source f)) (b.source.mp l)
  intro c
  have w (e : J) : Second T α (fun y => a.matrix b c e y.2 *
      b.view u e (change (a.between b) y)) (a.map p) := by
    have q : ContDiffAt ℝ 3 (fun y : Y => a.matrix b c e y.2) (a.map p) :=
      ((r c e).comp _ contDiffAt_snd).of_le (by simp)
    have m := h e
    rw [←a.convert_at b f] at m
    exact (Second.c3 k t q).mul (m.comp k (d.of_le (by simp))) t
  apply (Second.total t w).congr
  filter_upwards [(a.map.continuousAt_symm (a.map.map_source f)) (b.map.open_source.mem_nhds l)]
    with y o
  exact (a.change_view b o u c).symm

variable [T2Space X]

theorem Patch.strong (v : Patch S B) (x : a ∈ S.frames) (c : J) (k : Fraction α)
    (t : 0 < T) (b : p ∈ a.map.source) (f : Par T V 2 α M) (n : 0 ≤ M) :
    StrongAt T α a (v.atom c (V [])) p := by
  by_cases w : p ∈ v.carrier
  · have j := (v.carrier_mem w).1
    apply StrongAt.transfer k t x v.frame b j
    intro d
    have g := Second.c3 (z:=v.a.map p) k t ((v.basis_smooth c d).contDiffAt.of_le (by simp))
    exact (g.mul (Tower.second k f n t) t).congr
      (v.recover j (fun d => v.basis c d * V []) d).symm
  intro d
  exact (Second.const 0).congr (v.other b w (f:=fun d => v.basis c d * V [])
    (fun _ j e => mul_eq_zero_of_left (v.basis_zero c e j).eq_of_nhds _) d).symm

def Strong (S : Atlas X J T α) (u : Section X J) :=
  ∀ a ∈ S.frames, ∀ p ∈ zone T X, p ∈ a.map.source → StrongAt T α a u p

theorem Cover.strong (c : Cover S B) (k : Fraction α) (t : 0 < T)
    {U : c.Index → Tower} (q : Control T α M U) : Strong S (c.build U) := by
  intro a x p _ b d
  have e (i : c.Index) := i.1.val.strong x i.2 k t b (q.par i) q.nn d
  apply (Second.total t e).congr
  filter_upwards with y
  simp [Cover.build,Cover.decode,Frame.view,Finset.sum_apply]

theorem schauder [CompactSpace X] (e : Coherent S) (k : Fraction α) (t : 0 < T)
    (f : Cover.Forcing S u) : ∃ v, Solution S u v ∧ Strong S v := by
  have p : 0 < T+1 := by positivity
  obtain ⟨c⟩ := cover S k p
  obtain ⟨U,_,q,a⟩ := c.solve e k t p (by nlinarith) f
  exact ⟨_,a,c.strong k t q⟩

end Ricci5.AtlasHeat
