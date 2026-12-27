import Ricci5.KummerB3Representatives
import Ricci5.KummerB3Frechet

/-! # The marked period map as a function of the two-form density -/
noncomputable section
open Set Filter Topology Matrix
open scoped RealInnerProductSpace
namespace Ricci5.Kummer.Projection.Graph
open Ricci5.PeriodMoments.Harmonic
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : Submodule ℝ H}
  {e : I → H} {k : J → H}
  {L G : End H} {u : Matrix I J ℝ} {A : I → H} {B : J → H}


structure Output (I J H : Type*) where
  coord : Matrix I J ℝ
  self : I → H
  anti : J → H

def Output.Valid (P : Submodule ℝ H) (L G : End H) (e : I → H) (k : J → H)
    (r : Output I J H) :=
  Split P L G e k r.coord r.self r.anti

open Classical in
/-- Hilbert realization of the Hodge graph. Values away from positive
Hodge densities are immaterial. -/
def periods (P : Submodule ℝ H) (L : End H) (e : I → H) (k : J → H)
    (G : End H) : Output I J H :=
  if h : ∃ z, Output.Valid P L G e k z then h.choose else ⟨0,0,0⟩

variable [CompleteSpace H] [P.HasOrthogonalProjection]

theorem Signature.valid (s : Signature P L e k) (d : Density L G) (h : Elliptic G) :
    (periods P L e k G).Valid P L G e k := by
  obtain ⟨v,C,D,b⟩ := s.exists_split d h
  have ex : ∃ z, Output.Valid P L G e k z := ⟨⟨v,C,D⟩,b⟩
  rw [periods,dite_eq_left ex]
  exact ex.choose_spec

theorem Signature.frame (s : Signature P L e k) (d : Density L G) (h : Elliptic G) :
    Frame P e k G (periods P L e k G).coord (periods P L e k G).self
      (periods P L e k G).anti :=
  Split.frame s d (s.valid d h)

theorem Signature.unique (s : Signature P L e k) (d : Density L G) (h : Elliptic G)
    (a : Frame P e k G u A B) : periods P L e k G = ⟨u,A,B⟩ := by
  obtain ⟨hu,hA,hB⟩ := (s.frame d h).unique a h
  rw [← hu,← hA,← hB]

omit [CompleteSpace H] in
theorem elliptic_one : Elliptic (1 : End H) :=
  elliptic_near (by rw [sub_self,norm_zero]; norm_num)

omit [CompleteSpace H] in
theorem near_id {E : Type*} [TopologicalSpace E] {x : E} {g : E → End H}
    (sm : ContinuousAt g x) (e : g x = 1) : ∀ᶠ y in 𝓝 x, Elliptic (g y) := by
  have c := sm.sub (continuousAt_const (y := (1 : End H)))
  exact (show ∀ᶠ y in 𝓝 x, ‖g y-1‖ < 1/2 from
    c.norm (gt_mem_nhds (show ‖g x-1‖ < 1/2 by rw [e,sub_self,norm_zero]; norm_num))).mono
    fun _ h => elliptic_near h

theorem Signature.germ {g : ℝ → End H} (s : Signature P L e k)
    (d : ∀ᶠ t in 𝓝 0, Density L (g t)) (sm : ContinuousAt g 0) (eq : g 0 = 1) :
    Germ P e k g (fun t => (periods P L e k (g t)).coord)
      (fun i t => (periods P L e k (g t)).self i)
      (fun j t => (periods P L e k (g t)).anti j) 0 :=
  (d.and (near_id sm eq)).mono fun _ h => s.frame h.1 h.2

end Ricci5.Kummer.Projection.Graph

