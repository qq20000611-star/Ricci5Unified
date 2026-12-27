import Ricci5.KummerB2Ellipticity
import Ricci5.KummerFrameOriginal
import Ricci5.KummerOnBallTools

/-! # The smooth metric bounds imply all the local Schauder tests -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {Ω Λ : Type*} {R r α : ℝ} {f g : Ω → X → ℝ} {n m : ℕ}

variable {G : Ω → X → Mx} {A : Ω → X → Coeff} {u v F : Ω → X → X}

open Schauder Schauder.SecondOrder

theorem OnCube.box {C s : ℝ} {p : X} (h : OnCube r half f C) (w)
    (hs : 0 ≤ s) (su : s ≤ 1) (e : closedBall p s ⊆ closedBall 0 r) :
    Box (closedBall p s) s half (f w) C := by
  refine ⟨h.nn,fun x hx => h.value w x (e hx),?_⟩
  intro x hx y hy
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.rpow_le_one hs su
    (by norm_num [half]))).trans (h.osc w x (e hx) y (e hy))

theorem ChartMetric.connection (h : ChartMetric R G) (hr : r ∈ Ioo (0:ℝ) R) :
    ∃ L ≥ 0, ∀ w p s, 0 ≤ s → s ≤ 1 → closedBall p s ⊆ closedBall (0:X) r →
    ConnectionBounds (G w) 1 (closedBall p s) s half L := by
  obtain ⟨B,b,t⟩ := Bounded.finite (fun ij : IX × IX =>
    (h.inverse ij.1 ij.2 0).basic) hr
  obtain ⟨C,_,v⟩ := Bounded.finite (fun u : IX × IX × IX =>
    (h.gamma u.1 u.2.1 u.2.2 0).basic) hr
  obtain ⟨D₁,_,q⟩ := Bounded.finite (fun u : IX × IX × IX × IX =>
    ((h.gamma u.1 u.2.1 u.2.2.1).derivative u.2.2.2 0).basic) hr
  let L := max B (max C D₁)
  have r₁ : B ≤ L := le_max_left _ _
  have r₂ : C ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have r₃ : D₁ ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨L,b.trans r₁,?_⟩
  intro w p s hs su e
  constructor
  · intro i k
    simp only [one_mul]
    exact ((t (i,k)).mono r₁).box w hs su e
  · exact fun l i k => ((v (l,i,k)).mono r₂).box w hs su e
  · exact fun l i k j => ((q (l,i,k,j)).mono r₃).box w hs su e

def Values (R : ℝ) (u : Ω → X → X) := ∀ j, Val R (fun w x => u w x j)
def Forcing (R : ℝ) (F : Ω → X → X) := ∀ j, Bounded R half (fun w x => F w x j)

theorem Satisfies.tests (h : Satisfies R G u F) (g : ChartMetric R G)
    (k : Regular R u) (b : Values R u) (a : Forcing R F) {p : X} (hp : p ∈ ball (0:X) R) :
    ∃ s U J L : ℝ, 0 < s ∧ ∀ w,
      RoughChart (G w) (u w) 1 (ball 0 R) p s half U J L := by
  obtain ⟨r,hr,k₁⟩ := exists_between (mem_ball.mp hp)
  have fit : r ∈ Ioo (0:ℝ) R := ⟨dist_nonneg.trans_lt hr,k₁⟩
  obtain ⟨s,hs,inc⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (isOpen_ball.mem_nhds (mem_ball.mpr hr))
  have t : 0 < min s 1 := lt_min hs one_pos
  have e : closedBall p (min s 1) ⊆ closedBall (0:X) r :=
    (closedBall_subset_closedBall (min_le_left _ _)).trans (inc.trans ball_subset_closedBall)
  have er := e.trans (closedBall_subset_ball k₁)
  obtain ⟨U,hu,l⟩ := Val.finite b fit
  obtain ⟨J,_,q⟩ := Bounded.finite a fit
  obtain ⟨L,_,v⟩ := g.connection fit
  refine ⟨_,U,J,L,t,fun w =>
    ⟨⟨t,hu,isOpen_ball,er,fun j x hx => (k j w x hx).contDiffWithinAt,
      fun j x hx => l j w x (e hx)⟩,fun x hx => g.regular w (er hx),
      v w p _ t.le (min_le_right _ _) e,?_⟩⟩
  intro j
  have f := (q j).box w t.le (min_le_right _ _) e
  refine ⟨f.nonneg,?_,?_⟩
  · intro x hx; rw [one_mul,h w x (er hx)]; exact f.sup x hx
  intro x hx y hy
  rw [one_mul,one_mul,h w x (er hx),h w y (er hy)]
  exact f.osc x hx y hy

variable [shape : FlatShape]
theorem Satisfies.interior (h : Satisfies R G u F) (g : ChartMetric R G)
    (k : Regular R u) (b : Values R u) (a : Forcing R F)
    (hr : r ∈ Ioo (0:ℝ) R) :
    ∃ δ > 0, ∀ w x, x ∈ closedBall (0:X) r → OnBall (u w) x δ half δ⁻¹ := by
  by_contra! bad
  let e (n : ℕ) := 1/((n:ℝ)+1)
  have pos (n) : 0 < e n := by dsimp [e]; positivity
  have lim : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose w x inc no using fun n => bad (e n) (pos n)
  obtain ⟨p,hp,φ,f,d⟩ := (isCompact_closedBall _ _).tendsto_subseq inc
  have p₀ := closedBall_subset_ball hr.2 hp
  obtain ⟨s,U,J,L,hs,B⟩ := h.tests g k b a p₀
  obtain ⟨A,hA,ψ,l,t⟩ := g.cluster (w ∘ φ) p₀
  let τ := φ ∘ ψ
  have tl := (f.comp l).tendsto_atTop
  have ha : 0 < half := by norm_num [half]
  have tests : Tests p half (G ∘ w ∘ τ) (u ∘ w ∘ τ) (frame hA) :=
    Frame.original_tests (frame_unit hA) ha hs (U:=U) (J:=J) (L:=L)
      (.of_forall (fun n => ⟨_,B (w (τ n))⟩))
  have r := tests.interior ha (by norm_num [half]) hA t
  obtain ⟨n,hn⟩ := (r.moving (d.comp l.tendsto_atTop) (lim.comp tl) (fun _ => pos _)).exists
  exact no (τ n) hn

end Ricci5.Kummer.AxialGauge
