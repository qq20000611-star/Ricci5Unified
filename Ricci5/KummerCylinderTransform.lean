import Ricci5.KummerCylinderPrice

/-! # Pullback of the entire second-order parabolic norm -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Cylinder

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} {l : Filter I} {f g h : I → Field} {r R : ℝ}

variable {m : Mask z r R}
open AtlasHeat

variable {J : Type*} {q : I → Coeff J} {u : J → I → Field}

variable {p : Ultrafilter I} {Q : Coeff J} {L : J → Field}

variable (P : BasisChange)

theorem whole_change (u₀ : 0 ≤ M) (k₀ : Fraction α) (a : ∀ y ∈ D, Smooth T F y)
    (b : Whole D (tower T F) 2 α M) :
    Whole (change P ⁻¹' D) (tower T (F ∘ change P)) 2 α (factor P α*M) := by
  refine ⟨sup_change P u₀ k₀ a b,?_,time_change P u₀ k₀ a b⟩
  intro w e x h y d r t s
  have u : change P x ∈ D := h
  have g : change P y ∈ D := d
  have v := mul_pos (positive P) t
  have l := linear_near P s
  have j : 25 * stretch P^2 * (M * (stretch P * r)^α) = factor P α * M * r^α := by
    rw [Real.mul_rpow (positive P).le t.le,factor]
    ring
  rcases word_two e with rfl|⟨i,k,rfl⟩
  · apply (b.top [none] (by decide) u g v l).trans
    exact (le_mul_of_one_le_left (by positivity : 0 ≤ M * (stretch P * r)^α)
      (by nlinarith [one_stretch P] : 1 ≤ 25 * stretch P^2)).trans_eq j
  change |ds i (ds k (F ∘ change P)) y - ds i (ds k (F ∘ change P)) x| ≤ _
  rw [ds_twice_linear P (a _ g),ds_twice_linear P (a _ u)]
  simp only [←Finset.sum_sub_distrib,←sub_mul]
  exact (linear_two P i k (u:=fun m n =>
    ds m (ds n F) (change P y) - ds m (ds n F) (change P x)) (M:=M * (stretch P * r)^α)
    (fun m n => b.top [some m,some n] (by simp [cost]) u g v l)).trans_eq j

theorem Envelope.transform (k : Fraction α) (b : Envelope l T α f (change P z)) :
    Envelope l T α (fun n => f n ∘ change P) z := by
  obtain ⟨D,d,M,m,u⟩ := b
  have v : 0 < factor P α := zero_lt_one.trans_le (factor_one P k)
  refine ⟨_,change_lim (g:=P) P.continuous.continuousAt d,_,mul_nonneg v.le m,?_⟩
  filter_upwards [u] with n g
  exact ⟨fun _ x => (g.1 _ x).comp (g:=P) P.contDiff.contDiffAt,
    whole_change P m k g.1 g.2⟩

theorem Vanishing.transform (k : Fraction α) (a : Envelope l T α f (change P z))
    (b : Vanishing l T α f (change P z)) :
    Vanishing l T α (fun n => f n ∘ change P) z := by
  intro ε e
  have v : 0 < factor P α := zero_lt_one.trans_le (factor_one P k)
  obtain ⟨D,d,u⟩ := b _ (div_pos e v)
  obtain ⟨A,i,_,_,t⟩ := a
  have j : change P ⁻¹' (D ∩ A) ∈ 𝓝[slab T] z :=
    change_lim (g:=P) P.continuous.continuousAt (inter_mem d i)
  refine ⟨_,j,?_⟩
  filter_upwards [u,t] with n p q
  have h := whole_change P (div_pos e v).le k (D:=D ∩ A)
    (fun y m => q.1 y m.2) (p.restrict inter_subset_left)
  rwa [mul_div_cancel₀ _ v.ne'] at h

end Ricci5.Cylinder
