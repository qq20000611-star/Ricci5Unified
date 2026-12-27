import Ricci5.KummerOrbitMetricComposition

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {f g : C2 → E} {D G : ℝ}

theorem list_directions (h : ContDiffOn ℝ 3 f modeBall)
    (l : List C2) (hs : Short l) (hl : l.length ≤ 3) :
    ∃ n : ℕ, n ≤ 3 ∧ n = l.length ∧ ∃ v : Fin n → C2, (∀ i, ‖v i‖ ≤ 1) ∧
      ∀ x ∈ modeBall, jetList l f x = iteratedFDeriv ℝ n f x v := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨0,by decide,rfl,0,by simp,fun _ _ => (iteratedFDeriv_zero_apply _).symm⟩
  | append_singleton l w ih =>
    have sh : Short l := fun z hz => hs z (List.mem_append_left _ hz)
    have len : l.length < 3 := by simp at hl;omega
    obtain ⟨n,_,en,v,hv,e⟩ := ih sh len.le
    refine ⟨n+1,by omega,by simp [en],Fin.cons w v,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hs w (by simp)
      | succ i => simpa using hv i
    intro x hx
    have eq : jetList l f =ᶠ[𝓝 x] fun y => iteratedFDeriv ℝ n f y v :=
      Filter.Eventually.mono (show ∀ᶠ y in 𝓝 x, y ∈ modeBall from isOpen_ball.mem_nhds hx)
        fun y hy => e y hy
    have d := (h.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt_iteratedFDeriv
      (m:=n) (by exact_mod_cast (show n < 3 by omega))
    rw [d.iteratedFDeriv_succ_apply_left',Fin.tail_cons,Fin.cons_zero,jet_append]
    exact DFunLike.congr_fun eq.fderiv_eq w

theorem SpatialBound.jets (h : SpatialBound f D) : JetSize 3 f D := by
  refine ⟨fun x hx => h.1.contDiffAt (isOpen_ball.mem_nhds hx),?_⟩
  intro l hs hl
  obtain ⟨n,hn,_,v,hv,e⟩ := list_directions h.1 l hs hl
  have bd (L : ContinuousMultilinearMap ℝ (fun _ : Fin n => C2) E) : ‖L v‖ ≤ ‖L‖ :=
    (L.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => hv i)))
  intro x hx
  rw [e x hx]
  refine ⟨(bd _).trans (h.2 n hn x hx).1,?_⟩
  intro y hy
  rw [e y hy,←_root_.sub_apply]
  exact (bd _).trans (by simpa using (h.2 n hn x hx).2 y hy 1 ⟨one_pos,le_rfl⟩)

theorem JetSize.spatial (h : JetSize 3 f D) (dp : 0 ≤ D) : SpatialBound f D := by
  apply spatial_of_lists dp (fun x hx => (h.smooth x hx).contDiffWithinAt)
  intro l hs hl x hx
  refine ⟨(h.bound l hs hl x hx).1,?_⟩
  intro y hy
  rw [dist_eq_norm]
  exact (h.bound l hs hl x hx).2 y hy

theorem jet_sub_finite {x : C2} (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x)
    (l : List C2) (hl : l.length ≤ n) :
    jetList l (f-g) x = jetList l f x - jetList l g x := by
  induction n generalizing f g l with
  | zero => obtain rfl := List.eq_nil_of_length_eq_zero (by omega : l.length = 0);rfl
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons v l =>
      have e : along v (f-g) =ᶠ[𝓝 x] along v f - along v g := by
        filter_upwards [hf.eventually (by simp),hg.eventually (by simp)] with y a b
        rw [along,fderiv_sub (a.differentiableAt (by simp)) (b.differentiableAt (by simp))]
        rfl
      exact (jet_germ l e).self_of_nhds.trans
        (ih (along_finite hf v) (along_finite hg v) l (by simpa using hl))

theorem JetSize.sub (hf : JetSize n f G) (hg : JetSize n g D) : JetSize n (f-g) (G+D) := by
  refine ⟨fun x hx => (hf.smooth x hx).sub (hg.smooth x hx),?_⟩
  intro l hs hl x hx
  have e x hx := jet_sub_finite (hf.smooth x hx) (hg.smooth x hx) l hl
  have a := hf.bound l hs hl x hx
  have b := hg.bound l hs hl x hx
  rw [e x hx]
  refine ⟨(norm_sub_le _ _).trans (add_le_add a.1 b.1),?_⟩
  intro y hy
  rw [e y hy,sub_sub_sub_comm,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (a.2 y hy) (b.2 y hy))

theorem JetSize.mono (hf : JetSize n f G) (le : G ≤ D) : JetSize n f D :=
  ⟨hf.smooth,fun l hs hl => (hf.bound l hs hl).mono le⟩

end Ricci5.Kummer.Forms.IndependentMarking
