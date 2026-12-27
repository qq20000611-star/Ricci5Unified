import Ricci5.KummerOrbitUniformCut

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

set_option synthInstance.maxHeartbeats 160000
local instance instUniformTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

def RowsClosed (B : C2 → ChartTriple) : Prop :=
  ∀ j, FlatSystem 0 modeBall (rowField B j)

theorem RowsClosed.reg {B : C2 → ChartTriple} (h : RowsClosed B) :
    ∀ x ∈ modeBall, ContDiffAt ℝ ∞ B x :=
  fun x hx => contDiffAt_pi.mpr fun j => (h j x hx).1

theorem RowsClosed.jet {B : C2 → ChartTriple} (h : RowsClosed B) (l : List C2)
    {x : C2} (hx : x ∈ modeBall) (j : Fin 3) :
    extDeriv (fun z => jetList l B z j) x = 0 := by
  have e : jetList l (rowField B j) =ᶠ[𝓝 x] (fun z => jetList l B z j) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact row_jet l (h.reg y hy) j
  rw [←e.extDeriv_eq,jet_two]
  exact ((h j).mixed isOpen_ball l x hx).2.1

theorem uniform_coupled_step {L : Set TripleJetData} (hl : IsCompact L)
    (kn : ∀ z ∈ L, coupledNegative z.1) {r R : ℝ} (hr : 0 < r) (lt : r < R) (hh : R < 1/2) :
    ∃ H : ℝ, 0 < H ∧ ∀ {P : C2 → CoupledRows} {B : C2 → ChartTriple},
      MapsTo (tripleJet P) (closedBall 0 R) L → (∀ x ∈ modeBall, ContDiffAt ℝ ∞ P x) →
      RowsClosed B → ∀ {l : List C2}, Short l → ∀ {v : C2}, ‖v‖ ≤ 1 → ∀ {D : ℝ}, 0 ≤ D →
      massOf (closedBall 0 R) 1 (jetList l B) ≤ D →
      massOf (closedBall 0 R) 1 (jetList (l++[v]) (applyTriple P B)) ≤ D →
      (∀ a b : List C2, Short a → Short b → a ≠ [] → a.length + b.length = l.length+1 →
        massOf (closedBall 0 R) 1 (applyTriple (jetList a P) (jetList b B)) ≤ D) →
      massOf (closedBall 0 r) 1 (jetList (l++[v]) B) ≤
        3*(H*(4^l.length*(D+4^l.length*D)+D)) := by
  obtain ⟨H,hp,cut⟩ := local_coupled_cut hl kn (0:C2) hr lt
  refine ⟨H,hp,?_⟩
  intro P B m sm h l hs v hv D dp low src err
  have sub : closedBall (0:C2) R ⊆ modeBall := closedBall_subset_ball hh
  have p := fun x hx => sm x (sub hx)
  have b := fun x hx => h.reg x (sub hx)
  have t := triple_commute_mass (isCompact_closedBall _ _) (χ:=1) continuous_const p b hs hv dp err
  have c := cut P m p (jetList l B) (fun x hx => jet_smooth l (b x hx))
    (fun _ hx => h.jet l (sub hx)) v hv
  rw [jet_append]
  apply mass_rows (isCompact_closedBall _ _) (χ:=1) continuous_const
    (B:=along v (jetList l B)) (fun x hx => jet_smooth [v] (jet_smooth l
      (h.reg x (closedBall_subset_ball (lt.trans hh) hx)))) []
  intro j
  have u := (c j).trans (mul_le_mul_of_nonneg_left (add_le_add
    (t.trans (mul_le_mul_of_nonneg_left (add_le_add_left src _) (by positivity))) low) hp.le)
  simpa only [jetList, massOf, Pi.one_apply,one_pow,one_mul,ballEnergyAt] using u


variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def UniformMass (B : ι → C2 → E) (n : ℕ) : Prop :=
  ∀ r ∈ Ioo (0:ℝ) (1/2), ∃ D : ℝ, 0 ≤ D ∧ ∀ i l, Short l → l.length ≤ n →
    massOf (closedBall 0 r) 1 (jetList l (B i)) ≤ D

def UniformJetSup (B : ι → C2 → E) (n : ℕ) : Prop :=
  ∀ r ∈ Ioo (0:ℝ) (1/2), ∃ D : ℝ, 0 ≤ D ∧ ∀ i l, Short l → l.length ≤ n →
    ∀ x ∈ closedBall (0:C2) r, ‖jetList l (B i) x‖^2 ≤ D

structure InteriorSystem (P : ι → C2 → CoupledRows) (B : ι → C2 → ChartTriple) : Prop where
  reg : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (P i) x
  closed : ∀ i, RowsClosed (B i)
  cover : ∀ r ∈ Ioo (0:ℝ) (1/2), ∃ L : Set TripleJetData, IsCompact L ∧
    (∀ z ∈ L, coupledNegative z.1) ∧ ∀ i, MapsTo (tripleJet (P i)) (closedBall 0 r) L

def UniformProducts (P : ι → C2 → CoupledRows) (B : ι → C2 → ChartTriple) (n : ℕ) : Prop :=
  ∀ r ∈ Ioo (0:ℝ) (1/2), ∃ D : ℝ, 0 ≤ D ∧ ∀ i a b, Short a → Short b →
    a ≠ [] → a.length + b.length = n+1 →
      massOf (closedBall 0 r) 1 (applyTriple (jetList a (P i)) (jetList b (B i))) ≤ D

variable {P : ι → C2 → CoupledRows} {B : ι → C2 → ChartTriple} {n : ℕ}

theorem InteriorSystem.raise (sys : InteriorSystem P B) (prev : UniformMass B n)
    (src : UniformMass (fun i => applyTriple (P i) (B i)) (n+1))
    (prod : UniformProducts P B n) : UniformMass B (n+1) := by
  intro r hr
  obtain ⟨R,lt,hh⟩ := exists_between hr.2
  have hR : R ∈ Ioo (0:ℝ) (1/2) := ⟨hr.1.trans lt,hh⟩
  obtain ⟨L,hl,kn,m⟩ := sys.cover R hR
  obtain ⟨H,hp,step⟩ := uniform_coupled_step hl kn hr.1 lt hh
  obtain ⟨A,ap,low⟩ := prev r hr
  obtain ⟨C,cp,mid⟩ := prev R hR
  obtain ⟨F,fp,rhs⟩ := src R hR
  obtain ⟨G,gp,err⟩ := prod R hR
  let D := C+F+G
  have dp : 0 ≤ D := by unfold D; positivity
  refine ⟨max A (3*(H*(4^n*(D+4^n*D)+D))),ap.trans (le_max_left _ _),?_⟩
  intro i l hs hn
  by_cases lo : l.length ≤ n
  · exact (low i l hs lo).trans (le_max_left _ _)
  apply le_max_of_le_right
  induction l using List.reverseRecOn with
  | nil => simp at lo
  | append_singleton l v _ =>
    have len : l.length = n := by simp only [List.length_append,List.length_singleton] at hn lo; omega
    have ls : Short l := fun u h => hs u (by simp [h])
    rw [←len]
    apply step (m i) (sys.reg i) (sys.closed i) ls (hs v (by simp)) dp
    · exact (mid i l ls len.le).trans (by unfold D; linarith)
    · exact (rhs i _ hs hn).trans (by unfold D; linarith)
    · intro a b ha hb ne eq
      exact (err i a b ha hb ne (by omega)).trans (by unfold D; linarith)


theorem InteriorSystem.products (sys : InteriorSystem P B) (prev : UniformMass B n)
    (pm : UniformMass P (n+1)) {s t : ℕ} (ps : UniformJetSup P s)
    (bs : UniformJetSup B t) (split : n ≤ s+t) : UniformProducts P B n := by
  intro r hr
  obtain ⟨A,ap,low⟩ := prev r hr
  obtain ⟨C,cp,high⟩ := pm r hr
  obtain ⟨F,fp,coef⟩ := ps r hr
  obtain ⟨G,gp,field⟩ := bs r hr
  refine ⟨max (F*A) (G*C),by positivity,?_⟩
  intro i a b ha hb ne len
  have sub : closedBall (0:C2) r ⊆ modeBall := closedBall_subset_ball hr.2
  have p := fun x hx => jet_smooth a (sys.reg i x (sub hx))
  have q := fun x hx => jet_smooth b ((sys.closed i).reg x (sub hx))
  have z := fun x hx => applyTriple_reg (p x hx) (q x hx)
  have point (x : C2) :
      ‖applyTriple (jetList a (P i)) (jetList b (B i)) x‖^2 ≤
        ‖jetList a (P i) x‖^2 * ‖jetList b (B i) x‖^2 := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) _
  have al := List.length_pos_iff.mpr ne
  by_cases hl : a.length ≤ s
  · apply le_max_of_le_left
    refine le_trans (mass_compare (isCompact_closedBall _ _) (χ:=1) continuous_const z q
      (D:=F) ?_) (mul_le_mul_of_nonneg_left (low i b hb (by omega)) fp)
    exact fun x hx => (point x).trans (mul_le_mul_of_nonneg_right (coef i a ha hl x hx) (sq_nonneg _))
  · apply le_max_of_le_right
    refine le_trans (mass_compare (isCompact_closedBall _ _) (χ:=1) continuous_const z p
      (D:=G) ?_) (mul_le_mul_of_nonneg_left (high i a ha (by omega)) gp)
    intro x hx
    rw [mul_comm G]
    exact (point x).trans (mul_le_mul_of_nonneg_left (field i b hb (by omega) x hx) (sq_nonneg _))

theorem InteriorSystem.linear (sys : InteriorSystem P B) (base : UniformMass B 0)
    (src : UniformMass (fun i => applyTriple (P i) (B i)) n)
    (ps : UniformJetSup P n) : UniformMass B n := by
  induction n with
  | zero => exact base
  | succ n ih =>
    have prev := ih (fun r hr => by
      obtain ⟨D,d,h⟩ := src r hr
      exact ⟨D,d,fun i l hs hl => h i l hs (by omega)⟩) (fun r hr => by
      obtain ⟨D,d,h⟩ := ps r hr
      exact ⟨D,d,fun i l hs hl => h i l hs (by omega)⟩)
    apply sys.raise prev src
    intro r hr
    obtain ⟨A,ap,low⟩ := prev r hr
    obtain ⟨F,fp,coef⟩ := ps r hr
    refine ⟨F*A,by positivity,?_⟩
    intro i a b ha hb ne len
    have sub : closedBall (0:C2) r ⊆ modeBall := closedBall_subset_ball hr.2
    have p := fun x hx => jet_smooth a (sys.reg i x (sub hx))
    have q := fun x hx => jet_smooth b ((sys.closed i).reg x (sub hx))
    have al := List.length_pos_iff.mpr ne
    refine le_trans (mass_compare (isCompact_closedBall _ _) (χ:=1) continuous_const
      (fun x hx => applyTriple_reg (p x hx) (q x hx)) q (D:=F) ?_)
      (mul_le_mul_of_nonneg_left (low i b hb (by omega)) fp)
    intro x hx
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (coef i a ha (by omega) x hx) (sq_nonneg _))
    rw [←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) _

end Ricci5.Kummer.Forms.IndependentMarking
