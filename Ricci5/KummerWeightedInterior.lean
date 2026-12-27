import Ricci5.KummerWeightedCover

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A common weighted first derivative estimate. The zero-order input is
global, while the Hölder seminorm of the normalized physical residual is
measured on the selected coordinate cube. -/
noncomputable section
open Set Metric
namespace Ricci5.Kummer.FibreWeight
open CanonicalForm CapMetric HodgeAffine Schauder Annular

inductive LocalPatch where
  | core (tip : Tip) (side : Bool) (center : C2)
  | shell (tip : Tip) (side : Bool) (r : ℝ) (center : C2)
  | window (t : Torus)

namespace LocalPatch

def centered (P : BackgroundScale) (y : Resolved) : LocalPatch → Prop
  | .core b s p => y∈chartSet b s ∧ CapHodgeScale.linear P.a p=coordinates b s y
  | .shell b s r p => 0<r ∧ y∈chartSet b s ∧ encodeFlat s (r • p)=coordinates b s y ∧ flatNorm p=1
  | .window t => ∃ f : windowDomain t, f.val=0 ∧ windowParam t f=y

def values (P : BackgroundScale) (δ : ℝ) (u : OneForm) : LocalPatch → I → E → ℝ
  | .core b s p => coreReal P δ b s p u
  | .shell b s r z => shellReal r δ b s z u
  | .window t => windowReal t u

def regularOn (P : BackgroundScale) (u : OneForm) (h : ℝ) : LocalPatch → Prop
  | .core b s p => ∃ O : Set C2, IsOpen O ∧ (∀ x∈closedBall (0:E) h, CapHodgeScale.linear P.a (CenteredCap.location p x)∈O) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (representative u (.cap b s)) O
  | .shell b s r z => ∃ O : Set C2, IsOpen O ∧ (∀ x∈closedBall (0:E) h, r • location z x∈O) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (inLift u b s) O
  | .window t => ∃ O : Set E, IsOpen O ∧ closedBall (0:E) h⊆O ∧ ∀ j,ContDiffOn ℝ (⊤ : ℕ∞) (windowReal t u j) O

/-- The constant multiplying the physical covector is the same constant
as in its normalized pullback. The geometric derivative contributes r². -/
def rows (P : BackgroundScale) (δ : ℝ) (u : OneForm) : LocalPatch → I → E → ℝ
  | .core b s p => fun k x => P.a^2*CenteredCap.physicalRows P.a P.ha p
      (fun q => multiplier P.a δ • representative u (.cap b s) q) k x
  | .shell b s r z => fun k x => r^2*physicalRows P.a P.S r z (fun q => multiplier r δ • inLift u b s q) k x
  | .window t => coordinateRows (windowReal t u)

end LocalPatch

private theorem holder_unscale {a : ℝ} (ha : 0<a) {f : E → ℝ} {O : Set E} {α J : ℝ}
    (H : HolderOn (fun x => a*f x) O α J) : HolderOn f O α (J/a) := by
  intro x hx y hy
  have hh:=H x hx y hy
  rw [←mul_sub,abs_mul,abs_of_pos ha] at hh
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ ha).mpr (by simpa [mul_comm a] using hh)

private theorem scaled_mono {f : E → ℝ} {O : Set E} {h α A B : ℝ}
    (hh : ScaledBounds f O h α A) (hle : A≤B) : ScaledBounds f O h α B :=
  ⟨fun x hx => (hh.1 x hx).trans hle,fun x hx y hy => (hh.2 x hx y hy).trans
    (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (norm_nonneg _) _))⟩

private theorem normalized_cap (P : BackgroundScale) (δ : ℝ) (u : OneForm) (b : Tip) (s : Bool) :
    CapHodgeScale.pull P.a (fun q => multiplier P.a δ • representative u (.cap b s) q)=capNormal P.a δ u b s := by
  funext q; exact (CapHodgeScale.linear P.a).map_smul _ _

private theorem normalized_shell (r δ : ℝ) (u : OneForm) (b : Tip) (s : Bool) :
    dilation r (fun q => multiplier r δ • inLift u b s q)=coneNormal r δ u b s := by
  funext q; exact smul_comm r (multiplier r δ) _

def InteriorEstimate (P : BackgroundScale) (δ α d C K : ℝ) (c : LocalPatch) : Prop :=
  ∀ (u : OneForm) {M h J : ℝ}, Bounded P δ M u → 0<h → h≤d → 0≤J → c.regularOn P u h →
    (∀ k, HolderOn (c.rows P δ u k) (closedBall 0 h) α J) → ∀ j i,
      ScaledBounds (chartGrad (c.values P δ u) j i) (closedBall 0 (h/2)) h α
        (C*(Real.sqrt (K*M)+h^(1+α)*J))

private theorem estimate_mono {P : BackgroundScale} {δ α d C K C' : ℝ} {c : LocalPatch}
    (H : InteriorEstimate P δ α d C K c) (cc : C≤C') : InteriorEstimate P δ α d C' K c := by
  intro u M h J hn hh hf hJ reg hj j i
  apply scaled_mono (H u hn hh hf hJ reg hj j i)
  exact mul_le_mul_of_nonneg_right cc (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.rpow_nonneg hh.le _) hJ))

private theorem core_estimate {P : BackgroundScale} {δ α d C K : ℝ} {y : Resolved} (hK : 0≤K)
    (H : CorePatch P δ α d C K y) : ∃ c : LocalPatch, c.centered P y ∧ InteriorEstimate P δ α d C K c := by
  obtain ⟨b,s,p,hy,hp,est,cubes⟩:=H
  refine ⟨.core b s p,⟨hy,hp⟩,?_⟩
  intro u M h J hn hh hf hJ reg hj j i
  obtain ⟨O,ho,inside,hs⟩:=reg
  let w:=fun q => multiplier P.a δ • representative u (.cap b s) q
  have hw : ContDiffOn ℝ (⊤ : ℕ∞) w O := (contDiffOn_const (c:=multiplier P.a δ)).smul hs
  have he : ComplexChart.realForm (CenteredCap.pullForm p (CapHodgeScale.pull P.a w))=coreReal P δ b s p u := by
    rw [show CapHodgeScale.pull P.a w=_ from normalized_cap P δ u b s]; rfl
  have hu (k x) (hx : x∈closedBall (0:E) h) :
      |ComplexChart.realForm (CenteredCap.pullForm p (CapHodgeScale.pull P.a w)) k x|≤Real.sqrt (K*M) := by
    obtain ⟨_,_,cmp⟩:=cubes x (closedBall_subset_closedBall hf hx)
    rw [he]; exact bounded_components hn hK (cmp u) k
  have rows k : HolderOn (CenteredCap.physicalRows P.a P.ha p w k) (closedBall 0 h) α (J/P.a^2) :=
    holder_unscale (sq_pos_of_pos P.ha) (hj k)
  have e:=est O w hh hf (Real.sqrt_nonneg _) (div_nonneg hJ (sq_nonneg _)) ho inside hw hu rows j i
  rw [he,show P.a^2*(J/P.a^2)=J by field_simp [P.ha.ne']] at e
  exact e

private theorem shell_estimate {P : BackgroundScale} {δ α d C K : ℝ} {y : Resolved} (hK : 0≤K)
    (H : ShellPatch P δ α d C K y) : ∃ c : LocalPatch, c.centered P y ∧ InteriorEstimate P δ α d C K c := by
  obtain ⟨b,s,r,z,rp,hy,hz,unit,est,cubes⟩:=H
  refine ⟨.shell b s r z,⟨rp,hy,hz,unit⟩,?_⟩
  intro u M h J hn hh hf hJ reg hj j i
  obtain ⟨O,ho,inside,hs⟩:=reg
  let w:=fun q => multiplier r δ • inLift u b s q
  have hw : ContDiffOn ℝ (⊤ : ℕ∞) w O := (contDiffOn_const (c:=multiplier r δ)).smul hs
  have he : localForm r z w=shellReal r δ b s z u := by
    rw [localForm,show dilation r w=_ from normalized_shell r δ u b s]; rfl
  have hu (k x) (hx : x∈closedBall (0:E) h) : |localForm r z w k x|≤Real.sqrt (K*M) := by
    obtain ⟨_,_,_,cmp⟩:=cubes x (closedBall_subset_closedBall hf hx)
    rw [he]; exact bounded_components hn hK (cmp u) k
  have rows k : HolderOn (physicalRows P.a P.S r z w k) (closedBall 0 h) α (J/r^2) :=
    holder_unscale (sq_pos_of_pos rp) (hj k)
  have e:=est O w hh hf (Real.sqrt_nonneg _) (div_nonneg hJ (sq_nonneg _)) ho inside hw hu rows j i
  rw [he,show r^2*(J/r^2)=J by field_simp [rp.ne']] at e
  exact e

private theorem window_estimate {P : BackgroundScale} {δ α d C K : ℝ} {y : Resolved} (hK : 0≤K)
    (H : WindowPatch P δ α d C K y) : ∃ c : LocalPatch, c.centered P y ∧ InteriorEstimate P δ α d C K c := by
  obtain ⟨est,t,p,hp,hy,cubes⟩:=H
  refine ⟨.window t,⟨p,hp,hy⟩,?_⟩
  intro u M h J hn hh hf hJ reg hj j i
  obtain ⟨O,ho,inside,hs⟩:=reg
  have hu (k x) (hx : x∈closedBall (0:E) h) : |windowReal t u k x|≤Real.sqrt (K*M) := by
    obtain ⟨_,_,_,cmp⟩:=cubes x (closedBall_subset_closedBall hf hx)
    exact bounded_components hn hK (cmp u) k
  exact est O _ hh hf (Real.sqrt_nonneg _) hJ ho inside hs hu hj j i

theorem weighted_surface_interior (δ : ℝ) {α : ℝ} (hα : 0<α) (hα' : α<1) :
    ∃ ε d C K : ℝ, 0<ε ∧ 0<d ∧ 0<C ∧ 0<K ∧ ∀ R∈Ioo (0:ℝ) ε,
      ∃ P : BackgroundScale, P.a=R^8 ∧ P.S=R^2 ∧ ∀ y : Resolved,
        ∃ c : LocalPatch, c.centered P y ∧ InteriorEstimate P δ α d C K c := by
  obtain ⟨ε,d,C₁,C₂,C₃,K,hε,hd,hC,_,_,hK,H⟩:=weighted_surface_cover δ hα hα'
  refine ⟨ε,d,max C₁ (max C₂ C₃),K,hε,hd,lt_max_of_lt_left hC,hK,?_⟩
  intro R hR
  obtain ⟨P,ha,hS,cover⟩:=H R hR
  refine ⟨P,ha,hS,?_⟩
  intro y
  rcases cover y with h|h|h
  · obtain ⟨c,hc,est⟩:=core_estimate hK.le h
    exact ⟨c,hc,estimate_mono est (le_max_left _ _)⟩
  · obtain ⟨c,hc,est⟩:=shell_estimate hK.le h
    exact ⟨c,hc,estimate_mono est ((le_max_left _ _).trans (le_max_right _ _))⟩
  · obtain ⟨c,hc,est⟩:=window_estimate hK.le h
    exact ⟨c,hc,estimate_mono est ((le_max_right _ _).trans (le_max_right _ _))⟩

end Ricci5.Kummer.FibreWeight
