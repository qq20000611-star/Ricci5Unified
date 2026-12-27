import Ricci5.KummerA3Radius

/-! # Pass from compact sections to the L² realization by graph closure -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open MeasureTheory CapHeat
open Ricci5.CapMoments
namespace Core
variable {N : Type*} [MeasurableSpace N]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a : End N} {σ C : ℝ}
open scoped RealInnerProductSpace

def Graph (L : FibreOperator (Lp E 2 a.μ)) (x y : Lp E 2 a.μ) :=
  ∃ h, L.act ⟨x,h⟩ = y

/-- A graph of the differential expression in physical coordinates.
Its domain here includes the usual power bounds on a smooth field and
its first derivative on the end. Cutoff errors are supported off fixed
compacts and obey the extra two powers by the product rule. -/
structure Operator (a : End N) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] where
  L : FibreOperator (Lp E 2 a.μ)
  closed : IsClosed {p : Lp E 2 a.μ × Lp E 2 a.μ | Graph (a:=a) L p.1 p.2}
  slice : (N → E) → (N → E) → Prop
  sub : ∀ {f g u v}, slice f g → slice u v →
    slice (fun x => f x - u x) (fun x => g x - v x)
  truncate : ∀ {f g}, slice f g →
    ∃ (χ : ℕ → N → ℝ) (err : ℕ → N → E) (C σ : ℝ), 0 < σ ∧ 0 ≤ C ∧
    (∀ n x, |χ n x| ≤ 1) ∧ (∀ x, ∀ᶠ n in atTop, χ n x = 1 ∧ err n x = 0) ∧
    (∀ n x, ‖err n x‖ ≤ envelope a σ C x) ∧
    ∀ n, ∃ u : L.domain, (fun x => χ n x • f x) =ᵐ[a.μ] (u.val : N → E) ∧
      (fun x => χ n x • g x + err n x) =ᵐ[a.μ] (L.act u : N → E)

variable {M : Operator a E} {f g : N → E} {u v : Lp E 2 a.μ}

theorem Operator.graph (M : Operator a E) (s : M.slice f g)
    (p : f =ᵐ[a.μ] u) (q : g =ᵐ[a.μ] v) : Graph (a:=a) M.L u v := by
  obtain ⟨χ,e,C,σ,hs,hc,b,loc,d,k⟩ := M.truncate s
  choose y y₁ y₂ using k
  have mf := (Lp.memLp u).ae_eq p.symm
  have mg := (Lp.memLp v).ae_eq q.symm
  have h : Tendsto (fun n => (y n).val) atTop (𝓝 u) := by
    refine strong_dominated (f:=fun n x => χ n x • f x) mf.norm (.of_forall y₁) p ?_ ?_
    · exact .of_forall fun n => ae_of_all _ fun x => by
        rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (b n x)
    exact ae_of_all _ fun x => tendsto_const_nhds.congr'
      ((loc x).mono fun n h => by simp [h.1])
  have l : Tendsto (fun n => M.L.act (y n)) atTop (𝓝 v) := by
    refine strong_dominated (f:=fun n x => χ n x • g x + e n x)
      (mg.norm.add (envelope_integrable a hs hc)) (.of_forall y₂) q ?_ ?_
    · exact .of_forall fun n => ae_of_all _ fun x => by
        apply (norm_add_le _ _).trans
        rw [norm_smul,Real.norm_eq_abs]
        exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (b n x)) (d n x)
    exact ae_of_all _ fun x => tendsto_const_nhds.congr'
      ((loc x).mono fun n h => by simp [h.1,h.2])
  exact M.closed.mem_of_tendsto (h.prodMk_nhds l)
    (.of_forall fun n => ⟨(y n).property,rfl⟩)

structure HeatSlice (M : Operator a E) (c : ℝ) (u w z : N → E) : Prop where
  equation : M.slice u (fun x => w x - c • z x)

theorem HeatSlice.sub {c : ℝ} {w z b d : N → E}
    (h : HeatSlice M c f w z) (k : HeatSlice M c g b d) :
    HeatSlice M c (fun x => f x - g x) (fun x => w x - b x) (fun x => z x - d x) := by
  constructor
  convert M.sub h.equation k.equation using 1
  funext x
  rw [smul_sub]
  abel

theorem HeatSlice.graph {c : ℝ} {w z : N → E} {r : Lp E 2 a.μ}
    (h : HeatSlice M c f w z) (p : f =ᵐ[a.μ] u) (q : w =ᵐ[a.μ] v)
    (s : z =ᵐ[a.μ] r) : Graph (a:=a) M.L u (v - c • r) := by
  refine M.graph h.equation p ?_
  filter_upwards [q,s,Lp.coeFn_sub v (c • r),Lp.coeFn_smul c r] with x e l h b
  rw [e,l,h,Pi.sub_apply,b]; rfl

theorem Graph.mem {L : FibreOperator (Lp E 2 a.μ)} (e : Graph (a:=a) L u v) :
    u ∈ L.domain := e.choose

theorem Graph.action {L : FibreOperator (Lp E 2 a.μ)} (e : Graph (a:=a) L u v) :
    L.act ⟨u,e.mem⟩ = v := e.choose_spec

end Core
end Ricci5.Kummer.MovingCap
