import Ricci5.KummerA3Caloric
import Ricci5.KummerA3Probe

/-! # Local Schauder compactness, including a moving evaluation point -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open scoped RealInnerProductSpace
namespace Core
variable {N : Type*}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
namespace Atlas
variable {b : Atlas N W E}
variable [MetricSpace N] {J : Set ℝ} {g : ℝ × ℝ × N → W}
variable {D : ℕ → Type*} {p : Probe D} {d : ∀ n, D n} {φ : ℕ → ℕ}
open ChartCompactness

/-- Local C²,¹ estimates in a sequence of core charts. These are uniform
    controls of the prelimit unit ball and of the local expression for
    the original, unprojected operator. -/
structure Windows (p : Probe D) (b : Atlas N W E) (J : Set ℝ) where
  jet : ∀ n, D n → ℝ × ℝ × N → W
  origin : 0 ∈ J
  x : N
  center : ℕ → strip N J
  moves : Tendsto center atTop (𝓝 ⟨(0,0,x),site origin 0 x⟩)
  scale : ∃ C : ℝ, ∀ᶠ n in atTop, ∀ v,
    p.value n v ≤ C * ‖b.u (jet n v (center n))‖
  bd : ∀ r ∈ strip N J, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ v, ‖jet n v r‖ ≤ C
  equi : ∀ r ∈ strip N J, ∀ ε > (0:ℝ), ∃ δ > 0, ∀ᶠ n in atTop, ∀ v,
    ∀ y ∈ strip N J, dist y r < δ → dist (jet n v y) (jet n v r) < ε
  time : ∀ (v : ∀ n, D n), ∀ t ∈ J, ∀ z x,
    LineBound (fun n r => b.u (jet n (v n) (r,z,x))) (fun n => b.dt (jet n (v n) (t,z,x))) J t
  dz : ∀ (v : ∀ n, D n), ∀ t ∈ J, ∀ z x,
    LineBound (fun n r => b.u (jet n (v n) (t,r,x))) (fun n => b.dz (jet n (v n) (t,z,x))) univ z
  dzz : ∀ (v : ∀ n, D n), ∀ t ∈ J, ∀ z x,
    LineBound (fun n r => b.dz (jet n (v n) (t,r,x))) (fun n => b.dzz (jet n (v n) (t,z,x))) univ z
  transverse : ∀ (v : ∀ n, D n), ∀ t ∈ J, ∀ z,
    b.Taylor (fun n x => jet n (v n) (t,z,x))
  op : ∀ r ∈ strip N J, Coefficients p (fun n v => jet n v r) (b.heat r.2.2)

namespace Windows
variable {c : Windows p b J}

def fields (c : Windows p b J) (d : ∀ n, D n) (n : ℕ) : strip N J → W :=
  (strip N J).domRestrict (c.jet n (d n))

theorem extract [SecondCountableTopology N] [ProperSpace W]
    (c : Windows p b J) (d : ∀ n, D n) :
    ∃ φ : ℕ → ℕ, ∃ v : ℝ × ℝ × N → W, StrictMono φ ∧
      ConvergesAround (c.fields d ∘ φ) ((strip N J).domRestrict v) := by
  classical
  have : Nonempty (strip N J) := ⟨c.center 0⟩
  have bd (r : strip N J) : ∃ C : ℝ, ∀ᶠ n in atTop, ‖c.fields d n r‖ ≤ C := by
    obtain ⟨C,hC⟩ := c.bd r r.property
    exact ⟨C,hC.mono fun n h => h (d n)⟩
  have he : TailEquicontinuous (c.fields d) := by
    intro r ε hε
    obtain ⟨δ,hδ,h⟩ := c.equi r r.property ε hε
    exact ⟨δ,hδ,h.mono fun n hn y hy => hn (d n) y y.property hy⟩
  obtain ⟨ψ,f,hm,h,_⟩ := extract_on_tails _ bd he
  let v := fun r => if h : r ∈ strip N J then f ⟨r,h⟩ else 0
  have eq : (strip N J).domRestrict v = f := by
    ext r
    simp [Set.domRestrict,v]
  exact ⟨ψ,v,hm,eq.symm ▸ h⟩

def Converges (c : Windows p b J) (d : ∀ n, D n) (φ : ℕ → ℕ) (g : ℝ × ℝ × N → W) :=
  ConvergesAround (c.fields d ∘ φ) ((strip N J).domRestrict g)

theorem Converges.lim (h : c.Converges d φ g) {t : ℝ} (ht : t ∈ J) (z : ℝ) (x : N) :
    Tendsto (fun n => c.jet (φ n) (d (φ n)) (t,z,x)) atTop (𝓝 (g (t,z,x))) :=
  ConvergesAround.pointwise h ⟨_,site ht z x⟩

theorem Converges.read (h : c.Converges d φ g) (A : W →L[ℝ] E)
    {t : ℝ} (ht : t ∈ J) (z : ℝ) (x : N) :
    Tendsto (fun n => A (c.jet (φ n) (d (φ n)) (t,z,x))) atTop (𝓝 (A (g (t,z,x)))) :=
  (A.continuous.tendsto _).comp (h.lim ht z x)

theorem Converges.caloric (h : c.Converges d φ g) (hm : StrictMono φ) (hd : Null p d) :
    b.Caloric J g where
  continuous := continuousOn_iff_continuous_domRestrict.mpr (ConvergesAround.continuous h)
  time t ht z x := (c.time d t ht z x).limit hm ht
    (fun _ hr => h.read b.u hr z x) (h.read b.dt ht z x)
  axial t ht z x := (c.dz d t ht z x).full hm
    (fun y => h.read b.u ht y x) (h.read b.dz ht z x)
  twice t ht z x := (c.dzz d t ht z x).full hm
    (fun y => h.read b.dz ht y x) (h.read b.dzz ht z x)
  normal t ht z := (c.transverse d t ht z).regular hm (h.lim ht z)
  pde t ht z x := (c.op (t,z,x) (site ht z x)).zero hd hm (h.lim ht z x)

theorem Converges.mark (h : c.Converges d φ g) (hm : StrictMono φ)
    (zero : b.u (g (0,0,c.x)) = 0) :
    Tendsto (fun n => p.value (φ n) (d (φ n))) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := c.scale
  have lim : Tendsto (fun n => c.jet (φ n) (d (φ n)) (c.center (φ n))) atTop
      (𝓝 (g (0,0,c.x))) := ConvergesAround.along h (c.moves.comp hm.tendsto_atTop)
  have step := (((b.u.continuous.tendsto _).comp lim).norm).const_mul C
  rw [zero,norm_zero,mul_zero] at step
  exact squeeze_zero' (.of_forall fun n => p.nonneg _ _)
    ((hm.tendsto_atTop.eventually hC).mono fun n hn => hn (d (φ n))) step

end Windows

end Atlas
end Core
end Ricci5.Kummer.MovingCap
