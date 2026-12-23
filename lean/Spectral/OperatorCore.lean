import Spectral.OperatorDomain

/-! Smooth compact graph cores in paper/quotient.tex §2.2.
Use a single strongly convergent Laplace average of translated graph pairs. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace HilbertPolya.Spectral.Translation

/-- Smoothness and compact support are asserted of one representative. -/
def smoothVectors : Submodule ℂ X where
  carrier := {g | ∃ f : ℝ → ℂ, g =ᵐ[μ] f ∧ HasCompactSupport f ∧ ContDiff ℝ ∞ f}
  zero_mem' := ⟨0, Lp.coeFn_zero .., HasCompactSupport.zero, contDiff_const⟩
  add_mem' := by
    rintro g h ⟨f,he,hs,hc⟩ ⟨k,he',hs',hc'⟩
    exact ⟨f+k, (Lp.coeFn_add g h).trans (he.add he'), hs.add hs', hc.add hc'⟩
  smul_mem' := by
    rintro c g ⟨f,he,hs,hc⟩
    refine ⟨fun x => c • f x, (Lp.coeFn_smul c g).trans ?_,
      hs.comp_left (g := fun z => c • z) (smul_zero c), hc.const_smul c⟩
    filter_upwards [he] with x hx
    exact congrArg (c • ·) hx

theorem mem_smoothVectors {g : X} : g ∈ smoothVectors ↔
    ∃ f : ℝ → ℂ, g =ᵐ[μ] f ∧ HasCompactSupport f ∧ ContDiff ℝ ∞ f := Iff.rfl

theorem dense_smoothVectors : Dense (smoothVectors : Set X) :=
  Lp.dense_hasCompactSupport_contDiff (p := 2) (by norm_num)

theorem translate_smooth {g : X} (hg : g ∈ smoothVectors) (u : ℝ) : τ u g ∈ smoothVectors := by
  obtain ⟨f,he,hs,hc⟩ := mem_smoothVectors.mp hg
  exact ⟨fun x => f (x-u), translate_rep u he, hs.comp_homeomorph (Homeomorph.subRight u),
    hc.comp (contDiff_id.sub contDiff_const)⟩

/-- Integration by parts for dx identifies the weak derivative in weighted X. -/
theorem smooth_weak {g : X} {f : ℝ → ℂ} (he : g =ᵐ[μ] f)
    (hs : HasCompactSupport f) (hc : ContDiff ℝ ∞ f) :
    ∃ d : X, d =ᵐ[μ] deriv f ∧ HasWeakDeriv g d := by
  have hd := hc.continuous_deriv (by simp)
  have hm : MemLp (deriv f) 2 μ := hd.memLp_of_hasCompactSupport hs.deriv
  refine ⟨hm.toLp _, hm.coeFn_toLp, ?_⟩
  intro φ hφ hφs
  have hφd := hφ.continuous_deriv (by simp)
  have hi := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := f) (v := φ) (u' := deriv f) (v' := deriv φ)
    (fun x _ => (hc.differentiable (by simp) x).hasDerivAt)
    (fun x _ => (hφ.differentiable (by simp) x).hasDerivAt)
    ((hc.continuous.mul hφd).integrable_of_hasCompactSupport hs.mul_right)
    ((hd.mul hφ.continuous).integrable_of_hasCompactSupport hs.deriv.mul_right)
    ((hc.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hs.mul_right)
  have e₁ : (∫ x : ℝ, g x * deriv φ x) = ∫ x : ℝ, f x * deriv φ x := by
    apply integral_congr_ae
    filter_upwards [he.filter_mono (ae_mono volume_le_μ)] with x hx
    rw [hx]
  rw [e₁, hi, neg_neg]
  apply integral_congr_ae
  filter_upwards [hm.coeFn_toLp.filter_mono (ae_mono volume_le_μ)] with x hx
  rw [hx]

theorem smooth_le_domainH : smoothVectors ≤ domainH := by
  intro g hg
  obtain ⟨f,he,hs,hc⟩ := mem_smoothVectors.mp hg
  obtain ⟨d,_,hd⟩ := smooth_weak he hs hc
  exact mem_domainH.mpr ⟨d,hd⟩

/-- The graph of H restricted to smooth compact inputs. -/
def smoothGraph : Submodule ℂ (X × X) :=
  (smoothVectors.comap domainH.subtype).map (domainH.subtype.prod H)

theorem mem_smoothGraph {p : X × X} : p ∈ smoothGraph ↔
    ∃ x : domainH, x.val ∈ smoothVectors ∧ (x.val, H x) = p := Iff.rfl

theorem translate_smoothGraph {g z : X} (hg : (g,z) ∈ smoothGraph) (t : ℝ) :
    (τ t g, τ t z) ∈ smoothGraph := by
  obtain ⟨x,hx,e⟩ := mem_smoothGraph.mp hg
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  obtain ⟨d,hd⟩ := mem_domainH.mp x.property
  have ht := translate_smooth hx t
  refine mem_smoothGraph.mpr ⟨⟨_, smooth_le_domainH ht⟩, ht, ?_⟩
  rw [H_eq _ (hd.translate t), H_eq x hd, map_smul]

/-- Both coordinates are averaged together. Pass through the quotient by the
closed test graph to check membership without interchanging a derivative and an integral. -/
theorem DH_smoothGraph {w : ℂ} (hw : 1 < w.im) {g z : X} (hg : (g,z) ∈ smoothGraph) :
    (DH w hw g, DH w hw z) ∈ closure (smoothGraph : Set (X × X)) := by
  let M := smoothGraph.topologicalClosure
  let : IsClosed (M : Set (X × X)) := smoothGraph.isClosed_topologicalClosure
  let f := fun t : ℝ => (dampedH w g t, dampedH w z t)
  have hi : IntegrableOn f (Ioi 0) :=
    (dampedH_integrable hw g).prodMk (dampedH_integrable hw z)
  have hz (t : ℝ) : M.mkQL (f t) = 0 := by
    apply (Submodule.Quotient.mk_eq_zero M).mpr
    exact Submodule.le_topologicalClosure _
      (smoothGraph.smul_mem (Complex.exp (Complex.I * w * t)) (translate_smoothGraph hg (-t)))
  have hm : (∫ t in Ioi 0, f t) ∈ M := by
    apply (Submodule.Quotient.mk_eq_zero M).mp
    change M.mkQL _ = 0
    rw [← M.mkQL.integral_comp_comm hi]
    simp only [hz, integral_zero]
  unfold f at hm
  rw [integral_pair (dampedH_integrable hw g) (dampedH_integrable hw z)] at hm
  rw [← Submodule.topologicalClosure_coe, DH_apply, DH_apply]
  exact M.smul_mem Complex.I hm

/-- Approximation in the ambient graph norm, using a single resolvent parameter. -/
theorem mem_closure_smoothGraph (x : domainH) :
    (x.val, H x) ∈ closure (smoothGraph : Set (X × X)) := by
  let w : ℂ := 2 * Complex.I
  have hw : 1 < w.im := by norm_num [w]
  have h (g : X) : (DH w hw g, g + w • DH w hw g) ∈ closure (smoothGraph : Set (X × X)) := by
    refine dense_smoothVectors.induction (P := fun y =>
      (DH w hw y, y + w • DH w hw y) ∈ closure (smoothGraph : Set (X × X))) ?_ ?_ g
    · intro y hy
      let v : domainH := ⟨y, smooth_le_domainH hy⟩
      have hv : (y,H v) ∈ smoothGraph := mem_smoothGraph.mpr ⟨v,hy,rfl⟩
      have he := DH_H hw v
      rw [map_sub, map_smul, sub_eq_iff_eq_add] at he
      rw [show y + w • DH w hw y = DH w hw (H v) from he.symm]
      exact DH_smoothGraph hw hv
    · exact isClosed_closure.preimage ((DH w hw).continuous.prodMk
        (continuous_id.add ((DH w hw).continuous.const_smul w)))
  simpa only [DH_H, sub_add_cancel] using h (H x - w • x.val)

/-- The full ambient graph is closed since the resolvent is a bounded inverse. -/
theorem closed_graphH : IsClosed (range (fun x : domainH => (x.val, H x))) := by
  let w : ℂ := 2 * Complex.I
  have hw : 1 < w.im := by norm_num [w]
  have he : range (fun x : domainH => (x.val, H x)) =
      {p : X × X | DH w hw (p.2 - w • p.1) = p.1} := by
    ext ⟨g,z⟩
    constructor
    · rintro ⟨x,e⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact DH_H hw x
    · intro h
      change DH w hw (z - w • g) = g at h
      refine ⟨⟨_, DH_mem_domainH hw (z - w • g)⟩, Prod.ext h ?_⟩
      have hh := H_DH hw (z - w • g)
      exact (sub_eq_iff_eq_add.mp hh).trans (by rw [h, sub_add_cancel])
  rw [he]
  exact isClosed_eq ((DH w hw).continuous.comp
    (continuous_snd.sub (continuous_fst.const_smul w))) continuous_fst

theorem ambient_graph_core :
    closure (smoothGraph : Set (X × X)) = range (fun x : domainH => (x.val, H x)) := by
  refine Set.Subset.antisymm (closure_minimal ?_ closed_graphH) ?_
  · intro p hp
    obtain ⟨x,_,hx⟩ := mem_smoothGraph.mp hp
    exact ⟨x,hx⟩
  · rintro _ ⟨x,rfl⟩
    exact mem_closure_smoothGraph x

/-- The image of every smooth compact input is in the domain of G. -/
theorem smooth_image_subset_domain (K : X) :
    q K '' (smoothVectors : Set X) ⊆ (domain K : Set (Y K)) := by
  rintro _ ⟨g,hg,rfl⟩
  exact q_mem_domain K ⟨g, smooth_le_domainH hg⟩

/-- Graph closure for the restriction of G to exactly q(C_c^∞). -/
theorem quotient_graph_core (K : X) :
    closure {p : Y K × Y K | p.1 ∈ q K '' (smoothVectors : Set X) ∧ HasG p.1 p.2} =
      {p : Y K × Y K | HasG p.1 p.2} := by
  refine Set.Subset.antisymm (closure_minimal (fun _ h => h.2) (closed_graph K)) ?_
  let F : X × X → Y K × Y K := fun p => (q K p.1, q K p.2)
  have hf : Continuous F := ((q K).continuous.comp continuous_fst).prodMk
    ((q K).continuous.comp continuous_snd)
  have sub : F '' (smoothGraph : Set (X × X)) ⊆
      {p : Y K × Y K | p.1 ∈ q K '' (smoothVectors : Set X) ∧ HasG p.1 p.2} := by
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨x,hx,rfl⟩ := mem_smoothGraph.mp hv
    exact ⟨⟨_,hx,rfl⟩, (G_eq_iff _).mp (G_q K x)⟩
  rintro ⟨y,z⟩ h
  obtain ⟨g,d,hd,rfl,rfl⟩ := hasG_iff_weak_lift.mp (show HasG y z from h)
  let x : domainH := ⟨g, mem_domainH.mpr ⟨d,hd⟩⟩
  refine closure_mono sub (image_closure_subset_closure_image hf
    ⟨_, mem_closure_smoothGraph x, ?_⟩)
  change (q K g, q K (H x)) = (q K g, q K (Complex.I • d))
  rw [H_eq x hd]

/-- Equivalently, in terms of the operator G on its domain subtype. -/
theorem G_core (K : X) :
    closure ((fun y : domain K => (y.val, G K y)) ''
      {y : domain K | y.val ∈ q K '' (smoothVectors : Set X)}) =
      range (fun y : domain K => (y.val, G K y)) := by
  have e : (fun y : domain K => (y.val, G K y)) ''
      {y : domain K | y.val ∈ q K '' (smoothVectors : Set X)} =
      {p : Y K × Y K | p.1 ∈ q K '' (smoothVectors : Set X) ∧ HasG p.1 p.2} := by
    ext ⟨y,z⟩
    constructor
    · rintro ⟨x,hx,he⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨hx, has_G x⟩
    · rintro ⟨hy,hz⟩
      let x : domain K := ⟨y, mem_domain.mpr ⟨z,hz⟩⟩
      exact ⟨x,hy,Prod.ext rfl ((G_eq_iff x).mpr hz)⟩
  rw [e, quotient_graph_core]
  ext ⟨y,z⟩
  constructor
  · intro h
    let x : domain K := ⟨y, mem_domain.mpr ⟨z,h⟩⟩
    exact ⟨x, Prod.ext rfl ((G_eq_iff x).mpr h)⟩
  · rintro ⟨x,he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact has_G x

#check smoothVectors
#print axioms smoothVectors
#check mem_smoothVectors
#print axioms mem_smoothVectors
#check dense_smoothVectors
#print axioms dense_smoothVectors
#check translate_smooth
#print axioms translate_smooth
#check smooth_weak
#print axioms smooth_weak
#check smooth_le_domainH
#print axioms smooth_le_domainH
#check smoothGraph
#print axioms smoothGraph
#check mem_smoothGraph
#print axioms mem_smoothGraph
#check translate_smoothGraph
#print axioms translate_smoothGraph
#check DH_smoothGraph
#print axioms DH_smoothGraph
#check mem_closure_smoothGraph
#print axioms mem_closure_smoothGraph
#check closed_graphH
#print axioms closed_graphH
#check ambient_graph_core
#print axioms ambient_graph_core
#check smooth_image_subset_domain
#print axioms smooth_image_subset_domain
#check quotient_graph_core
#print axioms quotient_graph_core
#check G_core
#print axioms G_core

end HilbertPolya.Spectral.Translation
