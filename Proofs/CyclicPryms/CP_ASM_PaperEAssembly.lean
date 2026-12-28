import Proofs.CyclicPryms.CP_G2_MonodromyInterface
import Proofs.CyclicPryms.CP_G3_NormalBundle

/-!
# Integral Hodge classes and minimum degrees on cyclic Pryms

Here `n + 1` is the base genus. The two geometric imports bring in G1
and the four algebraic calculations A1–A4. We use a single marking in
each comparison. In particular the Hodge groups below are computed from
the variation, independently of the effective cycles.

The lattice, degree, index, pullback cone and octic calculations are
intrinsic to the marked model. The statements about curves quantify over
the geometric comparisons of G1–G3, including the CDK and Bader input
for a very general member. No existence of such comparisons is assumed
for the numerical example.
-/

noncomputable section

namespace Proofs.CyclicPryms.CP_ASM

open CP_A1 CP_A1.Cover
open CP_A2 (HZ L WQ Z degree leastDegree generator)
open CP_G1 (CanonicalComparison MiddleCycles OtherCycles CycleClass powerClass)
open CP_G2 (HodgeMark Hdg hodgeClasses CDKBader)
open scoped ComplexConjugate

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

variable {n : ℕ}

/-! ## Theorem 1.1 -/

/-- Results for the given cycle class map, before choosing an origin for the
three sheets. The last statement allows integer coefficients of either sign. -/
structure MiddleResult (V : HodgeMark n) {Y : Type} [AddCommMonoid Y]
    (g : MiddleCycles n Y) : Prop where
  deck : ∃ k : Fin 3, ∀ j, g.cl (g.lift j) = Z n (k-j)
  distinct : Function.Injective (g.cl ∘ g.lift)
  basis : ∀ x, x ∈ Hdg V n ∧ (x : Coh n) ∈ HZ n (2*n) ↔
    ∃! a : Fin 3 → ℤ, ∑ i, a i • g.cl (g.lift i) = x
  minimum : IsLeast ((fun y => degree (g.cl y)) '' {y | y ≠ 0}) (leastDegree n)
  equality : ∀ y, y ≠ 0 → (degree (g.cl y) = leastDegree n ↔ ∃ i, g.cl y = g.cl (g.lift i))
  components : ∀ i, degree (g.cl (g.lift i)) = leastDegree n ∧ g.lift i ≠ 0 ∧
    ∀ a b, g.lift i = a+b → a = 0 ∨ b = 0
  algebraic : ∀ x ∈ Hdg V n, (x : Coh n) ∈ HZ n (2*n) →
    x ∈ Submodule.span ℤ (Set.range g.cl)

/-- The marked lattice and the sharp bound do not use a Hodge variation.
For the geometric statements the cycle class property and ampleness are
separate from monodromy. In the free effective cycle monoid, a single
component with coefficient one expresses irreducibility and multiplicity. -/
structure TripleCoverResult (n : ℕ) : Prop where
  lattice : ∀ x : Middle n, x ∈ L triple n ↔ ∃! a : Fin 3 → ℤ, ∑ i, a i • Z n i = x
  distinct : Function.Injective (Z n)
  degreeFormula : leastDegree n = 3^(n-1) * ((2*n).factorial : ℝ) / n.factorial
  minimum : IsLeast (degree '' CP_A2.Candidates n) (leastDegree n)
  equality : ∀ x ∈ CP_A2.Candidates n, degree x = leastDegree n ↔ ∃ j, x = Z n j
  canonical : ∀ z : Fin 3 → Middle n, CanonicalComparison triple z →
    (∑ j, z j) = A triple n ∧ ∀ j, degree (z j) = leastDegree n
  primitive : ∀ p ≤ 2*n, generator n p = ((3 : ℂ)^(p-n))⁻¹ • divided (θ triple n) p ∧
    ∀ s : ℂ, s • divided (θ triple n) p ∈ HZ n (2*p) ↔ ∃ a : ℤ, s = (a : ℂ) / 3^(p-n)
  middle : ∀ (V : HodgeMark n), CDKBader triple V →
    ∀ (Y : Type) [AddCommMonoid Y] (g : MiddleCycles n Y),
      (∀ y, g.cl y ∈ Hdg V n) → (∀ y, y ≠ 0 → 0 < degree (g.cl y)) → MiddleResult V g
  multiplicityOne : ∀ (V : HodgeMark n), CDKBader triple V →
    ∀ (X : Type) (g : MiddleCycles n (X →₀ ℕ)),
      (∀ y, g.cl y ∈ Hdg V n) → (∀ y, y ≠ 0 → 0 < degree (g.cl y)) →
      ∀ i, ∃ x : X, g.lift i = Finsupp.single x 1
  other : ∀ (V : HodgeMark n), CDKBader triple V →
    ∀ p (hp : p ≤ 2*n), p ≠ n → ∀ g : OtherCycles n p hp, g.effective ⊆ hodgeClasses V p →
      generator n p ∈ g.effective ∧
      (∀ x, x ∈ hodgeClasses V p ∧ x ∈ HZ n (2*p) ↔ ∃ a : ℤ, x = a • generator n p) ∧
      ∀ x ∈ hodgeClasses V p, x ∈ HZ n (2*p) → x ∈ Submodule.span ℤ g.effective

/-- Theorem 1.1 for triple covers, including both endpoint codimensions.
The generator in codimension p is the divided power scaled by `(3 ^ (p - n))⁻¹`. -/
theorem paperE_theorem_1_1 (hn : 2 ≤ n) : TripleCoverResult n := by
  have pos : 0 < n := by omega
  obtain ⟨_,distinct,minimum,equality,_⟩ := CP_A2.theorem_1_1_gcd hn
  refine ⟨CP_A2.basis_lattice hn, distinct, rfl, minimum, equality, ?_,
    fun _ hp => ⟨rfl, CP_A2.primitive_line hp⟩, ?_, ?_, ?_⟩
  · intro z g
    have sum := (CP_G1.pushforward pos g).1
    rw [(CP_A1.triple_coefficients pos).1, one_smul] at sum
    exact ⟨sum, CP_G2.canonical_degree pos g⟩
  · intro V b Y _ g cycle ample
    obtain ⟨_,_,_,_,_,_,_,bridge⟩ :=
      CP_G2.lemma_6_1_monodromy_invariants pos (show n ≤ 2*n by omega) b
    obtain ⟨H,hH⟩ := (bridge rfl).1 Y g cycle ample
    obtain ⟨basis,bound,atoms⟩ := CP_G1.middle_classes hn g H
    rw [hH] at basis
    obtain ⟨k,hk⟩ := CP_G1.triple_deck_order hn g
    refine ⟨⟨k,fun j => (hk j).1⟩, ?_, basis, ?_, fun y hy => (bound y hy).2, atoms, ?_⟩
    · intro i j hij
      have h := distinct (((hk i).1.symm.trans hij).trans (hk j).1)
      exact sub_right_inj.mp h
    · refine ⟨⟨g.lift 0, (atoms 0).2.1, (atoms 0).1⟩, ?_⟩
      rintro _ ⟨y,hy,rfl⟩
      exact (bound y hy).1
    · intro x hx hz
      obtain ⟨a,ha,_⟩ := (basis x).mp ⟨hx,hz⟩
      rw [← ha]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨g.lift i,rfl⟩)
  · intro V b X g cycle ample i
    exact CP_A2.multiplicity_one hn
      (CP_G1.middleGeometry pos g (CP_G2.middleHodge pos b g cycle ample)) i
  · intro V b p hp hne g cycle
    obtain ⟨_,_,_,_,_,_,_,bridge⟩ := CP_G2.lemma_6_1_monodromy_invariants pos hp b
    obtain ⟨H,hH⟩ := (bridge rfl).2 hne g cycle
    obtain ⟨eff,line⟩ := CP_G1.other_classes hne g H
    rw [hH] at line
    refine ⟨eff,line,?_⟩
    intro x hx hz
    obtain ⟨a,rfl⟩ := (line x).mp ⟨hx,hz⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span eff)

/-! ## Proposition 5.1 and Lemma 6.1 -/

/-- The finite pencil action controls the Abel map for a nonhyperelliptic
triple cover. The variation on either primitive factor controls the Hodge
groups. Only the second calculation uses a very general point. -/
structure PencilAndMonodromy (n : ℕ) : Prop where
  branchGroup : Subgroup.closure (CP_A3.BranchLoops (2*n)) = (CP_A3.total (2*n)).ker
  fixedRank : ∀ (c : Cover) (p : ℕ), p ≤ 2*n →
    Module.finrank ℚ (CP_A3.rationalFixed c n p) = (if p = n then 3 else 1)
  pencil : ∀ (z : Fin 3 → Middle n), CanonicalComparison triple z →
    ∀ P : CP_G2.CanonicalPencil z,
      Subgroup.closure P.loops = (CP_A3.total (2*n)).ker ∧
      Function.Bijective P.norm.index ∧
      ∀ j, degree (z j) = leastDegree n ∧
        (∀ u, IsDomain (P.chart j u).T ∧ IsDomain (P.image j u).S ∧
          IsFractionRing (P.image j u).S (P.generic j u).K ∧
          IsFractionRing (P.chart j u).T (P.generic j u).L ∧
          Module.finrank (P.generic j u).K (P.generic j u).L = 1 ∧
          Function.Bijective (algebraMap (P.generic j u).K (P.generic j u).L) ∧
          (P.image j u).RationalInverse) ∧
        P.norm.abel '' {d | P.norm.label d = j} =
          {b | P.norm.component b = P.norm.index j ∧ 0 < P.norm.h0 b}
  invariants : ∀ (c : Cover) (V : HodgeMark n) (b : CDKBader c V) (p : ℕ), p ≤ 2*n →
    (∀ x : CycleClass n p, (∀ g ∈ b.full, CP_G2.act c g x = x) → x ∈ CP_A3.PrymFixed c n p) ∧
    (∀ x ∈ Hdg V p, x ∈ CP_A3.PrymFixed c n p) ∧
    Hdg V p = CP_A3.rationalFixed c n p ∧
    (p ≠ n → Hdg V p = ℚ ∙ powerClass c n p) ∧
    Hdg V n = (ℚ ∙ A c n) ⊔ WQ c n ∧
    LinearIndependent ℚ ![A c n, CP_A2.B c n, CP_A2.D c n] ∧
    Module.finrank ℚ (Hdg V p) = (if p = n then 3 else 1)

/-- The pencil and variation statements have independent quantifiers. -/
theorem paperE_prop_5_1_and_lemma_6_1 (hn : 0 < n) : PencilAndMonodromy n := by
  refine ⟨CP_A3.full_branch_generation (by omega),
    fun c _ hp => (CP_A3.lemma_6_1_su_invariants c hn hp).2.2.2.2.1, ?_, ?_⟩
  · intro z g P
    exact ⟨(CP_A3.prop_5_1_monodromy_group (by omega) P.simple P.connected).1,
      CP_G2.prop_5_1_birationality hn g P⟩
  · intro c V b p hp
    obtain ⟨full,fixed,eq,line,mid,indep,rank,_⟩ :=
      CP_G2.lemma_6_1_monodromy_invariants hn hp b
    exact ⟨full,fixed,eq,line,mid,indep,rank⟩

/-! ## Theorem 7.1 -/

/-- The comparison is with the full integral lattice L. Both containment
and relative index refer to the subgroup generated by A and the four
classes, without requiring a choice of origin for the input sheets. -/
structure QuadrupleResult (n : ℕ) : Prop where
  normal : CP_G3.normalClass n = (↑((CP_G3.hyperplaneUnit n)⁻¹) : CP_G3.Chow n)
  whitney : CP_G3.normalClass n * (1 + CP_G3.H n) = 1
  selfIntersection : CP_G3.selfIntersection n = (-1)^n
  lattice : ((CP_A4.coords n).range : Set (Middle n)) = L quadruple n
  formula : ∀ j : Fin 4, CP_A4.Q n j = (4 : ℂ)^(n-1) • A quadruple n + (2 : ℂ)^(n-2) •
    (Complex.I ^ j.val • w quadruple n + conj Complex.I ^ j.val • wBar quadruple n)
  representatives : CP_A4.generated (CP_A4.Q n) ≤ (CP_A4.coords n).range ∧
    (CP_A4.generated (CP_A4.Q n)).relIndex (CP_A4.coords n).range = 2^(2*n-2)
  ordered : ∀ (R : Type) [CommRing R] (deg : R →+ ℂ)
    (W : Type) [AddCommGroup W] [Module ℂ W] (y : Fin 4 → Middle n),
    CP_G3.OrderedComparison W deg y →
      (∃ k : Fin 4, ∀ j, y (k-j) = CP_A4.Q n j) ∧
      CP_A4.generated y ≤ (CP_A4.coords n).range ∧
      (CP_A4.generated y).relIndex (CP_A4.coords n).range = 2^(2*n-2)

/-- Theorem 7.1. The kernel description of the model subgroup proves
containment, which relative index alone would not imply. -/
theorem paperE_theorem_7_1_quadruple_index (hn : 2 ≤ n) : QuadrupleResult n := by
  obtain ⟨normal,_,self,_,_,_,formula,lat,index,_,ordered⟩ :=
    CP_G3.theorem_7_1_normal_bundle_and_index hn
  have sub : CP_A4.generated (CP_A4.Q n) ≤ (CP_A4.coords n).range := by
    rw [CP_A4.generated_eq hn]
    rintro _ ⟨v,_,rfl⟩
    exact ⟨v,rfl⟩
  refine ⟨normal, ((CP_G3.normal_bundle_chern_inverse n).2.2.1 _).mpr rfl,
    self, lat, formula, ⟨sub,index⟩, ?_⟩
  intro R _ deg W _ _ y g
  obtain ⟨_,_,_,_,⟨k,hk⟩,idx⟩ := ordered R deg W y g
  have shift : ∀ j, y (k-j) = CP_A4.Q n j := fun j => (hk j).1
  exact ⟨⟨k,shift⟩, (CP_A4.generated_shift shift).symm ▸ sub, idx⟩

/-! ## Corollary 8.1 -/

attribute [local instance] CP_A4.realModule CP_A4.realAct

/-- For triples the scale is one. The same coframe calculation used for
the whole effective set therefore supplies the restriction on each lift. -/
private lemma triple_restriction {t : ℝ} {u : ℂ} (h : CP_A4.HasRestriction triple n t u) :
    CP_A2.Restriction n t u := by
  obtain ⟨r,x,y,b,hb,hg⟩ := h
  have h4 : (4 : ℝ)^n = ((2 : ℝ)^n)^2 := by rw [pow_right_comm]; norm_num
  have hs : (‖b‖ * 2^n)^2 = 1 := by
    apply mul_right_cancel₀ (by positivity : (3 : ℝ)^n ≠ 0)
    rw [mul_pow, ← h4, mul_assoc, one_mul]
    simpa [m] using hb
  have ho : CP_A2.off n b u = b * conj u * 2^n := by
    rw [CP_A2.off, show (4 : ℂ)^n = ((2 : ℂ)^n)^2 by rw [pow_right_comm]; norm_num]
    field_simp
  exact ⟨⟨r,x,y,b,by nlinarith [show 0 ≤ ‖b‖ * 2^n by positivity],by rw [ho,hg]⟩⟩

/-- Cycle class, restriction to resolutions and stability under pullback.
The Hodge space and the presence of a boundary ray are conclusions of
the monodromy and lift calculations. -/
structure EffectiveSet (c : Cover) (V : HodgeMark n) (S : Set (Middle n)) : Prop where
  cycle : S ⊆ (Hdg V n : Set (Middle n))
  restriction : ∀ t u, CP_A4.realize c n (t,u) ∈ S → CP_A4.HasRestriction c n t u
  pull : ∀ v ∈ S, ∀ x y : ℤ, CP_A4.scalar c x y ≠ 0 →
    exteriorPower.map (2*n) (CP_A4.action c n x y) v ∈ S

private lemma effectiveGeometry {c : Cover} {V : HodgeMark n} {S : Set (Middle n)}
    (hn : 0 < n) (b : CDKBader c V) (h : EffectiveSet c V S)
    (lifts : CP_A4.EffectiveLifts n S c) : CP_A4.EffectiveGeometry c n S where
  hodge v hv := by
    rw [← CP_G2.middle_hodge_space hn b]
    exact h.cycle hv
  restriction := h.restriction
  lifts := lifts
  pull := h.pull

/-- The closed cone in real coordinates on the middle exterior power. -/
def ConeFormula (c : Cover) [TopologicalSpace (Middle n)] (S : Set (Middle n)) (s : ℝ) : Prop :=
  CP_A4.closedCone S =
    {v | ∃ (t : ℝ) (u : ℂ), v = (t : ℂ) • A c n + u • w c n + conj u • wBar c n ∧
      s * ‖u‖ ≤ t}

/-- Integral pullbacks of one explicit class suffice. For the full effective
sets the two cover degrees have different comparison maps and scales. -/
structure EffectiveCones (n : ℕ) [TopologicalSpace (Middle n)] : Prop where
  pullbacks : ∀ c, ConeFormula c (CP_A4.pullbacks c n) (Real.sqrt ((m c : ℝ)^n / (χ c n : ℝ)))
  three : ∀ (V : HodgeMark n), CDKBader triple V →
    ∀ S : Set (Middle n), EffectiveSet triple V S →
    ∀ z : Fin 3 → Middle n, (∀ j, z j ∈ S) → CanonicalComparison triple z →
      (∀ j, (z j : Coh n) ∈ HZ n (2*n)) → ConeFormula triple S 1
  four : ∀ (V : HodgeMark n), CDKBader quadruple V →
    ∀ S : Set (Middle n), EffectiveSet quadruple V S →
    ∀ (R : Type) [CommRing R] (deg : R →+ ℂ) (W : Type) [AddCommGroup W] [Module ℂ W]
      (y : Fin 4 → Middle n), (∀ j, y j ∈ S) → CP_G3.OrderedComparison W deg y →
      ConeFormula quadruple S (2^n)

/-- Corollary 8.1 for any Hausdorff real vector topology. The four-sheet
comparison uses the computed normal class of the canonical system. -/
theorem paperE_corollary_8_1_effective_cone (hn : 2 ≤ n)
    [TopologicalSpace (Middle n)] [IsTopologicalAddGroup (Middle n)]
    [ContinuousSMul ℝ (Middle n)] [T2Space (Middle n)] : EffectiveCones n := by
  have pos : 0 < n := by omega
  refine ⟨fun c => (CP_A4.corollary_8_1_closed_effective_cone c hn).1, ?_, ?_⟩
  · intro V b S h z hz g integral
    have lifts : CP_A4.EffectiveLifts n S triple :=
      .three z hz ⟨CP_G1.lift_tests pos g, integral, fun j t u he =>
        triple_restriction (h.restriction t u (show CP_A2.realClass n t u ∈ S from he ▸ hz j))⟩
    rw [← CP_A4.scale_triple n]
    exact (CP_A4.corollary_8_1_closed_effective_cone triple hn).2 S
      (effectiveGeometry pos b h lifts)
  · intro V b S h R _ deg W _ _ y hy g
    have lifts : CP_A4.EffectiveLifts n S quadruple :=
      CP_A4.EffectiveLifts.four y hy (CP_G3.normalCoeff n) (g.orderedData (by omega))
        (CP_G3.normal_bundle_chern_inverse n).2.2.2.1
    rw [← CP_A4.scale_quad n]
    exact (CP_A4.corollary_8_1_closed_effective_cone quadruple hn).2 S
      (effectiveGeometry pos b h lifts)

/-! ## The genus-five example -/

section Octic

open Polynomial
open CP_A3 (octic)

/-- The actual eight distinct complex roots, without a chosen ordering. -/
abbrev OcticRoots := ↥(octic (X : ℂ[X])).roots.toFinset

/-- The numerical calculation does not require a very general cover.
The last clause gives the degree for *any* canonical comparison in genus five. -/
def GenusFiveEightfold : Prop :=
  IsCoprime (octic (X : (ZMod 7)[X])) (derivative (octic (X : (ZMod 7)[X]))) ∧
  Separable (octic (X : ℂ[X])) ∧ (octic (X : ℂ[X])).roots.toFinset.card = 8 ∧
  (∀ x : ℂ, octic x = 0 → x*(x-1)*(x-2)*(x-3)*(x-4)*(x-5)*(1+x)*(1+x^2) ≠ 0) ∧
  octic (0 : ℚ) / octic (1 : ℚ) = 5/4 * (1/2)^3 ∧
  Fintype.card (OcticRoots → ZMod 3) = 6561 ∧
  (∀ s : ZMod 3, Nat.card {v : OcticRoots → ZMod 3 // ∑ i, v i = s} = 2187) ∧
  (∀ j : Fin 3, Nat.card (CP_G2.Choices 4 j) = 2187) ∧
  leastDegree 4 = 45360 ∧
  ∀ z : Fin 3 → Middle 4, CanonicalComparison triple z → ∀ j, degree (z j) = 45360

theorem paperE_genus_5_eightfold : GenusFiveEightfold := by
  obtain ⟨coprime,avoid,ratio⟩ := CP_A3.genus_5_octic_mod_7
  have roots : Fintype.card OcticRoots = 8 :=
    (Fintype.card_coe _).trans CP_G2.octic_eight_roots
  have deg : leastDegree 4 = 45360 := by norm_num [leastDegree, Nat.factorial]
  refine ⟨coprime, CP_G2.octic_separable_complex, CP_G2.octic_eight_roots,
    avoid, ratio, ?_, ?_, fun j => CP_A3.genus_five_lift_count (ZMod.finEquiv 3 j),
    deg, fun _ g j => (CP_G2.canonical_degree (by decide) g j).trans deg⟩
  · rw [Fintype.card_fun, roots, ZMod.card]
    norm_num
  · intro s
    let e := Fintype.equivFinOfCardEq roots
    let reindex : (OcticRoots → ZMod 3) ≃ CP_A3.Labels 8 :=
      Equiv.arrowCongr e (Equiv.refl _)
    have sum_eq (v : OcticRoots → ZMod 3) : ∑ i, reindex v i = ∑ i, v i :=
      e.symm.sum_comp v
    exact (Nat.card_congr (Equiv.subtypeEquiv reindex
      (p := fun v => ∑ i, v i = s) (q := fun v => ∑ i, v i = s)
      (fun v => by rw [sum_eq]))).trans (CP_A3.genus_five_lift_count s)

end Octic

/-- Paper E. The bounds on the base genus and the topology for the
closure statement are local to the results that need them. -/
theorem paperE_main :
    (∀ n : ℕ, 2 ≤ n → TripleCoverResult n) ∧
    (∀ n : ℕ, 0 < n → PencilAndMonodromy n) ∧
    (∀ n : ℕ, 2 ≤ n → QuadrupleResult n) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ [TopologicalSpace (Middle n)] [IsTopologicalAddGroup (Middle n)]
      [ContinuousSMul ℝ (Middle n)] [T2Space (Middle n)], EffectiveCones n) ∧
    GenusFiveEightfold :=
  ⟨fun _ => paperE_theorem_1_1, fun _ => paperE_prop_5_1_and_lemma_6_1,
    fun _ => paperE_theorem_7_1_quadruple_index,
    fun _ hn _ _ _ _ => paperE_corollary_8_1_effective_cone hn, paperE_genus_5_eightfold⟩

end Proofs.CyclicPryms.CP_ASM
