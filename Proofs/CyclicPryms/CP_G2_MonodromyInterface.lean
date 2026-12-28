import Proofs.CyclicPryms.CP_A3_MonodromyAndLie
import Proofs.CyclicPryms.CP_G1_PrymPushforward
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Perfect
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Cyclic Pryms, §§5–6

The pencil comparison concerns the finite cover of the canonical system.
The variation of Hodge structure has a different monodromy group. Its
action on the two complex summands is standard and contragredient.
-/

noncomputable section

namespace Proofs.CyclicPryms.CP_G2

open Module CP_A1 CP_A1.Cover CP_A3 CP_G1
open CP_A2 (degree leastDegree)
open scoped ComplexConjugate

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

variable {n p : ℕ} {c : Cover}

section Octic
open Polynomial

/-- A drop in the degree of the second polynomial on reduction only
contributes powers of the leading coefficient of the first. -/
private lemma monic_resultant_map {R : Type} [Field R] (φ : ℤ →+* R)
    {f : ℤ[X]} (hf : f.Monic) (g : ℤ[X]) :
    φ (resultant f g) = resultant (f.map φ) (g.map φ) := by
  rw [← resultant_map_map, ← hf.natDegree_map φ]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le
    (natDegree_map_le : (g.map φ).natDegree ≤ g.natDegree)
  rw [hk, resultant_add_right_deg _ _ _ _ _ le_rfl, (hf.map φ).coeff_natDegree,
    one_pow, one_mul]

private lemma octic_map {R : Type} [CommRing R] (φ : ℤ →+* R) :
    (octic (X : ℤ[X])).map φ = octic (X : R[X]) := by
  simp [octic]

theorem octic_separable_complex : Separable (octic (X : ℂ[X])) := by
  let f := octic (X : ℤ[X])
  have hm : f.Monic := by unfold f octic; monicity!
  have h (R : Type) [Field R] :
      (Int.castRingHom R) (resultant f f.derivative) =
        resultant (octic (X : R[X])) (derivative (octic (X : R[X]))) := by
    rw [monic_resultant_map _ hm, ← derivative_map, show f = octic (X : ℤ[X]) from rfl, octic_map]
  have hz : resultant f f.derivative ≠ 0 := by
    intro he
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    have hh := h (ZMod 7)
    rw [he, map_zero] at hh
    exact (resultant_eq_zero_iff.mp hh.symm).2 genus_5_octic_mod_7.1
  have hc : (octic (X : ℂ[X])).Monic := by
    rw [← octic_map (Int.castRingHom ℂ)]
    exact hm.map _
  rw [Separable, ← isUnit_resultant_iff_isCoprime hc, ← h ℂ, isUnit_iff_ne_zero]
  change (↑(resultant f f.derivative) : ℂ) ≠ 0
  exact_mod_cast hz

theorem octic_eight_roots : (octic (X : ℂ[X])).roots.toFinset.card = 8 := by
  rw [Multiset.toFinset_card_of_nodup (nodup_roots octic_separable_complex),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots]
  unfold octic
  compute_degree!

end Octic

section Pencil

open CP_A2 (meet meet_A_det triple_root bar_root realClass)

private lemma degree_of_coset (hn : 0 < n) (x : Middle n)
    (hx : x - (1/3 : ℂ) • A triple n ∈ W triple n) :
    degree x = leastDegree n := by
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
  rw [Fin.sum_univ_two] at ha
  change a 0 • w triple n + a 1 • wBar triple n = x - (1/3 : ℂ) • A triple n at ha
  have hw : meet (A triple n) (w triple n) = 0 := meet_A_det hn _ triple_root
  have hb : meet (A triple n) (wBar triple n) = 0 := meet_A_det hn _ bar_root
  have he : meet (A triple n) x = meet (A triple n) (realClass n (1/3) 0) := by
    rw [← sub_add_cancel x ((1/3 : ℂ) • A triple n), ← ha]
    simp [meet, mul_add, realClass] at hw hb ⊢
    simp [hw,hb]
  have hA : (θ triple n : Coh n)^n = (n.factorial : ℂ) • (A triple n : Coh n) :=
    (smul_inv_smul₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) _).symm
  calc
    degree x = degree (realClass n (1/3) 0) := by
      simp only [degree,hA,mul_smul_comm,map_smul]
      rw [← meet, ← meet, CP_A2.meet_comm x, he, CP_A2.meet_comm]
    _ = leastDegree n := by rw [CP_A2.degree_scale hn]; ring

/-- This degree precedes integrality, birationality and any generic Hodge
calculation. Both arguments of each intersection pairing are middle classes. -/
theorem canonical_degree (hn : 0 < n) {z : Fin 3 → Middle n}
    (g : CanonicalComparison triple z) (j : Fin 3) : degree (z j) = leastDegree n := by
  apply degree_of_coset hn
  rw [← (triple_coefficients hn).2]
  exact (pushforward hn g).2 j

/-- The generic sheets above the reduced-divisor locus, with fixed label. -/
abbrev Choices (n : ℕ) (j : Fin 3) :=
  {a : Labels (2*n) // ∑ i, a i = ZMod.finEquiv 3 j}

/-- Affine comparison for the pullback of a nonempty affine open of the
canonical system. The evaluations split the reduced generic algebra:
their common kernel is zero after inverting the nonzero base elements.
Continuation along a pencil loop transports evaluations by field automorphisms. -/
structure PencilChart (S : Set (Wreath (2*n))) (j : Fin 3) where
  R : Type
  [ringR : CommRing R]
  [base : IsDomain R]
  T : Type
  [ringT : CommRing T]
  [alg : Algebra R T]
  [finite : Module.Finite R T]
  [flat : Module.Flat R T]
  Ω : Type
  [field : Field Ω]
  ev : Choices n j → T →+* Ω
  split : ∀ x, (∀ a, ev a x = 0) → ∃ r : R, r ≠ 0 ∧ r • x = 0
  continuation : ∀ a b : Choices n j, ∀ g ∈ Subgroup.closure S, onLifts g a.val = b.val →
    ∃ σ : Ω ≃+* Ω, ∀ x, σ (ev a x) = ev b x

attribute [instance] PencilChart.ringR PencilChart.base PencilChart.ringT PencilChart.alg
  PencilChart.finite PencilChart.flat PencilChart.field

theorem pencil_domain (hn : 0 < n) {S : Set (Wreath (2*n))}
    (hs : S ⊆ BranchLoops (2*n)) (hc : PointTransitive (Subgroup.closure S))
    {j : Fin 3} (U : PencilChart S j) : IsDomain U.T := by
  let a : Choices n j := fibreEquiv (⟨0,by omega⟩ : Fin (2*n)) (ZMod.finEquiv 3 j) 1
  have orbit := (prop_5_1_monodromy_group (by omega) hs hc).2.2.2.2.2.2
  apply Function.Injective.isDomain (U.ev a)
  intro x y hxy
  obtain ⟨r,hr,h⟩ := U.split (x-y) fun b => by
    obtain ⟨g,hg,he⟩ := (orbit a.val b.val).mpr (a.property.trans b.property.symm)
    obtain ⟨σ,hσ⟩ := U.continuation a b g hg he
    rw [← hσ, map_sub, hxy, sub_self, map_zero]
  exact sub_eq_zero.mp ((smul_eq_zero_iff_right hr).mp h)

/-- A finite, nonempty complete linear system over an infinite field has
exactly one point. In positive dimension its first affine line already
has infinitely many points. -/
theorem finite_linear_system (F : Type) [Field F] [Infinite F] (r : ℕ)
    [Finite (Projectivization F (Fin (r+1) → F))] :
    r = 0 ∧ Nat.card (Projectivization F (Fin (r+1) → F)) = 1 := by
  cases r with
  | zero =>
    refine ⟨rfl, Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y => ?_⟩,inferInstance⟩⟩
    apply Projectivization.submodule_injective
    have ht (z : Projectivization F (Fin (0+1) → F)) : z.submodule = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [z.finrank_submodule]; simp)
    rw [ht, ht]
  | succ r =>
    let v (t : F) : Fin (r+2) → F := fun k => if k = 0 then 1 else t
    have hv (t : F) : v t ≠ 0 := fun h => by simpa [v] using congrFun h 0
    let f (t : F) := Projectivization.mk F (v t) (hv t)
    have hf : Function.Injective f := by
      intro x y h
      obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp h
      have ha1 : a = 1 := by simpa [v] using congrFun ha 0
      simpa [v,ha1] using (congrFun ha (⟨1,by omega⟩ : Fin (r+2))).symm
    have : Finite F := Finite.of_injective f hf
    exact (not_finite F).elim

/-- K is the function field of the reduced Abel image, L that of the
source chart. The pushforward convention kills dimension drops. Once
generically finite, geometric points of the generic fibre are embeddings
over K and the Abel fibre is the complete linear system of its bundle.
The comparison supplies no finiteness, fibre dimension or multiplicity. -/
structure GenericAbel (T : Type) [CommRing T] (x : Middle n) where
  K : Type
  [fieldK : Field K]
  [charK : CharZero K]
  L : Type
  [fieldL : Field L]
  [source : Algebra T L]
  fractions : IsDomain T → IsFractionRing T L
  [pullback : Algebra K L]
  Ω : Type
  [fieldΩ : Field Ω]
  [closed : IsAlgClosed Ω]
  [overK : Algebra K Ω]
  drop : IsDomain T → ¬ FiniteDimensional K L → x = 0
  completeSystem : IsDomain T → FiniteDimensional K L →
    ∃ r : ℕ, Nonempty ((L →ₐ[K] Ω) ≃ Projectivization Ω (Fin (r+1) → Ω))

attribute [instance] GenericAbel.fieldK GenericAbel.charK GenericAbel.fieldL
  GenericAbel.source GenericAbel.pullback GenericAbel.fieldΩ GenericAbel.closed GenericAbel.overK

theorem generic_birational {T : Type} [CommRing T] {x : Middle n}
    (g : GenericAbel T x) (ht : IsDomain T) (hx : degree x ≠ 0) :
    IsFractionRing T g.L ∧ finrank g.K g.L = 1 ∧ Function.Bijective (algebraMap g.K g.L) := by
  have hf : FiniteDimensional g.K g.L := by
    by_contra h
    exact hx (by rw [g.drop ht h]; simp [degree])
  obtain ⟨r,⟨e⟩⟩ := g.completeSystem ht hf
  have : Infinite g.Ω := Infinite.of_injective (algebraMap g.K g.Ω) (algebraMap g.K g.Ω).injective
  have : Finite (Projectivization g.Ω (Fin (r+1) → g.Ω)) := Finite.of_equiv _ e
  have h1 : finrank g.K g.L = 1 := by
    rw [← AlgHom.natCard_of_splits g.K g.L g.Ω (fun _ => IsAlgClosed.splits _),
      Nat.card_congr e, (finite_linear_system g.Ω r).2]
  exact ⟨g.fractions ht,h1,Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h1⟩

/-- Marking of the norm fibre, before translation. P is integral homology
downstairs. The covering character has kernel the periods lifting to loops.
The period of the chosen representative changes by a loop of character
one when a single lift is moved. Constancy on an integral component is
used separately from this path calculation. -/
structure NormMark where
  P : Type
  [group : AddCommGroup P]
  character : P →+ ZMod 3
  Divisor : Type
  Bundle : Type
  label : Divisor → Fin 3
  abel : Divisor → Bundle
  period : Bundle → P
  origin : Fin 3 → Divisor
  marked : ∀ j, label (origin j) = j
  step : ∀ j, character (period (abel (origin (j+1))) - period (abel (origin j))) = 1
  h0 : Bundle → ℕ
  sections : ∀ b, {d // abel d = b} ≃ Projectivization ℂ (Fin (h0 b) → ℂ)

attribute [instance] NormMark.group

def NormMark.component (m : NormMark) (b : m.Bundle) : m.P ⧸ m.character.ker :=
  m.period b

def NormMark.index (m : NormMark) (j : Fin 3) := m.component (m.abel (m.origin j))

lemma component_bijection (m : NormMark) : Function.Bijective m.index := by
  let e := QuotientAddGroup.kerLift m.character
  have he : Function.Injective e := QuotientAddGroup.kerLift_injective m.character
  have hs (j : Fin 3) : e (m.index (j+1)) = e (m.index j) + 1 := by
    have h := m.step j
    rw [map_sub, sub_eq_iff_eq_add, add_comm (1 : ZMod 3)] at h
    exact h
  have h (j : Fin 3) : e (m.index j) = e (m.index 0) + ZMod.finEquiv 3 j := by
    fin_cases j
    · exact (add_zero _).symm
    · exact hs 0
    · rw [show (⟨2,by decide⟩ : Fin 3) = 1+1 by decide, hs, show (1 : Fin 3) = 0+1 by decide,
        hs 0, add_assoc]
      rfl
  constructor
  · intro i j hij
    apply (ZMod.finEquiv 3).injective
    exact add_left_cancel ((h i).symm.trans ((congrArg e hij).trans (h j)))
  · intro y
    refine ⟨(ZMod.finEquiv 3).symm (e y - e (m.index 0)), he ?_⟩
    rw [h, RingEquiv.apply_symm_apply, add_comm, sub_add_cancel]

lemma effective_image (m : NormMark)
    (hc : ∀ d, m.component (m.abel d) = m.index (m.label d)) (j : Fin 3) :
    m.abel '' {d | m.label d = j} = {b | m.component b = m.index j ∧ 0 < m.h0 b} := by
  ext b
  constructor
  · rintro ⟨d,hd,rfl⟩
    refine ⟨(hc d).trans (congrArg m.index hd),Nat.pos_of_ne_zero fun h => ?_⟩
    let v := m.sections (m.abel d) ⟨d,rfl⟩
    apply v.rep_nonzero
    funext i
    have := i.isLt
    omega
  · rintro ⟨hi,hb⟩
    let v : Fin (m.h0 b) → ℂ := fun _ => 1
    have hv : v ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0,hb⟩)
    obtain ⟨d,hd⟩ := (m.sections b).symm (Projectivization.mk ℂ v hv)
    refine ⟨d,(component_bijection m).1 ?_,hd⟩
    rw [← hc,hd,hi]

/-- Choose affine charts small enough that their Abel images lie in
affine opens as well. The reduced image ring is represented by functions
on that image. Its pullback is specified pointwise, and the field map
extends this very pullback. Components of the norm fibre are open and
closed, so their characteristic functions are regular. -/
structure AbelChart (m : NormMark) (j : Fin 3) {T : Type} [CommRing T]
    {x : Middle n} (g : GenericAbel T x) where
  points : Set m.Divisor
  label : ∀ d ∈ points, m.label d = j
  atOrigin : m.origin j ∈ points
  eval : ∀ d ∈ points, T →+* ℂ
  S : Subring ((m.abel '' points) → ℂ)
  pull : S →+* T
  onPoints : ∀ (f : S) d (hd : d ∈ points),
    eval d hd (pull f) = f.val ⟨m.abel d,d,hd,rfl⟩
  clopen : ∀ y, ∃ e : S, e*e = e ∧ ∀ b, e.val b = 1 ↔ m.component b.val = y
  [target : Algebra S g.K]
  fractions : IsDomain T → IsFractionRing S g.K
  extendsPull : ∀ f : S, algebraMap g.K g.L (algebraMap S g.K f) =
    algebraMap T g.L (pull f)

attribute [instance] AbelChart.target

namespace AbelChart
variable {m : NormMark} {j : Fin 3} {T : Type} [CommRing T]
  {x : Middle n} {g : GenericAbel T x} (C : AbelChart m j g)

lemma pull_injective : Function.Injective C.pull := by
  intro f h he
  apply Subtype.ext
  funext b
  obtain ⟨b,d,hd,rfl⟩ := b
  rw [← C.onPoints f d hd,he,C.onPoints]

/-- An idempotent equal to one at the chosen origin is one everywhere
on this integral chart. -/
lemma same_component (ht : IsDomain T) (d : m.Divisor) (hd : d ∈ C.points) :
    m.component (m.abel d) = m.index j := by
  have : IsDomain C.S := C.pull_injective.isDomain C.pull
  obtain ⟨e,he,hv⟩ := C.clopen (m.index j)
  let b : m.abel '' C.points := ⟨_,m.origin j,C.atOrigin,rfl⟩
  have hn : e ≠ 0 := fun h => by
    have h1 := (hv b).mpr rfl
    rw [h] at h1
    exact zero_ne_one h1
  have h1 : e = 1 := mul_left_cancel₀ hn (he.trans (mul_one _).symm)
  exact (hv ⟨_,d,hd,rfl⟩).mp (by rw [h1]; rfl)

/-- Every source coordinate is a rational function of the Abel image
coordinates, with denominator nonzero in the source ring. -/
def RationalInverse : Prop :=
  ∀ t : T, ∃ a b : C.S, C.pull b ≠ 0 ∧ C.pull a = t * C.pull b

lemma rational_inverse (ht : IsDomain T) (hs : Function.Surjective (algebraMap g.K g.L)) :
    C.RationalInverse := by
  have : IsDomain C.S := C.pull_injective.isDomain C.pull
  have : IsFractionRing C.S g.K := C.fractions ht
  have : IsFractionRing T g.L := g.fractions ht
  intro t
  obtain ⟨z,hz⟩ := hs (algebraMap T g.L t)
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective C.S z
  have hne : C.pull b ≠ 0 :=
    (map_ne_zero_iff C.pull C.pull_injective).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  refine ⟨a,b,hne,IsFractionRing.injective T g.L ?_⟩
  rw [map_div₀,C.extendsPull,C.extendsPull] at hz
  rw [map_mul]
  exact (div_eq_iff (IsFractionRing.to_map_eq_zero_iff.not.mpr hne)).mp hz

end AbelChart

/-- Geometric inputs for the nonhyperelliptic canonical pencil. An
embedding gives simple branch loops, and connectedness of the cover
gives transitivity on points. U indexes an affine cover of the
integral base by neighbourhoods of the marked fibre. The chart and
generic comparisons concern the same Tⱼ and the same pushforward as
the canonical comparison. -/
structure CanonicalPencil (z : Fin 3 → Middle n) where
  loops : Set (Wreath (2*n))
  simple : loops ⊆ BranchLoops (2*n)
  connected : PointTransitive (Subgroup.closure loops)
  U : Type
  [covered : Nonempty U]
  chart : ∀ j : Fin 3, U → PencilChart loops j
  generic : ∀ j u, GenericAbel (chart j u).T (z j)
  norm : NormMark
  image : ∀ j u, AbelChart norm j (generic j u)
  cover : ∀ d, ∃ u, d ∈ (image (norm.label d) u).points

/-- Proposition 5.1 in affine coordinates and function fields. Integrality
is on every chart, and the isomorphism is the actual Abel pullback.
The last equality is the reduced image, before translation. -/
theorem prop_5_1_birationality (hn : 0 < n) {z : Fin 3 → Middle n}
    (g : CanonicalComparison triple z) (P : CanonicalPencil z) :
    Function.Bijective P.norm.index ∧
    ∀ j, degree (z j) = leastDegree n ∧
      (∀ u, IsDomain (P.chart j u).T ∧
        IsDomain (P.image j u).S ∧
        IsFractionRing (P.image j u).S (P.generic j u).K ∧
        IsFractionRing (P.chart j u).T (P.generic j u).L ∧
        finrank (P.generic j u).K (P.generic j u).L = 1 ∧
        Function.Bijective (algebraMap (P.generic j u).K (P.generic j u).L) ∧
        (P.image j u).RationalInverse) ∧
      P.norm.abel '' {d | P.norm.label d = j} =
        {b | P.norm.component b = P.norm.index j ∧ 0 < P.norm.h0 b} := by
  have hi (j u) := pencil_domain hn P.simple P.connected (P.chart j u)
  refine ⟨component_bijection _,fun j => ⟨canonical_degree hn g j,fun u => ⟨hi j u,?_⟩,
    effective_image _ ?_ j⟩⟩
  · obtain ⟨hf,hr,hb⟩ := generic_birational (P.generic j u) (hi j u)
      (by rw [canonical_degree hn g]; exact (CP_A2.least_pos n).ne')
    have ht := hi j u
    exact ⟨(P.image j u).pull_injective.isDomain (P.image j u).pull,
      (P.image j u).fractions ht,hf,hr,hb,(P.image j u).rational_inverse ht hb.2⟩
  · intro d
    obtain ⟨u,hu⟩ := P.cover d
    exact (P.image _ u).same_component (hi _ u) d hu

end Pencil

section Representation
open Matrix

abbrev GLP (n : ℕ) := GeneralLinearGroup (Half n) ℂ
abbrev SLP (n : ℕ) := SpecialLinearGroup (Half n) ℂ

/-- Write the column in the interleaved basis, using the split indices
for both matrix entries. -/
def column (M : Mat (Half n)) (v : Fin (2*n) → Forms n) (j : Fin (2*n)) :=
  ∑ i, M (reindexHalf n i) (reindexHalf n j) • v i

def blocks (c : Cover) (M N : Mat (Half n)) : Module.End ℂ (Forms n) :=
  (frame c n).constr ℂ (Sum.elim
    (column M (frame c n ∘ Sum.inl)) (column N (frame c n ∘ Sum.inr)))

/-- The action on H¹ of the full group. The dual block uses the inverse
even when the determinant is not one. -/
def groupAction (c : Cover) (g : GLP n) : Module.End ℂ (Forms n) :=
  blocks c g.val (g⁻¹).valᵀ

/-- The two column formulas in the original split indexing. -/
lemma groupAction_frame (c : Cover) (g : GLP n) (j : Half n) :
    groupAction c g (frame c n (.inl ((reindexHalf n).symm j))) =
      ∑ i : Half n, g.val i j • frame c n (.inl ((reindexHalf n).symm i)) ∧
    groupAction c g (frame c n (.inr ((reindexHalf n).symm j))) =
      ∑ i : Half n, (g⁻¹).val j i • frame c n (.inr ((reindexHalf n).symm i)) := by
  constructor <;>
    rw [← (reindexHalf n).sum_comp] <;>
    simp only [groupAction,blocks,Basis.constr_basis,Sum.elim_inl,Sum.elim_inr,column,
      transpose_apply,Function.comp_apply,Equiv.apply_symm_apply,Equiv.symm_apply_apply]

def act (c : Cover) (g : GLP n) : Coh n →ₐ[ℂ] Coh n :=
  ExteriorAlgebra.map (groupAction c g)

lemma blocks_one (c : Cover) (n : ℕ) :
    blocks c (1 : Mat (Half n)) 1 = LinearMap.id := by
  apply (frame c n).ext
  rintro (i|i) <;> simp [blocks,column,one_apply,ite_smul]

private lemma column_mul (M N : Mat (Half n)) (v : Fin (2*n) → Forms n)
    (f : Module.End ℂ (Forms n)) (hf : ∀ i, f (v i) = column M v i) (j : Fin (2*n)) :
    column (M*N) v j = f (column N v j) := by
  simp only [column,map_sum,map_smul,hf,mul_apply]
  simp_rw [← (reindexHalf n).sum_comp
    (fun k => M _ k * N k (reindexHalf n j)), Finset.sum_smul]
  rw [Finset.sum_comm]
  simp only [Finset.smul_sum,smul_smul,mul_comm]

lemma blocks_mul (c : Cover) (M N M' N' : Mat (Half n)) :
    blocks c (M*M') (N*N') = (blocks c M N).comp (blocks c M' N') := by
  apply (frame c n).ext
  rintro (j|j) <;>
    simp only [LinearMap.comp_apply,blocks,Basis.constr_basis,Sum.elim_inl,Sum.elim_inr] <;>
    apply column_mul <;> intro i <;> simp only [Function.comp_apply,Basis.constr_basis,
      Sum.elim_inl,Sum.elim_inr]

lemma groupAction_mul (c : Cover) (g h : GLP n) :
    groupAction c (g*h) = (groupAction c g).comp (groupAction c h) := by
  simp only [groupAction,_root_.mul_inv_rev,Units.val_mul,transpose_mul,blocks_mul]

@[instance_reducible] def exteriorAction (c : Cover) (n : ℕ) : MulAction (GLP n) (Coh n) where
  smul := fun g x => act c g x
  one_smul x := by
    have h : groupAction c (1 : GLP n) = LinearMap.id := by
      simp only [groupAction,inv_one,Units.val_one,transpose_one,blocks_one]
    change act c 1 x = x
    simp [act,h]
  mul_smul g h x := by
    change act c (g*h) x = act c g (act c h x)
    simp only [act,groupAction_mul,← ExteriorAlgebra.map_comp_map,AlgHom.comp_apply]

/-- Polynomial extension of the action restricted to SL. -/
def polynomialAction (c : Cover) (M : Mat (Half n)) : Coh n →ₐ[ℂ] Coh n :=
  ExteriorAlgebra.map (blocks c M M.adjugateᵀ)

lemma act_special (c : Cover) (g : SLP n) :
    act c (SpecialLinearGroup.toGL g) = polynomialAction c g.val := rfl

/-- Finite sums of polynomial multiples of constant exterior vectors. -/
private inductive PolyVec (n : ℕ) : (Mat (Half n) → Coh n) → Prop
  | term (P : Equations (Half n)) (x : Coh n) : PolyVec n (fun M => value P M • x)
  | add {f g} : PolyVec n f → PolyVec n g → PolyVec n (fun M => f M + g M)

private lemma PolyVec.const (x : Coh n) : PolyVec n (fun _ => x) := by
  simpa [value] using PolyVec.term (n := n) 1 x

private lemma PolyVec.smul {f} (a : ℂ) (h : PolyVec n f) :
    PolyVec n (fun M => a • f M) := by
  induction h with
  | term P x => simpa only [smul_comm a] using PolyVec.term P (a • x)
  | add _ _ ih ik => simp only [smul_add]; exact ih.add ik

private lemma PolyVec.mul {f g} (h : PolyVec n f) (k : PolyVec n g) :
    PolyVec n (fun M => f M * g M) := by
  induction h with
  | add _ _ ih ik => simp only [add_mul]; exact ih.add ik
  | term P x =>
    induction k with
    | add _ _ ih ik => simp only [mul_add]; exact ih.add ik
    | term Q y =>
      simpa only [value,map_mul,smul_mul_assoc,mul_smul_comm,smul_smul] using
        PolyVec.term (Q*P) (x*y)

private lemma PolyVec.sum {I : Type} [Fintype I] (f : I → Mat (Half n) → Coh n)
    (h : ∀ i, PolyVec n (f i)) : PolyVec n (fun M => ∑ i, f i M) := by
  classical
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

private lemma PolyVec.test {f} (h : PolyVec n f) (l : Dual ℂ (Coh n)) :
    ∃ P : Equations (Half n), ∀ M, value P M = l (f M) := by
  induction h with
  | term P x => exact ⟨P * MvPolynomial.C (l x), by simp [value]⟩
  | add _ _ ih ik =>
    obtain ⟨P,hP⟩ := ih
    obtain ⟨Q,hQ⟩ := ik
    exact ⟨P+Q,fun M => by rw [map_add,← hP,← hQ]; simp [value]⟩

private lemma adjugate_entry (i j : Half n) :
    ∃ P : Equations (Half n), ∀ M, value P M = M.adjugate i j := by
  let X : Matrix (Half n) (Half n) (Equations (Half n)) :=
    Matrix.of fun k l => MvPolynomial.X (k,l)
  refine ⟨X.adjugate i j, fun M => ?_⟩
  let φ := MvPolynomial.eval (fun k : Half n × Half n => M k.1 k.2)
  have he : φ.mapMatrix X = M := by ext; simp [φ,X]
  change φ.mapMatrix X.adjugate i j = _
  rw [RingHom.map_adjugate,he]

private lemma polynomial_orbit (c : Cover) (x : Coh n) :
    PolyVec n (fun M => polynomialAction c M x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a => simp only [AlgHom.commutes]; exact .const _
  | add x y hx hy => simp only [map_add]; exact hx.add hy
  | mul x y hx hy => simp only [map_mul]; exact hx.mul hy
  | «ι» v =>
    simp only [polynomialAction,ExteriorAlgebra.map_apply_ι]
    rw [← (frame c n).sum_repr v]
    simp only [map_sum,map_smul]
    refine PolyVec.sum _ fun k => PolyVec.smul _ ?_
    rcases k with j|j <;>
      simp only [blocks,Basis.constr_basis,Sum.elim_inl,Sum.elim_inr,column,
        transpose_apply,map_sum,map_smul] <;> refine PolyVec.sum _ fun i => ?_
    · simpa [value] using PolyVec.term (MvPolynomial.X (reindexHalf n i,reindexHalf n j))
        (ExteriorAlgebra.ι ℂ (frame c n (.inl i)))
    · obtain ⟨P,hP⟩ := adjugate_entry (reindexHalf n j) (reindexHalf n i)
      simpa only [hP,Function.comp_apply] using
        PolyVec.term P (ExteriorAlgebra.ι ℂ (frame c n (.inr i)))

/-- Invariance on a finite-index arithmetic subgroup extends to every
determinant-one matrix by polynomial equations on the exterior algebra. -/
theorem extend_to_SL (hn : 0 < n) {Γ : Subgroup (SLP n)}
    (hb : Γ.relIndex (arithmeticGroup c n) ≠ 0) (x : Coh n)
    (hx : ∀ g ∈ Γ, act c (SpecialLinearGroup.toGL g) x = x) :
    ∀ M : Mat (Half n), M.det = 1 → polynomialAction c M x = x := by
  intro M hd
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  obtain ⟨P,hP⟩ := (polynomial_orbit c x).test l
  have he (N : Mat (Half n)) : value (P - MvPolynomial.C (l x)) N =
      l (polynomialAction c N x - x) := by
    rw [map_sub,← hP]
    simp [value]
  rw [← he]
  apply finite_index_zariski_density hn hb _ _ M hd
  intro g hg
  rw [he,← act_special, hx g hg,sub_self,map_zero]

end Representation

section Differentiation
open Matrix HodgeLean.Foundations.Lefschetz
open scoped Topology
local notation "ι" => ExteriorAlgebra.ι ℂ

/-- Finite vector sums with differentiable scalar coefficients at 1.
This avoids imposing a norm on the exterior algebra. Testing against
all linear functionals gives uniqueness of the indicated derivative. -/
private inductive Tangent (n : ℕ) : (ℂ → Coh n) → Coh n → Prop
  | term {f : ℂ → ℂ} {a : ℂ} (h : HasDerivAt f a 1) (x : Coh n) :
      Tangent n (fun t => f t • x) (a • x)
  | add {f g x y} : Tangent n f x → Tangent n g y →
      Tangent n (fun t => f t + g t) (x+y)

private lemma Tangent.const (x : Coh n) : Tangent n (fun _ => x) 0 := by
  simpa using Tangent.term (hasDerivAt_const (1 : ℂ) (1 : ℂ)) x

private lemma Tangent.smul {f x} (a : ℂ) (h : Tangent n f x) :
    Tangent n (fun t => a • f t) (a • x) := by
  induction h with
  | term hd v => simpa only [smul_comm a] using Tangent.term hd (a • v)
  | add _ _ ih ik => simp only [smul_add]; exact ih.add ik

private lemma Tangent.sum {I : Type} [Fintype I] (f : I → ℂ → Coh n) (x : I → Coh n)
    (h : ∀ i, Tangent n (f i) (x i)) :
    Tangent n (fun t => ∑ i, f i t) (∑ i, x i) := by
  classical
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

private lemma Tangent.mul {f g x y} (h : Tangent n f x) (k : Tangent n g y) :
    Tangent n (fun t => f t * g t) (x * g 1 + f 1 * y) := by
  induction h with
  | add _ _ ih ik =>
    simp only [add_mul]
    rw [add_add_add_comm]
    exact ih.add ik
  | term hf v =>
    induction k with
    | add _ _ ih ik =>
      simp only [mul_add]
      rw [add_add_add_comm]
      exact ih.add ik
    | term hg w =>
      simpa only [Pi.mul_apply,smul_mul_assoc,mul_smul_comm,smul_smul,add_smul,
        mul_comm (_ : ℂ)] using Tangent.term (hf.mul hg) (v*w)

private lemma Tangent.test {f x} (h : Tangent n f x) (l : Dual ℂ (Coh n)) :
    HasDerivAt (fun t => l (f t)) (l x) 1 := by
  induction h with
  | term hd v => simpa [smul_eq_mul] using hd.mul_const (l v)
  | add _ _ ih ik => simp only [map_add]; exact ih.add ik

private lemma Tangent.zero {f x} (h : Tangent n f x) (v : Coh n)
    (hv : ∀ᶠ t in 𝓝 (1 : ℂ), f t = v) : x = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  exact (h.test l).unique ((hasDerivAt_const _ (l v)).congr_of_eventuallyEq
    (hv.mono fun _ ht => congrArg l ht))

private lemma blocks_deriv (c : Cover) (M N : ℂ → Mat (Half n)) (A B : Mat (Half n))
    (hM : ∀ i j, HasDerivAt (fun t => M t i j) (A i j) 1)
    (hN : ∀ i j, HasDerivAt (fun t => N t i j) (B i j) 1) (v : Forms n) :
    Tangent n (fun t => ι (blocks c (M t) (N t) v)) (ι (blocks c A B v)) := by
  rw [← (frame c n).sum_repr v]
  simp only [map_sum,map_smul]
  refine Tangent.sum _ _ fun k => Tangent.smul _ ?_
  rcases k with j|j <;>
    simp only [blocks,Basis.constr_basis,Sum.elim_inl,Sum.elim_inr,column,map_sum,map_smul] <;>
    refine Tangent.sum _ _ fun i => ?_
  · exact .term (hM _ _) _
  · exact .term (hN _ _) _

private lemma exterior_deriv (c : Cover) (M N : ℂ → Mat (Half n)) (A B : Mat (Half n))
    (hM : ∀ i j, HasDerivAt (fun t => M t i j) (A i j) 1)
    (hN : ∀ i j, HasDerivAt (fun t => N t i j) (B i j) 1)
    (hm : M 1 = 1) (hn : N 1 = 1)
    (D : Module.End ℂ (Coh n)) (prod : ∀ x y, D (x*y) = D x * y + x * D y)
    (gen : ∀ v, D (ι v) = ι (blocks c A B v)) (x : Coh n) :
    Tangent n (fun t => ExteriorAlgebra.map (blocks c (M t) (N t)) x) (D x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a =>
    have h := prod 1 1
    simp only [one_mul,mul_one] at h
    have h1 : D 1 = 0 := by exact add_left_cancel (h.symm.trans (add_zero _).symm)
    simp only [Algebra.algebraMap_eq_smul_one,map_smul,map_one,h1,smul_zero]
    exact .const _
  | «ι» v =>
    simp only [ExteriorAlgebra.map_apply_ι,gen]
    exact blocks_deriv c M N A B hM hN v
  | add x y hx hy => simp only [map_add]; exact hx.add hy
  | mul x y hx hy =>
    simp only [map_mul,prod]
    simpa only [hm,hn,blocks_one,ExteriorAlgebra.map_id,AlgHom.id_apply] using hx.mul hy

private lemma infinitesimal_generator (c : Cover) (i j : Fin (2*n)) (v : Forms n) :
    infinitesimal (frame c n) i j (ι v) =
      ι (blocks c (single (reindexHalf n i) (reindexHalf n j) 1)
        (-single (reindexHalf n j) (reindexHalf n i) 1) v) := by
  have hs (a b k : Fin (2*n)) (u : Fin (2*n) → Forms n) :
      column (single (reindexHalf n a) (reindexHalf n b) 1) u k =
        if b = k then u a else 0 := by
    simp [column,single_apply,ite_and,ite_smul]
  have hneg (M : Mat (Half n)) (u : Fin (2*n) → Forms n) (k) :
      column (-M) u k = -column M u k := by simp [column]
  simp only [infinitesimal,LinearMap.sub_apply,replace_formula,interior_ι,
    Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one,blocks,
    Basis.constr_apply_fintype,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    hneg,hs]
  simp [Basis.coord_apply,Basis.equivFun_apply,smul_ite,sub_eq_add_neg]

private lemma blocks_sub (c : Cover) (M N M' N' : Mat (Half n)) :
    blocks c (M-M') (N-N') = blocks c M N - blocks c M' N' := by
  apply (frame c n).ext
  rintro (j|j) <;> simp [blocks,column,sub_smul,Finset.sum_sub_distrib]

/-- Along a path in SL we may exhibit the inverse explicitly. -/
private lemma along_SL (c : Cover) (x : Coh n)
    (hx : ∀ M : Mat (Half n), M.det = 1 → polynomialAction c M x = x)
    (M N : Mat (Half n)) (hd : M.det = 1) (hi : M * N = 1) :
    ExteriorAlgebra.map (blocks c M Nᵀ) x = x := by
  have ha : M.adjugate = N := by
    calc
      M.adjugate = M.adjugate * (M*N) := by rw [hi,mul_one]
      _ = N := by rw [← mul_assoc,adjugate_mul,hd,one_smul,one_mul]
  rw [← ha]
  exact hx M hd

private lemma transvection_deriv {I : Type} [DecidableEq I] (i j : I)
    (f : ℂ → ℂ) (a : ℂ) (h : HasDerivAt f a 1) (k l : I) :
    HasDerivAt (fun t => transvection i j (f t) k l) (single i j a k l) 1 := by
  by_cases he : i = k ∧ j = l
  · simpa [transvection,single_apply,he] using h.const_add ((1 : Mat I) k l)
  · simp only [transvection,Matrix.add_apply,single_apply,ite_eq_right he,add_zero]
    exact hasDerivAt_const _ _

private lemma off_diagonal_fixed (c : Cover) (x : Coh n)
    (hx : ∀ M : Mat (Half n), M.det = 1 → polynomialAction c M x = x)
    (i j : Fin (2*n)) (hij : i ≠ j) : infinitesimal (frame c n) i j x = 0 := by
  let a := reindexHalf n i
  let b := reindexHalf n j
  have hab : a ≠ b := (reindexHalf n).injective.ne hij
  let M (t : ℂ) := transvection a b (t-1)
  let N (t : ℂ) := (transvection a b (-(t-1)))ᵀ
  have ht : HasDerivAt (fun t : ℂ => t-1) 1 1 := (hasDerivAt_id' _).sub_const _
  have hd (k l) : HasDerivAt (fun t => N t k l) ((-single b a (1 : ℂ)) k l) 1 := by
    simpa [N,single_apply,and_comm,neg_ite] using
      transvection_deriv a b (fun t => -(t-1)) (-1) ht.neg l k
  apply (exterior_deriv c M N (single a b 1) (-single b a 1)
    (transvection_deriv a b _ _ ht) hd (by simp [M]) (by simp [N])
    _ (infinitesimal_prod (frame c n) i j) (infinitesimal_generator c i j) x).zero x
  exact Filter.Eventually.of_forall fun t =>
    along_SL c x hx _ _ (det_transvection_of_ne a b hab (t-1))
      (by simp only [M,transvection_mul_transvection_same a b hab,add_neg_cancel,transvection_zero])

private def torus {I : Type} [DecidableEq I] (i j : I) (t : ℂ) : Mat I :=
  diagonal (fun k => if k = i then t else if k = j then t⁻¹ else 1)

private lemma torus_deriv {I : Type} [DecidableEq I] (i j : I) (hij : i ≠ j)
    (f : ℂ → ℂ) (a : ℂ) (h : HasDerivAt f a 1) (h1 : f 1 = 1) (k l : I) :
    HasDerivAt (fun t => torus i j (f t) k l)
      ((single i i a - single j j a) k l) 1 := by
  by_cases he : k = l
  · subst l
    by_cases hi : k = i
    · subst k
      simpa [torus,hij,hij.symm] using h
    by_cases hj : k = j
    · subst k
      simpa [torus,hij,hij.symm,h1] using! h.inv (by rw [h1]; exact one_ne_zero)
    simp only [torus,diagonal_apply_eq,ite_eq_right hi,ite_eq_right hj,Matrix.sub_apply,
      single_apply,Ne.symm hi,Ne.symm hj,false_and,ite_false,sub_zero]
    exact hasDerivAt_const _ _
  · have hi : ¬ (i = k ∧ i = l) := fun h => he (h.1.symm.trans h.2)
    have hj : ¬ (j = k ∧ j = l) := fun h => he (h.1.symm.trans h.2)
    simp only [torus,diagonal_apply,ite_eq_right he,Matrix.sub_apply,single_apply,
      ite_eq_right hi,ite_eq_right hj,sub_zero]
    exact hasDerivAt_const _ _

private lemma diagonal_fixed (c : Cover) (x : Coh n)
    (hx : ∀ M : Mat (Half n), M.det = 1 → polynomialAction c M x = x)
    (i j : Fin (2*n)) (hij : i ≠ j) :
    infinitesimal (frame c n) i i x = infinitesimal (frame c n) j j x := by
  let a := reindexHalf n i
  let b := reindexHalf n j
  have hab : a ≠ b := (reindexHalf n).injective.ne hij
  let D := infinitesimal (frame c n) i i - infinitesimal (frame c n) j j
  have prod (u v) : D (u*v) = D u * v + u * D v := by
    simp only [D,LinearMap.sub_apply,infinitesimal_prod,sub_mul,mul_sub]
    abel
  have gen (v) : D (ι v) = ι (blocks c (single a a 1 - single b b 1)
      (single a a (-1) - single b b (-1)) v) := by
    simp only [D,LinearMap.sub_apply,infinitesimal_generator,blocks_sub,map_sub,
      Matrix.single_neg,a,b]
  have ht : HasDerivAt (fun t : ℂ => t⁻¹) (-1) 1 := by
    simpa using! (hasDerivAt_id' (1 : ℂ)).inv one_ne_zero
  apply sub_eq_zero.mp
  apply (exterior_deriv c (torus a b) (fun t => torus a b t⁻¹) _ _
    (torus_deriv a b hab _ _ (hasDerivAt_id' _) rfl)
    (torus_deriv a b hab _ _ ht inv_one)
    (by simp [torus]) (by simp [torus]) D prod gen x).zero x
  filter_upwards [eventually_ne_nhds (one_ne_zero : (1 : ℂ) ≠ 0)] with t ht
  have hd : (torus a b t).det = 1 := by
    rw [torus,← torus_word a b hab t ht]
    simp [det_mul,det_transvection_of_ne _ _ hab,det_transvection_of_ne _ _ hab.symm]
  have hinv : torus a b t * torus a b t⁻¹ = 1 := by
    rw [torus,torus,diagonal_mul_diagonal,← diagonal_one]
    congr 1
    funext k
    by_cases ha : k = a <;> by_cases hb : k = b <;> simp [ha,hb,ht,hab.symm]
  simpa only [torus,diagonal_transpose] using along_SL c x hx _ _ hd hinv

theorem group_to_lie (hn : 0 < n) {Γ : Subgroup (SLP n)}
    (hb : Γ.relIndex (arithmeticGroup c n) ≠ 0) (x : CycleClass n p)
    (hx : ∀ g ∈ Γ, act c (SpecialLinearGroup.toGL g) x = x) : x ∈ PrymFixed c n p := by
  have h := extend_to_SL hn hb (x : Coh n) hx
  refine ⟨off_diagonal_fixed c (x : Coh n) h,fun i j => ?_⟩
  by_cases e : i = j
  · rw [e]
  exact diagonal_fixed c (x : Coh n) h i j e

end Differentiation

section Monodromy
open Matrix

/-- The full monodromy group need not have determinant one. Bader's
finite-index assertion is relative to the integral special unitary group
inside GL. -/
structure Bader (c : Cover) (n : ℕ) where
  full : Subgroup (GLP n)
  unitary : ∀ g ∈ full, g.val.conjTranspose * J n * g.val = J n
  integral : ∀ g ∈ full, ∀ i j, g.val i j ∈ CP_A3.order c
  index : full.relIndex ((arithmeticGroup c n).map SpecialLinearGroup.toGL) ≠ 0

/-- Pullback under SL ↪ GL is intersection with the determinant-one locus. -/
def specialPart (G : Subgroup (GLP n)) : Subgroup (SLP n) :=
  G.comap SpecialLinearGroup.toGL

lemma special_index (b : Bader c n) :
    (specialPart b.full).relIndex (arithmeticGroup c n) ≠ 0 := by
  rw [specialPart,Subgroup.relIndex_comap]
  exact b.index

theorem full_invariance (hn : 0 < n) (b : Bader c n) (x : CycleClass n p)
    (hx : ∀ g ∈ b.full, act c g x = x) : x ∈ PrymFixed c n p :=
  group_to_lie hn (special_index b) x (fun _ hg => hx _ hg)

/-- CDK and polarization give a finite orbit, which need not be a
singleton. Intersect the full group with the stabilizer *before*
passing to SL. The resulting subgroup retains finite relative index. -/
theorem finite_orbit_fixed (hn : 0 < n) (b : Bader c n) (x : CycleClass n p)
    (hx : (Set.range fun g : b.full => act c g.val x).Finite) :
    x ∈ PrymFixed c n p := by
  let _ := exteriorAction c n
  let H := MulAction.stabilizer (GLP n) (x : Coh n)
  have hH : H.relIndex b.full ≠ 0 := by
    change (MulAction.stabilizer b.full (x : Coh n)).index ≠ 0
    rw [MulAction.index_stabilizer]
    exact ((Set.ncard_pos hx).mpr (Set.range_nonempty _)).ne'
  have hI : (specialPart (H ⊓ b.full)).relIndex (arithmeticGroup c n) ≠ 0 := by
    rw [specialPart,Subgroup.relIndex_comap]
    exact Subgroup.relIndex_inf_ne_zero (Subgroup.relIndex_ne_zero_trans hH b.index) b.index
  exact group_to_lie hn hI x fun _ hg => hg.1

/-- In a marked variation, the (p,p) spaces are complex subspaces.
The middle type is computed from the two balanced eigenspaces of H¹. -/
structure HodgeMark (n : ℕ) where
  types : ∀ p, Submodule ℂ (CycleClass n p)
  hol : Submodule ℂ (Forms n)
  anti : Submodule ℂ (Forms n)
  middle : types n = diagonalType hol anti
  unit : ∃ x ∈ types 0, (x : Coh n) = 1
  cup : ∀ p q, ∀ x ∈ types p, ∀ y ∈ types q,
    ∃ z ∈ types (p+q), (z : Coh n) = (x : Coh n) * (y : Coh n)

/-- Rationality in the marking is checked in complementary degree. -/
def Hdg (V : HodgeMark n) (p : ℕ) : Submodule ℚ (CycleClass n p) :=
  (V.types p).restrictScalars ℚ ⊓ (rationalTests n (2*(2*n-p))).comap
    ((⋀[ℂ]^(2*p) (Forms n)).subtype.restrictScalars ℚ)

/-- External geometric interface at a very general point. The Hodge
locus theorem, continuation and positivity on the orbit lattice enter
only through finite orbits. Neither a fixed-vector computation nor an
equality between Hodge classes and invariants is assumed. -/
structure CDKBader (c : Cover) (V : HodgeMark n) extends Bader c n where
  cdk : ∀ p, p ≤ 2*n → ∀ x ∈ Hdg V p, (Set.range fun g : full => act c g.val x).Finite
  polarization : θ c n ∈ V.types 1
  positive : Balanced c (ζ c) V.hol V.anti
  negative : Balanced c (conj (ζ c)) V.hol V.anti

variable {V : HodgeMark n}

/-- Cup product and the (1,1) polarization suffice in every degree. -/
lemma polarization_type (b : CDKBader c V) (p : ℕ) : powerClass c n p ∈ V.types p := by
  have h (k : ℕ) : ∃ x ∈ V.types k, (x : Coh n) = (θ c n : Coh n)^k := by
    induction k with
    | zero => rw [pow_zero]; exact V.unit
    | succ k ih =>
      obtain ⟨x,hx,he⟩ := ih
      rw [pow_succ,← he]
      exact V.cup k 1 x hx (θ c n) b.polarization
  obtain ⟨x,hx,he⟩ := h p
  have eq : powerClass c n p = (p.factorial : ℂ)⁻¹ • x := by
    apply Subtype.ext
    rw [Submodule.coe_smul,he]; rfl
  rw [eq]
  exact (V.types p).smul_mem _ hx

theorem hodge_eq_rationalFixed (hn : 0 < n) (hp : p ≤ 2*n) (b : CDKBader c V) :
    Hdg V p = rationalFixed c n p := by
  have ht : PrymFixed c n p ≤ V.types p := by
    by_cases he : p = n
    · subst p
      rw [middle_decomposition c hn]
      apply sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (polarization_type b n))
      rw [V.middle]
      exact weil_type c _ _ b.positive b.negative
    rw [(complex_invariants c hn hp).1 he]
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr (polarization_type b p)
  exact le_antisymm
    (fun x hx => ⟨finite_orbit_fixed hn b.toBader x (b.cdk p hp x hx),hx.2⟩)
    (fun _ hx => ⟨ht hx.1,hx.2⟩)

lemma weilD_eq (c : Cover) (n : ℕ) : weilD c n = CP_A2.D c n := by
  rw [weilD,CP_A2.D,← neg_sub (ζ c),← neg_sub (w c n),inv_neg]
  exact (neg_smul_neg ((ζ c - conj (ζ c))⁻¹) (w c n - wBar c n)).symm

lemma weilB_eq (c : Cover) (n : ℕ) : weilB c n = CP_A2.B c n := by
  rw [weilB,weilD_eq]; rfl

lemma Ap_eq (c : Cover) (n p : ℕ) : Ap c n p = powerClass c n p := rfl

theorem middle_hodge_space (hn : 0 < n) (b : CDKBader c V) :
    Hdg V n = (ℚ ∙ A c n) ⊔ CP_A2.WQ c n := by
  have hp : n ≤ 2*n := by omega
  rw [hodge_eq_rationalFixed hn hp b,(lemma_6_1_su_invariants c hn hp).2.2.1,
    weilB_eq,weilD_eq,Matrix.range_cons_cons_empty,CP_A2.WQ]

theorem other_hodge_space (hn : 0 < n) (hp : p ≤ 2*n) (b : CDKBader c V) (hne : p ≠ n) :
    Hdg V p = ℚ ∙ powerClass c n p := by
  rw [hodge_eq_rationalFixed hn hp b,(lemma_6_1_su_invariants c hn hp).2.1 hne,Ap_eq]

def hodgeClasses (V : HodgeMark n) (p : ℕ) : Set (Coh n) :=
  (fun x : CycleClass n p => (x : Coh n)) '' (Hdg V p : Set (CycleClass n p))

variable {Y : Type*} [AddCommMonoid Y]

/-- The only further middle-cycle inputs are the cycle class property
and ampleness, as required by the cycle interface. -/
def middleHodge (hn : 0 < n) (b : CDKBader triple V) (g : MiddleCycles n Y)
    (cycle : ∀ y, g.cl y ∈ Hdg V n) (ample : ∀ y, y ≠ 0 → 0 < degree (g.cl y)) :
    MiddleHodge g where
  hodge := Hdg V n
  generic x := by change x ∈ Hdg V n ↔ _; rw [middle_hodge_space hn b]
  cycle := cycle
  ample := ample

def otherHodge (hn : 0 < n) {hp : p ≤ 2*n} (b : CDKBader triple V) (hne : p ≠ n)
    (g : OtherCycles n p hp) (cycle : g.effective ⊆ hodgeClasses V p) :
    OtherHodge g where
  hodge := hodgeClasses V p
  cycle := cycle
  generic x := by
    unfold hodgeClasses
    rw [other_hodge_space hn hp b hne]
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨q,rfl⟩ := Submodule.mem_span_singleton.mp hy
      exact ⟨q,by rw [← Rat.cast_smul_eq_qsmul ℂ]; rfl⟩
    · rintro ⟨q,rfl⟩
      exact ⟨q • powerClass triple n p,Submodule.mem_span_singleton.mpr ⟨q,rfl⟩,
        by rw [← Rat.cast_smul_eq_qsmul ℂ]; rfl⟩

/-- Lemma 6.1. The first implication needs just Bader's index and group
invariance. The second starts from the CDK orbit. Both covers use the same
rational descent. For the triple cover the final two conclusions construct
the precise Hodge data consumed by CP-G1, retaining the given cycle classes. -/
theorem lemma_6_1_monodromy_invariants (hn : 0 < n) (hp : p ≤ 2*n) (b : CDKBader c V) :
    (∀ x : CycleClass n p, (∀ g ∈ b.full, act c g x = x) → x ∈ PrymFixed c n p) ∧
    (∀ x ∈ Hdg V p, x ∈ PrymFixed c n p) ∧
    Hdg V p = rationalFixed c n p ∧
    (p ≠ n → Hdg V p = ℚ ∙ powerClass c n p) ∧
    Hdg V n = (ℚ ∙ A c n) ⊔ CP_A2.WQ c n ∧
    LinearIndependent ℚ ![A c n, CP_A2.B c n, CP_A2.D c n] ∧
    finrank ℚ (Hdg V p) = (if p = n then 3 else 1) ∧
    (c = triple →
      (∀ (Y : Type) [AddCommMonoid Y] (g : MiddleCycles n Y),
        (∀ y, g.cl y ∈ Hdg V n) → (∀ y, y ≠ 0 → 0 < degree (g.cl y)) →
        ∃ H : MiddleHodge g, H.hodge = (Hdg V n : Set (Middle n))) ∧
      (p ≠ n → ∀ g : OtherCycles n p hp, g.effective ⊆ hodgeClasses V p →
        ∃ H : OtherHodge g, H.hodge = hodgeClasses V p)) := by
  have he := hodge_eq_rationalFixed hn hp b
  have hr := lemma_6_1_su_invariants c hn hp
  refine ⟨full_invariance hn b.toBader,fun x hx => ?_,he,other_hodge_space hn hp b,
    middle_hodge_space hn b,?_,?_,?_⟩
  · rw [he] at hx
    exact hx.1
  · simpa only [weilB_eq,weilD_eq] using hr.2.2.2.1
  · rw [he]; exact hr.2.2.2.2.1
  · intro hc
    subst c
    exact ⟨fun _ _ g h a => ⟨middleHodge hn b g h a,rfl⟩,
      fun hne g h => ⟨otherHodge hn b hne g h,rfl⟩⟩

end Monodromy

end Proofs.CyclicPryms.CP_G2
