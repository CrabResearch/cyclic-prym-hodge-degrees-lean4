import Proofs.CyclicPryms.CP_A4_RamificationAndCone
import Proofs.CyclicPryms.CP_G1_PrymPushforward
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Cyclic Pryms — the canonical system and the index (Paper E, §7)

In a Serre duality marking, the map out of H¹(O_X) over a canonical
line L is restriction to L. Its kernel is computed on the projective
space of lines, without choosing a generator of L. We use Whitney's
rule on presentations by sums of O and O(1) in ℂ[H]/(H^(n+1)).

The comparison with a curve requires the universal-divisor direct image
and the Euler tangent identification. The geometric self-intersection
formula and the ordered pullback comparisons are separate inputs.
-/

noncomputable section

open Module Polynomial HodgeLean.Foundations.Symplectic HodgeLean.Foundations.Lefschetz
open Proofs.CyclicPryms.CP_A1 Proofs.CyclicPryms.CP_A1.Cover
open Complex (I)
open scoped ComplexConjugate

namespace Proofs.CyclicPryms.CP_G3

set_option maxHeartbeats 800000
set_option maxRecDepth 4000

variable {n : ℕ}

/-! ## The normal sequence -/

abbrev Sections (n : ℕ) := Fin (n+1) → ℂ
abbrev SystemPoint (n : ℕ) := {L : Submodule ℂ (Sections n) // finrank ℂ L = 1}

/-- The fibre of O(1) at the line L. -/
abbrev HyperplaneFiber (L : SystemPoint n) := Dual ℂ L.val

def restriction (L : SystemPoint n) : Dual ℂ (Sections n) →ₗ[ℂ] HyperplaneFiber L :=
  L.val.subtype.dualMap

abbrev NormalFiber (L : SystemPoint n) := LinearMap.ker (restriction L)

theorem restriction_onto (L : SystemPoint n) : Function.Surjective (restriction L) := by
  intro f
  obtain ⟨g,hg⟩ := f.exists_extend
  exact ⟨g,hg⟩

/-- Exactness at all three terms, and the codimension in X^(2n). -/
theorem normal_sequence (L : SystemPoint n) :
    Function.Injective (NormalFiber L).subtype ∧
    LinearMap.range (NormalFiber L).subtype = LinearMap.ker (restriction L) ∧
    Function.Surjective (restriction L) ∧ finrank ℂ (NormalFiber L) = n := by
  refine ⟨Submodule.subtype_injective _,Submodule.range_subtype _,restriction_onto L,?_⟩
  have h := (restriction L).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (restriction_onto L), finrank_top,
    Subspace.dual_finrank_eq, L.property, Subspace.dual_finrank_eq, finrank_pi,
    Fintype.card_fin] at h
  unfold NormalFiber
  omega

/-- In the direct image sequence, e is the map from H⁰(K_X) ⊗ Lᵛ
and δ is the connecting homomorphism on the restricted tangent space T.
The Euler tangent is the image of e. Exactness identifies the quotient
by that tangent with the kernel of restriction. -/
def normalQuotient (L : SystemPoint n) {T : Type} [AddCommGroup T] [Module ℂ T]
    (e : (L.val →ₗ[ℂ] Sections n) →ₗ[ℂ] T) (δ : T →ₗ[ℂ] Dual ℂ (Sections n))
    (he : e.range = δ.ker) (hδ : δ.range = (restriction L).ker) :
    (T ⧸ e.range) ≃ₗ[ℂ] NormalFiber L :=
  ((Submodule.quotEquivOfEq _ _ he).trans δ.quotKerEquivRange).trans
    (LinearEquiv.ofEq _ _ hδ)

/-- Removing the copy of O in the Euler sequence, then removing that
tangent from the restricted tangent of X^(2n). The three range/kernel
identities are precisely the part of the direct image sequence used here. -/
theorem direct_image_normal (L : SystemPoint n) {T : Type} [AddCommGroup T] [Module ℂ T]
    (e : (L.val →ₗ[ℂ] Sections n) →ₗ[ℂ] T) (δ : T →ₗ[ℂ] Dual ℂ (Sections n))
    (h₀ : e.ker = ℂ ∙ L.val.subtype) (he : e.range = δ.ker)
    (hδ : δ.range = (restriction L).ker) :
    Nonempty (((L.val →ₗ[ℂ] Sections n) ⧸ (ℂ ∙ L.val.subtype)) ≃ₗ[ℂ] e.range) ∧
    Nonempty ((T ⧸ e.range) ≃ₗ[ℂ] NormalFiber L) ∧ finrank ℂ (T ⧸ e.range) = n := by
  let q := normalQuotient L e δ he hδ
  exact ⟨⟨(Submodule.quotEquivOfEq _ _ h₀.symm).trans e.quotKerEquivRange⟩,
    ⟨q⟩, q.finrank_eq.trans (normal_sequence L).2.2.2⟩

/-! ## Projective intersection ring and its coefficient maps -/

def truncation (n : ℕ) : Ideal ℂ[X] := Ideal.span {(X : ℂ[X])^(n+1)}
abbrev Chow (n : ℕ) := ℂ[X] ⧸ truncation n
abbrev reduce (n : ℕ) := Ideal.Quotient.mk (truncation n)
def H (n : ℕ) : Chow n := reduce n X

theorem hyperplane_nilpotent (n : ℕ) : H n ^ (n+1) = 0 := by
  rw [H, ← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

/-- Coefficients through degree n descend, irrespective of the lift. -/
lemma coeff_congr {p q : ℂ[X]} (h : reduce n p = reduce n q) {k : ℕ} (hk : k ≤ n) :
    p.coeff k = q.coeff k := by
  have hd : (X : ℂ[X])^(n+1) ∣ p-q :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
  rw [← sub_eq_zero, ← coeff_sub]
  exact X_pow_dvd_iff.mp hd k (by omega)

def coefficient (a : Chow n) (k : ℕ) : ℂ :=
  if k ≤ n then (Ideal.Quotient.mk_surjective a).choose.coeff k else 0

lemma coefficient_reduce (p : ℂ[X]) {k : ℕ} (hk : k ≤ n) :
    coefficient (reduce n p) k = p.coeff k := by
  rw [coefficient, ite_eq_left hk]
  exact coeff_congr (Ideal.Quotient.mk_surjective (reduce n p)).choose_spec hk

/-- Normalization of the degree of a point in the linear system. -/
theorem hyperplane_degree (n : ℕ) : coefficient (H n ^ n) n = 1 := by
  rw [H, ← map_pow, coefficient_reduce _ le_rfl, coeff_X_pow]
  simp

/-- The hyperplane line has unit total Chern class, with explicit inverse. -/
def hyperplaneUnit (n : ℕ) : (Chow n)ˣ :=
  let v := ∑ k ∈ Finset.range (n+1), (-H n)^k
  have hv : v * (1 + H n) = 1 := by
    have h := geom_sum_mul (-H n) (n+1)
    have hz : (-H n)^(n+1) = 0 := by
      rw [← neg_one_mul (H n), mul_pow, hyperplane_nilpotent, mul_zero]
    rw [hz] at h
    unfold v
    linear_combination -h
  ⟨1 + H n, v, (mul_comm _ _).trans hv, hv⟩

/-- Coefficient comparison is deduced from the ring identity. -/
theorem normal_of_whitney (a : Chow n) (h : a * (1 + H n) = 1) :
    CP_A4.NormalChern n (coefficient a) := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  have eq : reduce n (p + p * X) = reduce n 1 := by
    rw [map_add,map_mul,map_one]
    simpa only [H,mul_add,mul_one] using h
  constructor
  · rw [coefficient_reduce p (Nat.zero_le n)]
    simpa using coeff_congr eq (Nat.zero_le n)
  · intro k hk
    rw [coefficient_reduce p (show k+1 ≤ n by omega), coefficient_reduce p hk.le]
    simpa [coeff_mul_X, coeff_one] using coeff_congr eq (show k+1 ≤ n by omega)

/-! ## Whitney calculation for a kernel of a linear matrix -/

/-- A matrix of linear forms on the canonical system, mapping O^r to
O(1)^s. A row evaluates a functional on the image of L under that row. -/
def evaluateRows {r s : ℕ} (rows : Fin s → Sections n →ₗ[ℂ] (Fin r → ℂ))
    (L : SystemPoint n) :
    Dual ℂ (Fin r → ℂ) →ₗ[ℂ] (Fin s → HyperplaneFiber L) :=
  LinearMap.pi fun j => ((rows j).comp L.val.subtype).dualMap

structure Presentation (n : ℕ) where
  r : ℕ
  s : ℕ
  rows : Fin s → Sections n →ₗ[ℂ] (Fin r → ℂ)
  onto : ∀ L, Function.Surjective (evaluateRows rows L)

/-- The identity row is the universal pairing with the canonical line. -/
def normalPresentation (n : ℕ) : Presentation n where
  r := n+1
  s := 1
  rows := fun _ => LinearMap.id
  onto := by
    intro L f
    obtain ⟨x,hx⟩ := (normal_sequence L).2.2.1 (f 0)
    refine ⟨x,funext fun i => ?_⟩
    rw [Subsingleton.elim i 0]
    exact hx

theorem normal_kernel (L : SystemPoint n) :
    (evaluateRows (normalPresentation n).rows L).ker = NormalFiber L := by
  unfold normalPresentation
  ext f
  rw [LinearMap.mem_ker, NormalFiber, LinearMap.mem_ker]
  exact ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩

/-- On such a presentation Whitney multiplicativity reads
c(kernel) c(O(1))^s = c(O)^r. Compute in the group of units. -/
def Presentation.chern (P : Presentation n) : Chow n :=
  ↑((1 : (Chow n)ˣ)^P.r * (hyperplaneUnit n ^ P.s)⁻¹)

theorem Presentation.whitney (P : Presentation n) :
    P.chern * (1 + H n)^P.s = (1 : Chow n)^P.r := by
  change ↑((1 : (Chow n)ˣ)^P.r * (hyperplaneUnit n ^ P.s)⁻¹) *
    (↑(hyperplaneUnit n) : Chow n)^P.s = _
  rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, mul_assoc, inv_mul_cancel, mul_one,
    one_pow, one_pow, Units.val_one]

/-- Any assignment satisfying the normalized Whitney rule on a
presentation agrees with the computed class, by cancellation of a unit. -/
theorem Presentation.whitney_iff (P : Presentation n) (a : Chow n) :
    a * (1 + H n)^P.s = (1 : Chow n)^P.r ↔ a = P.chern := by
  refine ⟨fun h => ?_,fun e => e.symm ▸ P.whitney⟩
  let u := hyperplaneUnit n ^ P.s
  have he : a * (u : Chow n) = P.chern * (u : Chow n) := by
    unfold u
    rw [Units.val_pow_eq_pow_val]
    exact h.trans P.whitney.symm
  calc
    a = a * ((u : Chow n) * ↑u⁻¹) := by rw [Units.mul_inv, mul_one]
    _ = P.chern := by rw [← mul_assoc, he, mul_assoc, Units.mul_inv, mul_one]

def normalClass (n : ℕ) := (normalPresentation n).chern
def normalCoeff (n : ℕ) := coefficient (normalClass n)

/-- The top component of a total class, before taking its degree. -/
def topChern (a : Chow n) : Chow n := reduce n (C (coefficient a n) * X^n)

theorem degree_topChern (a : Chow n) : coefficient (topChern a) n = coefficient a n := by
  rw [topChern, coefficient_reduce _ le_rfl, coeff_C_mul_X_pow]
  simp

def selfIntersection (n : ℕ) := coefficient (topChern (normalClass n)) n

/-! ## Intersection in the ambient even cohomology -/

variable {R : Type} [CommRing R] {degree : R →+ ℂ}

/-- Comparison for the canonical system in X^(2n) or a lift in Y.
The geometric total Chern class only needs to obey the Whitney rule
for kernels of linear presentations. The remaining inputs are the
projection formula, functoriality of degree and the regular-embedding
formula. Neither the inverse class nor its degree is prescribed. -/
structure Gysin (n : ℕ) (degree : R →+ ℂ) where
  total : Presentation n → Chow n
  whitney : ∀ P, total P * (1 + H n)^P.s = (1 : Chow n)^P.r
  push : Chow n →+ R
  pull : R →+* Chow n
  projection : ∀ b, push 1 * b = push (pull b)
  degree_push : ∀ a, degree (push a) = coefficient a n
  excess : pull (push 1) = topChern (total (normalPresentation n))

theorem Gysin.normal_class (g : Gysin n degree) :
    g.total (normalPresentation n) = normalClass n :=
  ((normalPresentation n).whitney_iff _).mp (g.whitney _)

theorem Gysin.diagonal (g : Gysin n degree) :
    degree (g.push 1 * g.push 1) = normalCoeff n n := by
  rw [g.projection, g.excess, g.normal_class, g.degree_push, degree_topChern]
  rfl

/-- The unique Whitney solution, its coefficients in CP-A4's convention,
and self-intersection for every ambient comparison. This includes n = 0. -/
theorem normal_bundle_chern_inverse (n : ℕ) :
    normalClass n = (↑((hyperplaneUnit n)⁻¹) : Chow n) ∧
    normalClass n = ∑ k ∈ Finset.range (n+1), (-H n)^k ∧
    (∀ a : Chow n, a * (1 + H n) = 1 ↔ a = normalClass n) ∧
    CP_A4.NormalChern n (normalCoeff n) ∧ normalCoeff n n = (-1)^n ∧
    selfIntersection n = (-1)^n ∧
    (∀ L : SystemPoint n, (evaluateRows (normalPresentation n).rows L).ker = NormalFiber L ∧
      finrank ℂ (NormalFiber L) = n) ∧
    ∀ (S : Type) [CommRing S] (deg : S →+ ℂ) (g : Gysin n deg),
      g.total (normalPresentation n) = normalClass n ∧ deg (g.push 1 * g.push 1) = (-1)^n := by
  have hw : normalClass n * (1 + H n) = 1 := by
    simpa only [normalClass, normalPresentation, pow_one, one_pow] using
      (normalPresentation n).whitney
  have hi : normalClass n = (↑((hyperplaneUnit n)⁻¹) : Chow n) := by
    simp only [normalClass, Presentation.chern, normalPresentation, one_pow, one_mul, pow_one]
  have hc : CP_A4.NormalChern n (normalCoeff n) := normal_of_whitney _ hw
  have ht := CP_A4.top_chern hc
  refine ⟨hi,hi,?_,hc,ht,(degree_topChern _).trans ht,
    fun L => ⟨normal_kernel L,(normal_sequence L).2.2.2⟩,
    fun _ _ _ g => ⟨g.normal_class,g.diagonal.trans ht⟩⟩
  intro a
  simpa only [normalClass, normalPresentation, pow_one, one_pow] using
    (normalPresentation n).whitney_iff a

/-- Coefficients throughout the truncated ring, including the zero tail. -/
theorem normal_coefficients (n k : ℕ) :
    normalCoeff n k = if k ≤ n then (-1)^k else 0 := by
  by_cases h : k ≤ n
  · rw [ite_eq_left h]
    have hc := (normal_bundle_chern_inverse n).2.2.2.1
    exact CP_A4.top_chern (n := k) (c := normalCoeff n)
      ⟨hc.1,fun i hi => hc.2 i (hi.trans_le h)⟩
  · simp [normalCoeff,coefficient,h]

theorem symmetric_product_self_intersection (g : Gysin n degree) :
    degree (g.push 1 * g.push 1) = (-1)^n :=
  g.diagonal.trans (normal_bundle_chern_inverse n).2.2.2.2.1

/-! ## From the ordered lift and intersection comparisons to CP-A4 -/

abbrev Top (n : ℕ) := ⋀[ℂ]^(2*(2*n)) (Forms n)

def topVolume (n : ℕ) : Top n :=
  exteriorPower.ιMulti ℂ _ (interleave (interleave xa ya) (interleave xb yb))

def topProduct (n : ℕ) : Top n :=
  ⟨(w quadruple n : Coh n) * wBar quadruple n, by
    unfold Top
    rw [two_mul (2*n)]
    exact mul_mem_of_mem (w quadruple n).property (wBar quadruple n).property⟩

/-- Ordering the d points and choosing a lift of fixed label are
independent choices over a reduced divisor. -/
abbrev Fibre (n : ℕ) (j : Fin 4) :=
  CP_G1.FixedLabel quadruple (2*n) j × CP_G1.Ordering (2*n)

theorem fibre_degree (hn : 0 < n) (j : Fin 4) :
    Fintype.card (Fibre n j) = 4^(2*n-1) * (2*n).factorial := by
  rw [Fintype.card_prod, CP_G1.fixed_label_degree quadruple (by omega) j,
    Fintype.card_perm, Fintype.card_fin]

variable {V : Type} [AddCommGroup V] [Module ℂ V] {z : Fin 4 → Middle n}

/-- The geometric input on Y and C^d. The pullback degree is presented
as a sum over the generic fibre. The determinant test uses G1's actual
lift trace. The product functional is specified only in degree 4n. -/
structure OrderedComparison (V : Type) [AddCommGroup V] [Module ℂ V]
    (degree : R →+ ℂ) (z : Fin 4 → Middle n) where
  lifts : CP_G1.CanonicalComparison quadruple z
  integral : ∀ j, (z j : Coh n) ∈ CP_A2.HZ n (2*n)
  sheets : Fin 4 → Gysin n degree
  separate : ∀ i j, i ≠ j → (sheets i).pull ((sheets j).push 1) = 0
  B : Fin 4 → V
  fw : V
  pair : V →ₗ[ℂ] V →ₛₗ[starRingEnd ℂ] ℂ
  pullback : ∀ i j, pair (B i) (B j) =
    ∑ _ : Fibre n i, degree ((sheets i).push 1 * (sheets j).push 1)
  alt : CP_A4.CharacterDet n →ₗ[ℂ] V
  alternating_z : CP_A1.fourier quadruple B 1 ∈ alt.range
  alternating_w : fw ∈ alt.range
  top : Dual ℂ (Top n)
  product : top (topVolume n) = ∑ σ, ∑ τ, CP_A4.volumeTerm n σ τ
  cup : pair fw fw = top (topProduct n)
  test : ∀ j, pair (B j) fw =
    CP_G1.liftTrace lifts.curve lifts.coordinates j (factors (conj I) n)

theorem OrderedComparison.intersections (hn : 0 < n) (g : OrderedComparison V degree z)
    (i j : Fin 4) :
    g.pair (g.B i) (g.B j) =
      if i = j then (4 : ℂ)^(2*n-1) * (2*n).factorial * normalCoeff n n else 0 := by
  rw [g.pullback]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, Finset.sum_const, Finset.card_univ, fibre_degree hn,
      nsmul_eq_mul, (g.sheets i).diagonal]
    push_cast
    rfl
  · simp only [ite_eq_right h, (g.sheets i).projection, g.separate i j h, map_zero,
      Finset.sum_const_zero]

/-- CP-A4 stores a linear extension of the top functional. Its two
evaluations here are on the indicated elements of the top submodule. -/
def OrderedComparison.orderedData (hn : 0 < n) (g : OrderedComparison V degree z) :
    CP_A4.OrderedData V z (normalCoeff n) where
  tests := CP_G1.lift_tests hn g.lifts
  integral := g.integral
  B := g.B
  fw := g.fw
  pair := g.pair
  alt := g.alt
  alternating_z := g.alternating_z
  alternating_w := g.alternating_w
  disjoint := g.intersections hn
  top := g.top.exists_extend.choose
  product := (LinearMap.congr_fun g.top.exists_extend.choose_spec (topVolume n)).trans g.product
  cup := g.cup.trans (LinearMap.congr_fun g.top.exists_extend.choose_spec (topProduct n)).symm
  projection j := (g.test j).trans (CP_G1.equation_two g.lifts j _)

/-! ## Index and normalization of the deck order -/

/-- The G1 labelling advances in the opposite direction from Q. A
match at any one label determines *all* labels, including the origin. -/
theorem deck_order (hn : 0 < n) (g : CP_G1.CanonicalComparison quadruple z)
    (i k : Fin 4) (hi : z i = CP_A4.Q n k) :
    ∀ j : Fin 4, z (j+i) = CP_A4.Q n (k-j) := by
  obtain ⟨s,t,e⟩ := CP_G1.sheet_parameters hn g
  have shifted (y : Fin 4 → Middle n) (a b : ℂ) (l : Fin 4)
      (hy : y = sheet quadruple n a b) :
      LiftTests quadruple (fun j => y (j+l)) := by
    have hs : (fun j => y (j+l)) =
        sheet quadruple n (conj (ζ quadruple)^l.val * a) (ζ quadruple^l.val * b) := by
      funext j
      rw [hy, CP_G1.shift_sheet]
    rw [hs]
    exact sheet_lift_tests quadruple hn _ _
  have he := CP_G1.lifts_unique hn (shifted z s t i e)
    (shifted (CP_A4.canonicalSheets n) _ _ (-k) rfl)
    (by simpa only [zero_add, CP_A4.Q_reversal, CP_A4.canonicalSheets] using hi)
  intro j
  rw [CP_A4.Q_reversal, neg_sub, sub_eq_add_neg]
  exact congrFun he j

/-- The ordered algebraic model also works with the coefficients actually
extracted from the quotient ring, which vanish above degree n. -/
theorem normal_ordered_model (hn : 2 ≤ n) :
    Nonempty (CP_A4.OrderedData CP_A4.Plane4 (CP_A4.canonicalSheets n) (normalCoeff n)) := by
  obtain ⟨g⟩ := (CP_A4.ordered_model hn).2
  refine ⟨{ g with disjoint := ?_ }⟩
  intro i j
  rw [g.disjoint, (normal_bundle_chern_inverse n).2.2.2.2.1]

/-- Paper E, Theorem 7.1. The normal calculation, the ordered algebraic
model, the representatives and their index are unconditional. The two
universal implications express the comparison with the actual symmetric
product and with ordered cycles of a quadruple cover, respectively. -/
theorem theorem_7_1_normal_bundle_and_index (hn : 2 ≤ n) :
    normalClass n = (↑((hyperplaneUnit n)⁻¹) : Chow n) ∧
    CP_A4.NormalChern n (normalCoeff n) ∧ selfIntersection n = (-1)^n ∧
    (∀ j, Fintype.card (Fibre n j) = 4^(2*n-1) * (2*n).factorial) ∧
    (∃ d : CP_A4.OrderedData CP_A4.Plane4 (CP_A4.canonicalSheets n) (normalCoeff n),
      d.pair (CP_A1.fourier quadruple d.B 1) (CP_A1.fourier quadruple d.B 1) =
        CP_A4.signedMass n ∧ d.pair d.fw d.fw = CP_A4.signedMass n) ∧
    (CP_A4.generated (CP_A4.canonicalSheets n)).relIndex (CP_A4.coords n).range =
      2^(2*n-2) ∧
    (∀ j : Fin 4, CP_A4.Q n j = (4 : ℂ)^(n-1) • A quadruple n + (2 : ℂ)^(n-2) •
      (I ^ j.val • w quadruple n + conj I ^ j.val • wBar quadruple n)) ∧
    ((CP_A4.coords n).range : Set (Middle n)) = CP_A2.L quadruple n ∧
    (CP_A4.generated (CP_A4.Q n)).relIndex (CP_A4.coords n).range = 2^(2*n-2) ∧
    (∀ (S : Type) [CommRing S] (deg : S →+ ℂ) (g : Gysin n deg),
      deg (g.push 1 * g.push 1) = (-1)^n) ∧
    ∀ (S : Type) [CommRing S] (deg : S →+ ℂ)
      (W : Type) [AddCommGroup W] [Module ℂ W] (y : Fin 4 → Middle n)
      (g : OrderedComparison W deg y),
      CP_A1.fourier quadruple y 2 = 0 ∧
      (∀ j, ∃ a b d : ℤ, y j = CP_A2.frame quadruple n a b d) ∧
      g.pair (CP_A1.fourier quadruple g.B 1) (CP_A1.fourier quadruple g.B 1) =
        (-1)^n * 4^(2*n) * (2*n).factorial ∧
      g.pair g.fw g.fw = (-1)^n * 4^(2*n) * (2*n).factorial ∧
      (∃ k : Fin 4, ∀ j : Fin 4, y (k-j) = CP_A4.Q n j ∧
        y (k-j) = sheet quadruple n (2^(n-2)) (2^(n-2)) (-j)) ∧
      (CP_A4.generated y).relIndex (CP_A4.coords n).range = 2^(2*n-2) := by
  have hp : 0 < n := by omega
  obtain ⟨inv,_,_,hc,_,hs,_,_⟩ := normal_bundle_chern_inverse n
  obtain ⟨_,_,_,formula,rev,lat,_,idx,applyIndex⟩ :=
    CP_A4.theorem_7_1_ramification_and_index hn
  obtain ⟨model⟩ := normal_ordered_model hn
  have modelIndex := (applyIndex CP_A4.Plane4 (CP_A4.canonicalSheets n)
    (normalCoeff n) model hc).2
  refine ⟨inv,hc,hs,fibre_degree hp,
    ⟨model,CP_A4.ordered_self hp model hc,CP_A4.ordered_pull model⟩,modelIndex,formula,lat,idx,
    fun _ _ _ g => symmetric_product_self_intersection g,?_⟩
  intro S _ deg W _ _ y g
  let data := g.orderedData hp
  obtain ⟨hz,hL⟩ := CP_G1.quadruple_lifts hn g.lifts g.integral
  obtain ⟨⟨k,hk⟩,index⟩ := applyIndex W y (normalCoeff n) data hc
  refine ⟨hz,hL,CP_A4.ordered_self hp data hc,CP_A4.ordered_pull data,⟨k,?_⟩,index⟩
  have h₀ : y k = CP_A4.Q n 0 := by simpa using hk 0
  intro j
  have hj : y (k-j) = CP_A4.Q n j := by
    have h := deck_order hp g.lifts k 0 h₀ (-j)
    rw [zero_sub, neg_neg, add_comm, ← sub_eq_add_neg] at h
    exact h
  exact ⟨hj,hj.trans (rev j)⟩

end Proofs.CyclicPryms.CP_G3
