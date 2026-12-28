import HodgeLean.Foundations.Lefschetz
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Cyclic Pryms, algebra of Lemma 2.1 and Proposition 3.1

The integral coordinates are homology coordinates. Their duals generate the exterior
algebra. We orient each block by xₐ ∧ xᵦ ∧ yₐ ∧ yᵦ. The paper writes Aₚ = θ^p / p!
and A = Aₙ. The pairing on one-forms in (3) is dual to the integral pairing.

The Fourier calculation separates the ordered-lift intersection numbers and the
character support from the consequences of Fourier inversion. Cyclicity alone
does not prescribe the invariant component of a class.
-/

noncomputable section

open Module HodgeLean.Foundations.Symplectic HodgeLean.Foundations.Lefschetz
open scoped ComplexConjugate

namespace Proofs.CyclicPryms.CP_A1

section Pfaffian

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Laplace expansion along the first row. Index i of the tail gives the sign
(-1)^i. Removing that index visits each perfect matching exactly once. -/
def pfaffian (E : V → V → ℂ) : (k : ℕ) → (Fin (2*k) → V) → ℂ
  | 0, _ => 1
  | k+1, u => ∑ i : Fin (2*k+1), (-1 : ℂ)^i.val * E (u 0) (Fin.tail u i) *
      pfaffian E k (i.removeNth (Fin.tail u))

/-- Divided powers in the full exterior algebra. -/
def divided (θ : ⋀[ℂ]^2 V) (p : ℕ) : ExteriorAlgebra ℂ V :=
  (p.factorial : ℂ)⁻¹ • (θ : ExteriorAlgebra ℂ V)^p

lemma divided_mem (θ : ⋀[ℂ]^2 V) (p : ℕ) : divided θ p ∈ ⋀[ℂ]^(2*p) V := by
  unfold divided
  rw [← coe_wedgePow]
  exact Submodule.smul_mem _ _ (wedgePow θ p).property

lemma divided_top {d : ℕ} (e f : Fin d → V) :
    divided (sympVec e f) d = ExteriorAlgebra.ιMulti ℂ (2*d) (interleave e f) := by
  rw [divided, (pow_sympVec d e f).1, ← Nat.cast_smul_eq_nsmul ℂ,
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))]

lemma commute_generator (θ : ⋀[ℂ]^2 V) (x : V) :
    Commute (θ : ExteriorAlgebra ℂ V) (ExteriorAlgebra.ι ℂ x) := by
  obtain ⟨r, e, f, rfl⟩ := exists_eq_sympVec θ
  simp only [Commute, SemiconjBy, sympVec, Submodule.coe_sum, coe_ιMulti_two,
    Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc, ι_mul_ι_swap x (f i), mul_neg, ← mul_assoc, ι_mul_ι_swap x (e i),
    neg_mul, neg_neg, mul_assoc]

lemma interior_power_mul (θ : ⋀[ℂ]^2 V) (φ : Dual ℂ V) (p : ℕ)
    (y : ExteriorAlgebra ℂ V) :
    interior φ ((θ : ExteriorAlgebra ℂ V)^(p+1) * y) =
      (θ : ExteriorAlgebra ℂ V)^(p+1) * interior φ y +
      ((p : ℂ) + 1) • (ExteriorAlgebra.ι ℂ (contract θ φ) *
        ((θ : ExteriorAlgebra ℂ V)^p * y)) := by
  have h (z : ExteriorAlgebra ℂ V) :
      interior φ ((θ : ExteriorAlgebra ℂ V) * z) =
        (θ : ExteriorAlgebra ℂ V) * interior φ z +
          ExteriorAlgebra.ι ℂ (contract θ φ) * z := by
    obtain ⟨r, e, f, rfl⟩ := exists_eq_sympVec θ
    exact interior_sympVec_mul e f φ z
  induction p with
  | zero => simpa using h y
  | succ p ih =>
    rw [pow_succ' _ (p+1), mul_assoc, h, ih, mul_add, mul_smul_comm,
      ← mul_assoc _ (ExteriorAlgebra.ι ℂ _), (commute_generator θ _).eq,
      mul_assoc (ExteriorAlgebra.ι ℂ _), ← mul_assoc _ (_ ^ p), ← pow_succ',
      ← mul_assoc _ (_ ^ (p+1))]
    push_cast
    module

lemma interior_divided_mul (θ : ⋀[ℂ]^2 V) (φ : Dual ℂ V) (p : ℕ)
    (y : ExteriorAlgebra ℂ V) :
    interior φ (divided θ (p+1) * y) = divided θ (p+1) * interior φ y +
      ExteriorAlgebra.ι ℂ (contract θ φ) * (divided θ p * y) := by
  have hp : (p : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero p
  simp only [divided, smul_mul_assoc, map_smul, interior_power_mul, smul_add,
    smul_smul, mul_smul_comm]
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv_rev,
    mul_assoc, inv_mul_cancel₀ hp, mul_one]

lemma interior_multi (φ : Dual ℂ V) (l : ℕ) (v : Fin (l+1) → V) :
    interior φ (ExteriorAlgebra.ιMulti ℂ (l+1) v) =
      ∑ i : Fin (l+1), ((-1 : ℂ)^i.val * φ (v i)) •
        ExteriorAlgebra.ιMulti ℂ l (i.removeNth v) := by
  induction l with
  | zero =>
    have h : interior φ 1 = 0 := CliffordAlgebra.contractLeft_one _ _
    simp [ExteriorAlgebra.ιMulti_succ_apply, interior_ι_mul, h, -mul_one]
  | succ l ih =>
    have hr (i : Fin (l+1)) : i.succ.removeNth v = Fin.cons (v 0) (i.removeNth (Fin.tail v)) := by
      have h := Fin.cons_comp_succ_succAbove (v 0) (Fin.tail v) i
      rw [Fin.cons_self_tail] at h
      exact h
    rw [ExteriorAlgebra.ιMulti_succ_apply, interior_ι_mul, Fin.sum_univ_succ, ih]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.removeNth_zero, hr, Fin.val_succ,
      pow_succ, mul_neg_one, neg_mul, neg_smul, Finset.sum_neg_distrib,
      Finset.mul_sum, mul_smul_comm, sub_eq_add_neg]
    apply congrArg (fun z => φ (v 0) • ExteriorAlgebra.ιMulti ℂ (l+1) (Fin.tail v) + -z)
    apply Finset.sum_congr rfl
    intro i _
    rw [ExteriorAlgebra.ιMulti_succ_apply (Fin.cons _ _)]
    simp only [Fin.cons_zero, Matrix.vecTail, Function.comp_def, Fin.cons_succ]
    rfl

/-- The negative inverse is forced by the order in the contraction convention
ι_φ(x ∧ y) = φ(x)y − φ(y)x. -/
def dualE {θ : ⋀[ℂ]^2 V} (hθ : IsNondegenerate θ) (x y : V) : ℂ :=
  -((LinearEquiv.ofBijective (contract θ) hθ).symm x) y

lemma above_top [FiniteDimensional ℂ V] {r : ℕ} (hr : finrank ℂ V < r)
    {x : ExteriorAlgebra ℂ V} (hx : x ∈ ⋀[ℂ]^r V) : x = 0 := by
  have : Subsingleton (⋀[ℂ]^r V) := Module.finrank_zero_iff.mp (by
    rw [exteriorPower.finrank_eq, Nat.choose_eq_zero_of_lt hr])
  exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : ⋀[ℂ]^r V) 0)

/-- Equation (3) before integration, as an equality of actual top exterior forms. -/
theorem pfaffian_wedge [FiniteDimensional ℂ V] {d : ℕ} (hd : finrank ℂ V = 2*d)
    {θ : ⋀[ℂ]^2 V} (hθ : IsNondegenerate θ) (k : ℕ) (hk : k ≤ d) (u : Fin (2*k) → V) :
    divided θ (d-k) * ExteriorAlgebra.ιMulti ℂ (2*k) u =
      pfaffian (dualE hθ) k u • divided θ d := by
  induction k with
  | zero => simp [pfaffian]
  | succ k ih =>
    let φ : Dual ℂ V := -((LinearEquiv.ofBijective (contract θ) hθ).symm (u 0))
    have hc : contract θ φ = -u 0 := by
      unfold φ
      rw [map_neg]
      exact congrArg Neg.neg ((LinearEquiv.ofBijective (contract θ) hθ).apply_symm_apply _)
    let v : Fin (2*k+1) → V := Fin.tail u
    have hz : divided θ (d-k) * ExteriorAlgebra.ιMulti ℂ (2*k+1) v = 0 :=
      above_top (r := 2*(d-k) + (2*k+1)) (by omega)
        (mul_mem_of_mem (divided_mem θ _) (exteriorPower.ιMulti ℂ _ v).property)
    have h := congrArg (interior φ) hz
    rw [map_zero, show d-k = d-(k+1)+1 by omega, interior_divided_mul, hc, map_neg,
      neg_mul, ← sub_eq_add_neg, sub_eq_zero, interior_multi,
      show d-(k+1)+1 = d-k by omega, Finset.mul_sum] at h
    have hcomm : Commute (divided θ (d-(k+1))) (ExteriorAlgebra.ι ℂ (u 0)) :=
      ((commute_generator θ (u 0)).pow_left _).smul_left _
    change divided θ (d-(k+1)) * ExteriorAlgebra.ιMulti ℂ (2*k+2) u = _
    rw [ExteriorAlgebra.ιMulti_succ_apply, ← mul_assoc, hcomm.eq, mul_assoc]
    change ExteriorAlgebra.ι ℂ (u 0) * (divided θ (d-(k+1)) *
      ExteriorAlgebra.ιMulti ℂ (2*k+1) v) = _
    rw [← h, pfaffian, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_smul_comm, ih (by omega), smul_smul]
    rfl

end Pfaffian
section Products

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}

local notation "ι" => ExteriorAlgebra.ι ℂ

def pairs (a b : Fin n → V) : ExteriorAlgebra ℂ V :=
  ExteriorAlgebra.ιMulti ℂ (2*n) (interleave a b)

/-- The positive order in each block is a, b, σa, σb. -/
def blocks (a y b t : Fin n → V) : ExteriorAlgebra ℂ V :=
  pairs (interleave a y) (interleave b t)

omit [AddCommGroup V] [Module ℂ V] in
lemma interleave_cut (a b : Fin (n+1) → V) :
    (interleave a b ∘ Fin.castSucc ∘ Fin.castSucc : Fin (2*n) → V) =
      interleave (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) := by
  funext i
  simp only [interleave, interleaveIdx, Function.comp_apply, Fin.val_castSucc]
  split_ifs <;> rfl

omit [AddCommGroup V] [Module ℂ V] in
lemma interleave_penult (a b : Fin (n+1) → V) :
    interleave a b (Fin.last (2*n)).castSucc = a (Fin.last n) := by
  simp [interleave, interleaveIdx, Fin.last]

omit [AddCommGroup V] [Module ℂ V] in
lemma interleave_last (a b : Fin (n+1) → V) :
    interleave a b (Fin.last (2*n+1)) = b (Fin.last n) := by
  simp [interleave, interleaveIdx, Fin.last]
  congr 1
  ext
  simp
  omega

lemma blocks_succ (a y b t : Fin (n+1) → V) :
    blocks a y b t =
      blocks (a ∘ Fin.castSucc) (y ∘ Fin.castSucc) (b ∘ Fin.castSucc) (t ∘ Fin.castSucc) *
      (ι (a (Fin.last n)) * ι (b (Fin.last n)) * (ι (y (Fin.last n)) * ι (t (Fin.last n)))) := by
  unfold blocks pairs
  erw [ιMulti_interleave_succ (K := ℂ) (g := 2*n+1) (interleave a y) (interleave b t),
    ιMulti_interleave_succ (g := 2*n),
    Function.comp_assoc, Function.comp_assoc, interleave_cut, interleave_cut,
    Function.comp_apply, Function.comp_apply, interleave_penult, interleave_penult,
    interleave_last, interleave_last, mul_assoc]

lemma shuffle (a b c d : V) :
    ι a * ι b * (ι c * ι d) = -(ι a * ι c * (ι b * ι d)) := by
  rw [mul_assoc, ← mul_assoc (ι b), ι_mul_ι_swap c b, neg_mul, mul_neg,
    mul_assoc, mul_assoc]

lemma two_by_two (p q r s : ℂ) (a b : V) :
    ι (p • a + q • b) * ι (r • a + s • b) = (p*s-q*r) • (ι a * ι b) := by
  simp only [map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    ExteriorAlgebra.ι_sq_zero, smul_zero, ι_mul_ι_swap a b, smul_neg]
  module

lemma blocks_det (p q : ℂ) (a y b t : Fin n → V) :
    blocks a y (fun i => p • b i + q • t i) (fun i => q • b i + p • t i) =
      (p*p-q*q)^n • blocks a y b t := by
  induction n with
  | zero => simp [blocks, pairs]
  | succ n ih =>
    rw [blocks_succ, blocks_succ a y b t, shuffle, two_by_two,
      shuffle (a _) (b _) (y _) (t _), mul_smul_comm, ← smul_neg]
    change blocks _ _ (fun i => p • (b ∘ Fin.castSucc) i + q • (t ∘ Fin.castSucc) i)
      (fun i => q • (b ∘ Fin.castSucc) i + p • (t ∘ Fin.castSucc) i) * _ = _
    rw [ih, smul_mul_assoc, mul_smul_comm, smul_smul, pow_succ]

def weilProduct (z : ℂ) (a y b t : Fin n → V) : ExteriorAlgebra ℂ V :=
  pairs (fun i => a i + z • y i) (fun i => b i + z • t i)

lemma weilProduct_mul (z u : ℂ) (a y b t : Fin n → V) :
    weilProduct z a y b t * weilProduct u a y b t =
      ((u-z)^2)^n • blocks a y b t := by
  have h2 (x y : V) :
      ι (x + z • y) * ι (x + u • y) = (u-z) • (ι x * ι y) := by
    simpa using two_by_two 1 z 1 u x y
  induction n with
  | zero => simp [weilProduct, blocks, pairs]
  | succ n ih =>
    let l := Fin.last n
    let P (s : ℂ) := weilProduct s (a ∘ Fin.castSucc) (y ∘ Fin.castSucc)
      (b ∘ Fin.castSucc) (t ∘ Fin.castSucc)
    let Q (s : ℂ) := ι (a l + s • y l) * ι (b l + s • t l)
    have step (s : ℂ) : weilProduct s a y b t = P s * Q s := ιMulti_interleave_succ _ _
    have hc : Commute (Q z) (P u) := by
      unfold Q P weilProduct pairs
      rw [← coe_ιMulti_two, ← exteriorPower.ιMulti_apply_coe]
      exact commute_of_even (a := 1) (b := n) _ _
    have hq : Q z * Q u = (u-z)^2 • (ι (a l) * ι (b l) * (ι (y l) * ι (t l))) := by
      unfold Q
      rw [shuffle, h2, h2, smul_mul_assoc, mul_smul_comm, smul_smul, ← sq,
        shuffle (a l) (b l), smul_neg]
    rw [step, step, mul_assoc, ← mul_assoc (Q z), hc.eq, mul_assoc (P u), hq,
      ← mul_assoc, blocks_succ]
    unfold P
    rw [ih, smul_mul_assoc, mul_smul_comm, smul_smul, pow_succ _ n]

end Products

/-- The two allowed covers. -/
inductive Cover where
  | triple
  | quadruple
  deriving DecidableEq

open Cover

abbrev m : Cover → ℕ | triple => 3 | quadruple => 4
def traceCoeff : Cover → ℤ | triple => 1 | quadruple => 0
def p (c : Cover) : ℤ := 1 + traceCoeff c
def q (c : Cover) : ℤ := -traceCoeff c
def M (c : Cover) : Matrix (Fin 2) (Fin 2) ℤ := !![p c, q c; q c, p c]
def χ (c : Cover) (n : ℕ) : ℤ := (M c).det ^ n

theorem matrices :
    M triple = !![(2 : ℤ), -1; -1, 2] ∧ M quadruple = 1 ∧
    (M triple).det = 3 ∧ (M quadruple).det = 1 := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  all_goals norm_num [M, p, q, traceCoeff, Matrix.det_fin_two]

@[simp] theorem χ_triple (n : ℕ) : χ triple n = 3^n := by rw [χ, matrices.2.2.1]
@[simp] theorem χ_quadruple (n : ℕ) : χ quadruple n = 1 := by rw [χ, matrices.2.2.2, one_pow]

theorem χ_ne (c : Cover) (n : ℕ) : (χ c n : ℂ) ≠ 0 := by
  cases c <;> simp

abbrev Half (n : ℕ) := Fin n ⊕ Fin n
abbrev Idx (n : ℕ) := Half n ⊕ Half n
abbrev Lattice (n : ℕ) := Idx n → ℤ
abbrev Forms (n : ℕ) := Idx n → ℂ
abbrev Coh (n : ℕ) := ExteriorAlgebra ℂ (Forms n)
abbrev Middle (n : ℕ) := ⋀[ℂ]^(2*n) (Forms n)

variable {n : ℕ}

theorem lattice_rank (n : ℕ) : finrank ℤ (Lattice n) = 4*n := by
  simp [Lattice, Idx, Half]
  omega

theorem forms_rank (n : ℕ) : finrank ℂ (Forms n) = 2*(2*n) := by
  simp [Forms, Idx, Half]
  omega

/-- Each side of one handle, in the basis of two translated differences. -/
def cross (c : Cover) (x y z t : ℤ) : ℤ :=
  x * (p c*z + q c*t) + y * (q c*z + p c*t)

def block (c : Cover) (u v : Lattice n) (i : Fin n) : ℤ :=
  cross c (u (.inl (.inl i))) (u (.inl (.inr i))) (v (.inr (.inl i))) (v (.inr (.inr i))) -
  cross c (v (.inl (.inl i))) (v (.inl (.inr i))) (u (.inr (.inl i))) (u (.inr (.inr i)))

def E (c : Cover) (u v : Lattice n) : ℤ := ∑ i, block c u v i

theorem E_alternating (c : Cover) (u v : Lattice n) :
    E c u u = 0 ∧ E c u v = -E c v u := by
  simp [E, block, Finset.sum_sub_distrib]

def rotate (c : Cover) (u : Half n → ℤ) : Half n → ℤ :=
  Sum.elim (fun i => -u (.inr i)) (fun i => u (.inl i) - traceCoeff c * u (.inr i))

def σ (c : Cover) (n : ℕ) : Module.End ℤ (Lattice n) where
  toFun u := Sum.elim (rotate c (u ∘ Sum.inl)) (rotate c (u ∘ Sum.inr))
  map_add' u v := by
    funext i
    rcases i with (i | i) | (i | i) <;> simp [rotate] <;> ring
  map_smul' r u := by
    funext i
    rcases i with (i | i) | (i | i) <;> simp [rotate] <;> ring

theorem σ_polynomial (c : Cover) (u : Lattice n) :
    σ c n (σ c n u) + traceCoeff c • σ c n u + u = 0 := by
  funext i
  rcases i with (i | i) | (i | i) <;> simp [σ, rotate] <;> ring

theorem σ_preserves (c : Cover) (u v : Lattice n) :
    E c (σ c n u) (σ c n v) = E c u v := by
  apply Finset.sum_congr rfl
  intro i _
  cases c <;> simp [block, cross, σ, rotate, p, q, traceCoeff] <;> ring

theorem σ_order (c : Cover) (hn : 0 < n) :
    σ c n ^ m c = 1 ∧ ∀ k : ℕ, 0 < k → k < m c → σ c n ^ k ≠ 1 := by
  constructor
  · ext u i
    rcases i with (i | i) | (i | i) <;> cases c <;>
      simp [m, pow_succ, Module.End.mul_apply, σ, rotate, traceCoeff] <;> ring
  · intro k hk hm h
    let i : Fin n := ⟨0, hn⟩
    let a : Lattice n := Pi.single (.inl (.inl i)) 1
    have he := congrFun (LinearMap.congr_fun h a) (.inl (.inl i))
    cases c <;> simp [m] at hm <;> interval_cases k <;>
      norm_num [pow_succ, Module.End.mul_apply, σ, rotate, traceCoeff, a, Pi.single_apply] at he

/-- On the separate sheets the generator differences have zero sum for m=3,
and opposite entries for m=4. The last dot product accounts for j*Θ = 2θ. -/
def differences : (c : Cover) → ℤ → ℤ → Fin (m c) → ℤ
  | triple, x, y => ![x, y-x, -y]
  | quadruple, x, y => ![x, y, -x, -y]

def normKernel : (c : Cover) → (Fin (m c) → ℤ) → Prop
  | triple, u => u 0 + u 1 + u 2 = 0
  | quadruple, u => u 0 + u 2 = 0 ∧ u 1 + u 3 = 0

theorem differences_basis (c : Cover) (u : Fin (m c) → ℤ) :
    normKernel c u ↔ ∃! v : ℤ × ℤ, differences c v.1 v.2 = u := by
  cases c
  · constructor
    · intro h
      change u 0 + u 1 + u 2 = 0 at h
      refine ⟨(u 0, -u 2), ?_, ?_⟩
      · funext i
        change Fin 3 at i
        fin_cases i <;> simp [differences]
        omega
      · rintro ⟨x,y⟩ he
        rw [← he]
        simp [differences]
    · rintro ⟨⟨x,y⟩, rfl, _⟩
      simp [normKernel, differences]
  · constructor
    · intro h
      change u 0 + u 2 = 0 ∧ u 1 + u 3 = 0 at h
      refine ⟨(u 0, u 1), ?_, ?_⟩
      · funext i
        change Fin 4 at i
        fin_cases i <;> simp [differences] <;> omega
      · rintro ⟨x,y⟩ he
        rw [← he]
        rfl
    · rintro ⟨⟨x,y⟩, rfl, _⟩
      simp [normKernel, differences]

theorem differences_dot (c : Cover) (x y z t : ℤ) :
    ∑ j, differences c x y j * differences c z t j =
      (if c = triple then 1 else 2) * cross c x y z t := by
  cases c
  · erw [Fin.sum_univ_three]
    simp [differences, cross, p, q, traceCoeff]
    ring
  · erw [Fin.sum_univ_four]
    simp [differences, cross, p, q, traceCoeff]
    ring

def integralForm (c : Cover) (n : ℕ) : Lattice n →ₗ[ℤ] Lattice n →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (E c)
    (fun _ _ _ => by
      simp only [E, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [block, cross, Pi.add_apply]
      ring)
    (fun _ _ _ => by
      simp only [E, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [block, cross, Pi.smul_apply, smul_eq_mul]
      ring)
    (fun _ _ _ => by
      simp only [E, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [block, cross, Pi.add_apply]
      ring)
    (fun _ _ _ => by
      simp only [E, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [block, cross, Pi.smul_apply, smul_eq_mul]
      ring)

def aPair (i : Fin n) : Fin 2 → Lattice n :=
  ![Pi.single (.inl (.inl i)) 1, Pi.single (.inl (.inr i)) 1]
def bPair (i : Fin n) : Fin 2 → Lattice n :=
  ![Pi.single (.inr (.inl i)) 1, Pi.single (.inr (.inr i)) 1]

theorem σ_basis (c : Cover) (i : Fin n) :
    σ c n (aPair i 0) = aPair i 1 ∧ σ c n (bPair i 0) = bPair i 1 := by
  constructor <;> funext j <;> rcases j with (j | j) | (j | j) <;>
    simp [σ, rotate, aPair, bPair, Pi.single_apply]

theorem basis_pairings (c : Cover) (i j : Fin n) (s t : Fin 2) :
    E c (aPair i s) (aPair j t) = 0 ∧ E c (bPair i s) (bPair j t) = 0 ∧
    E c (aPair i s) (bPair j t) = if i = j then M c s t else 0 := by
  refine ⟨?_, ?_, ?_⟩
  · fin_cases s <;> fin_cases t <;> simp [E, block, cross, aPair, Pi.single_apply]
  · fin_cases s <;> fin_cases t <;> simp [E, block, cross, bPair, Pi.single_apply]
  · rw [E, Finset.sum_eq_single i]
    · by_cases h : i = j
      · subst j
        fin_cases s <;> fin_cases t <;> simp [block, cross, aPair, bPair, M]
      · fin_cases s <;> fin_cases t <;>
          simp [block, cross, aPair, bPair, h]
    · intro k _ h
      fin_cases s <;> simp [block, cross, aPair, h]
    · simp

def basis (n : ℕ) : Basis (Idx n) ℂ (Forms n) := Pi.basisFun ℂ _
def xa (i : Fin n) := basis n (.inl (.inl i))
def ya (i : Fin n) := basis n (.inl (.inr i))
def xb (i : Fin n) := basis n (.inr (.inl i))
def yb (i : Fin n) := basis n (.inr (.inr i))

def volume (n : ℕ) : Coh n := blocks (xa (n := n)) ya xb yb

def reindexHalf (n : ℕ) : Fin (2*n) ≃ Half n :=
  Equiv.ofBijective _ (interleaveIdx_bijective n)

theorem volume_ne (n : ℕ) : volume n ≠ 0 := by
  let b := (basis n).reindex (Equiv.sumCongr (reindexHalf n) (reindexHalf n)).symm
  have ha : b ∘ Sum.inl = interleave xa ya := by
    funext i
    simp only [b, Basis.reindex_apply, Function.comp_apply, Equiv.symm_symm,
      Equiv.sumCongr_apply, Sum.map_inl, reindexHalf, Equiv.ofBijective_apply, interleave]
    cases interleaveIdx n i <;> rfl
  have hb : b ∘ Sum.inr = interleave xb yb := by
    funext i
    simp only [b, Basis.reindex_apply, Function.comp_apply, Equiv.symm_symm,
      Equiv.sumCongr_apply, Sum.map_inr, reindexHalf, Equiv.ofBijective_apply, interleave]
    cases interleaveIdx n i <;> rfl
  have h := ιMulti_basis_ne_zero (interleaveBasis b)
  rw [coe_interleaveBasis, ha, hb] at h
  exact fun he => h (Subtype.ext he)

/-- Only restriction to the top degree matters. The chosen extension integrates
the oriented integral unit volume to one. -/
def integrate (n : ℕ) : Dual ℂ (Coh n) :=
  (Module.Projective.exists_dual_eq_one ℂ (volume_ne n)).choose

@[simp] theorem integrate_volume (n : ℕ) : integrate n (volume n) = 1 :=
  (Module.Projective.exists_dual_eq_one ℂ (volume_ne n)).choose_spec

def θ (c : Cover) (n : ℕ) : ⋀[ℂ]^2 (Forms n) :=
  sympVec (interleave xa ya)
    (interleave (fun i => (p c : ℂ) • xb i + (q c : ℂ) • yb i)
      (fun i => (q c : ℂ) • xb i + (p c : ℂ) • yb i))

def A (c : Cover) (n : ℕ) : Middle n := ⟨divided (θ c n) n, divided_mem _ _⟩

theorem top_power (c : Cover) (n : ℕ) :
    divided (θ c n) (2*n) = (χ c n : ℂ) • volume n := by
  rw [θ, divided_top]
  unfold volume
  rw [χ, M, Matrix.det_fin_two]
  simp only [Int.cast_pow, Int.cast_sub, Int.cast_mul]
  exact blocks_det _ _ _ _ _ _

theorem integral_top (c : Cover) (n : ℕ) :
    integrate n (divided (θ c n) (2*n)) = (χ c n : ℂ) := by
  simp [top_power]

theorem nondegenerate (c : Cover) (n : ℕ) : IsNondegenerate (θ c n) := by
  apply isNondegenerate_of_wedgePow_ne_zero (forms_rank n)
  intro h
  have e := integral_top c n
  rw [divided, ← coe_wedgePow, h, ZeroMemClass.coe_zero, smul_zero, map_zero] at e
  exact χ_ne c n e.symm

/-- Evaluation on an integral homology class. -/
def ev (u : Lattice n) : Dual ℂ (Forms n) :=
  (basis n).constr ℂ (fun i => (u i : ℂ))

@[simp] lemma ev_basis (u : Lattice n) (i : Idx n) : ev u (basis n i) = u i := by
  simp [ev]

/-- Evaluate the exterior polarization itself on two integral vectors. -/
theorem θ_eval (c : Cover) (u v : Lattice n) :
    ev v (contract (θ c n) (ev u)) = (E c u v : ℂ) := by
  rw [θ, contract_sympVec, map_sum]
  let a := Sum.elim (xa (n := n)) ya
  let b := Sum.elim (fun i : Fin n => (p c : ℂ) • xb i + (q c : ℂ) • yb i)
    (fun i => (q c : ℂ) • xb i + (p c : ℂ) • yb i)
  let f := fun i => ev v (ev u (a i) • b i - ev u (b i) • a i)
  change ∑ i, f (reindexHalf n i) = _
  rw [Equiv.sum_comp, Fintype.sum_sum_type, ← Finset.sum_add_distrib, E, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [f, a, b, xa, ya, xb, yb, block, cross]
  ring

def σStar (c : Cover) (n : ℕ) : Module.End ℂ (Forms n) :=
  (basis n).constr ℂ (Sum.elim
    (Sum.elim (fun i => -ya i) (fun i => xa i - (traceCoeff c : ℂ) • ya i))
    (Sum.elim (fun i => -yb i) (fun i => xb i - (traceCoeff c : ℂ) • yb i)))

theorem σStar_dual (c : Cover) (u : Lattice n) :
    (ev u).comp (σStar c n) = ev (σ c n u) := by
  apply (basis n).ext
  intro i
  rcases i with (i | i) | (i | i) <;>
    simp [σStar, σ, rotate, xa, ya, xb, yb]

/-- The positive-imaginary primitive roots in the paper. -/
def ζ : Cover → ℂ
  | triple => (-1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2
  | quadruple => Complex.I

theorem ζ_poly (c : Cover) : ζ c ^ 2 + (traceCoeff c : ℂ) * ζ c + 1 = 0 := by
  cases c
  · have h : (Real.sqrt 3 : ℂ)^2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    norm_num [ζ, traceCoeff]
    linear_combination (Complex.I ^ 2 / 4) * h + (3/4) * Complex.I_sq
  · norm_num [ζ, traceCoeff, Complex.I_sq]

theorem ζ_conj (c : Cover) : conj (ζ c) = -(traceCoeff c : ℂ) - ζ c := by
  have h2 : conj (2 : ℂ) = 2 := by rw [show (2 : ℂ) = 1+1 by norm_num, map_add, map_one]
  cases c <;> simp [ζ, traceCoeff, h2]
  ring

theorem ζ_bar_poly (c : Cover) :
    conj (ζ c)^2 + (traceCoeff c : ℂ)*conj (ζ c) + 1 = 0 := by
  rw [ζ_conj]
  linear_combination ζ_poly c

theorem ζ_unit (c : Cover) : ζ c * conj (ζ c) = 1 := by
  rw [ζ_conj]
  linear_combination -ζ_poly c

theorem ζ_delta (c : Cover) : (conj (ζ c) - ζ c)^2 = -(m c : ℂ) := by
  rw [ζ_conj]
  have h := ζ_poly c
  cases c <;> norm_num [m, traceCoeff] at h ⊢ <;> linear_combination 4 * h

def factors (z : ℂ) (n : ℕ) : Fin (2*n) → Forms n :=
  interleave (fun i => xa i + z • ya i) (fun i => xb i + z • yb i)

def detLine (z : ℂ) (n : ℕ) : Middle n :=
  exteriorPower.ιMulti ℂ (2*n) (factors z n)

def w (c : Cover) (n : ℕ) : Middle n := detLine (ζ c) n
def wBar (c : Cover) (n : ℕ) : Middle n := detLine (conj (ζ c)) n

def eig (c : Cover) (z : ℂ) (n : ℕ) : Submodule ℂ (Forms n) :=
  LinearMap.ker (σStar c n - z • LinearMap.id)

theorem factor_eigen (c : Cover) (z : ℂ) (hz : z^2 + (traceCoeff c : ℂ)*z+1 = 0)
    (i : Fin (2*n)) : factors z n i ∈ eig c z n := by
  have he : -(1 : ℂ) - z * (traceCoeff c : ℂ) = z*z := by linear_combination -hz
  rw [eig, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, LinearMap.smul_apply,
    LinearMap.id_apply]
  unfold factors interleave
  rw [Function.comp_apply]
  rcases interleaveIdx n i with j | j <;>
    simp only [Sum.elim_inl, Sum.elim_inr, map_add, map_smul, σStar, xa, ya, xb, yb,
      Basis.constr_basis, smul_add, smul_sub, smul_smul, ← he] <;> module

def eigenWedge (c : Cover) (z : ℂ) (n : ℕ) : Submodule ℂ (Middle n) :=
  LinearMap.range (exteriorPower.map (2*n) (eig c z n).subtype)

theorem detLine_eigen (c : Cover) (z : ℂ) (hz : z^2 + (traceCoeff c : ℂ)*z+1 = 0)
    (n : ℕ) : detLine z n ∈ eigenWedge c z n := by
  refine ⟨exteriorPower.ιMulti ℂ (2*n) (fun i => ⟨factors z n i, factor_eigen c z hz i⟩), ?_⟩
  rw [exteriorPower.map_apply_ιMulti]
  rfl

theorem weil_eigen (c : Cover) (n : ℕ) :
    w c n ∈ eigenWedge c (ζ c) n ∧ wBar c n ∈ eigenWedge c (ζ c)⁻¹ n := by
  have h : (ζ c)⁻¹ = conj (ζ c) := inv_eq_of_mul_eq_one_right (ζ_unit c)
  rw [h]
  refine ⟨detLine_eigen _ _ (ζ_poly c) n, detLine_eigen _ _ (ζ_bar_poly c) n⟩

theorem detLine_mul (z u : ℂ) (n : ℕ) :
    (detLine z n : Coh n) * detLine u n = ((u-z)^2)^n • volume n :=
  weilProduct_mul z u xa ya xb yb

theorem integral_weil (c : Cover) (n : ℕ) :
    integrate n ((w c n : Coh n) * wBar c n) = (-1 : ℂ)^n * (m c : ℂ)^n := by
  rw [w, wBar, detLine_mul, ζ_delta, map_smul, integrate_volume, smul_eq_mul,
    mul_one, ← mul_pow, neg_one_mul]

/-- Complexification of the rational Weil plane. -/
def W (c : Cover) (n : ℕ) : Submodule ℂ (Middle n) :=
  Submodule.span ℂ (Set.range ![w c n, wBar c n])

theorem weil_plane (c : Cover) (hn : 0 < n) : finrank ℂ (W c n) = 2 := by
  have hne : (w c n : Coh n) * wBar c n ≠ 0 := by
    intro h
    have e := integral_weil c n
    rw [h, map_zero] at e
    cases c <;> norm_num [m] at e
  have hz : (wBar c n : Coh n) * wBar c n = 0 := by
    simp [wBar, detLine_mul, zero_pow hn.ne']
  have hli : LinearIndependent ℂ ![w c n, wBar c n] := by
    rw [linearIndependent_fin2]
    constructor
    · intro h
      apply hne
      simp [show wBar c n = 0 from h]
    · intro s hs
      apply hne
      rw [← show s • wBar c n = w c n from hs, Submodule.coe_smul, smul_mul_assoc, hz, smul_zero]
  rw [W, finrank_span_eq_card hli, Fintype.card_fin]

/-- Equation (3), with the one-forms written first as in the paper. -/
theorem prop_3_1_pfaffian_identity (c : Cover) (n k : ℕ) (hk : k ≤ 2*n)
    (u : Fin (2*k) → Forms n) :
    integrate n (ExteriorAlgebra.ιMulti ℂ (2*k) u * divided (θ c n) (2*n-k)) =
      (χ c n : ℂ) * pfaffian (dualE (nondegenerate c n)) k u := by
  have hc : Commute (ExteriorAlgebra.ιMulti ℂ (2*k) u) (divided (θ c n) (2*n-k)) :=
    commute_of_even (exteriorPower.ιMulti ℂ (2*k) u) ⟨_, divided_mem _ _⟩
  rw [hc.eq, pfaffian_wedge (forms_rank n) (nondegenerate c n) k hk u, map_smul,
    integral_top, smul_eq_mul, mul_comm]

/-- In degree two the inverse contraction pairing is exactly the paper's E. -/
theorem dualE_integral (c : Cover) (hn : 0 < n) (x y : Forms n) :
    dualE (nondegenerate c n) x y = (χ c n : ℂ)⁻¹ *
      integrate n (ExteriorAlgebra.ι ℂ x * ExteriorAlgebra.ι ℂ y *
        divided (θ c n) (2*n-1)) := by
  have h := prop_3_1_pfaffian_identity c n 1 (by omega) ![x,y]
  have hp : pfaffian (dualE (nondegenerate c n)) 1 ![x,y] = dualE (nondegenerate c n) x y := by
    simp [pfaffian, Fin.tail_def]
  rw [hp, ← exteriorPower.ιMulti_apply_coe, coe_ιMulti_two] at h
  rw [h, inv_mul_cancel_left₀ (χ_ne c n)]

/-- Intersection with a decomposable test class. -/
def test (x : Middle n) : Forms n [⋀^Fin (2*n)]→ₗ[ℂ] ℂ :=
  ((integrate n).comp (LinearMap.mul ℂ (Coh n) (x : Coh n))).compAlternatingMap
    (ExteriorAlgebra.ιMulti ℂ (2*n))

lemma test_apply (x : Middle n) (u : Fin (2*n) → Forms n) :
    test x u = integrate n ((x : Coh n) * ExteriorAlgebra.ιMulti ℂ (2*n) u) := rfl

theorem test_A (c : Cover) (u : Fin (2*n) → Forms n) :
    test (A c n) u = (χ c n : ℂ) * pfaffian (dualE (nondegenerate c n)) n u := by
  have h := pfaffian_wedge (forms_rank n) (nondegenerate c n) n (by omega) u
  rw [show 2*n-n = n by omega] at h
  change integrate n (divided (θ c n) n * ExteriorAlgebra.ιMulti ℂ (2*n) u) = _
  rw [h, map_smul, integral_top, smul_eq_mul, mul_comm]

/-- The integral is injective on the one-dimensional top degree. -/
lemma integral_injective (n : ℕ) :
    Function.Injective ((integrate n).comp (⋀[ℂ]^(2*(2*n)) (Forms n)).subtype) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [exteriorPower.finrank_eq, forms_rank, Nat.choose_self, finrank_self])).mpr
  intro s
  have hv : volume n ∈ ⋀[ℂ]^(2*(2*n)) (Forms n) :=
    (exteriorPower.ιMulti ℂ _ (interleave (interleave xa ya) (interleave xb yb))).property
  refine ⟨s • ⟨volume n, hv⟩, ?_⟩
  simp

/-- Decomposable tests determine the entire middle class by perfect wedge duality. -/
theorem test_ext {x y : Middle n} (h : ∀ u, test x u = test y u) : x = y := by
  let vol := LinearEquiv.ofFinrankEq (R := ℂ) (⋀[ℂ]^(finrank ℂ (Forms n)) (Forms n)) ℂ
    (by rw [exteriorPower.finrank_eq, Nat.choose_self, finrank_self])
  have hd : 2*n + 2*n = finrank ℂ (Forms n) := by rw [forms_rank]; omega
  apply (LinearMap.IsPerfPair.bijective_left (exteriorPower.wedgePairing vol hd)).1
  apply LinearMap.ext_on (exteriorPower.ιMulti_span ℂ (2*n) (Forms n))
  rintro _ ⟨u, rfl⟩
  have he : exteriorPower.wedge ℂ (Forms n) (2*n) (2*n) x (exteriorPower.ιMulti ℂ _ u) =
      exteriorPower.wedge ℂ (Forms n) (2*n) (2*n) y (exteriorPower.ιMulti ℂ _ u) := by
    apply Subtype.ext
    rw [coe_wedge, coe_wedge, exteriorPower.ιMulti_apply_coe]
    have hxy := integral_injective n
      (a₁ := ⟨_, show (x : Coh n) * ExteriorAlgebra.ιMulti ℂ (2*n) u ∈
        ⋀[ℂ]^(2*(2*n)) (Forms n) by
          rw [two_mul (2*n)]
          exact mul_mem_of_mem x.property (exteriorPower.ιMulti ℂ _ u).property⟩)
      (a₂ := ⟨_, show (y : Coh n) * ExteriorAlgebra.ιMulti ℂ (2*n) u ∈
        ⋀[ℂ]^(2*(2*n)) (Forms n) by
          rw [two_mul (2*n)]
          exact mul_mem_of_mem y.property (exteriorPower.ιMulti ℂ _ u).property⟩) (h u)
    exact congrArg Subtype.val hxy
  simp only [exteriorPower.wedgePairing, LinearMap.compr₂_apply, he]

/-- The character on each individual factor of the ordered product, tested
after pushforward. No condition on the mean is part of this definition. -/
def CharacterTest (c : Cover) (ξ : ℂ) (x : Middle n) : Prop :=
  ∀ (u : Fin (2*n) → Forms n) (i : Fin (2*n)),
    test x (Function.update u i (σStar c n (u i))) = ξ * test x u

lemma character_zero {c : Cover} {ξ z : ℂ} {x : Middle n} (h : CharacterTest c ξ x)
    (hne : z ≠ ξ) (u : Fin (2*n) → Forms n) (i : Fin (2*n)) (hi : u i ∈ eig c z n) :
    test x u = 0 := by
  have e := h u i
  rw [eig, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero,
    LinearMap.smul_apply, LinearMap.id_apply] at hi
  rw [hi, AlternatingMap.map_update_smul, Function.update_eq_self, smul_eq_mul] at e
  exact (mul_eq_zero.mp (show (z - ξ) * test x u = 0 by rw [sub_mul, e, sub_self])).resolve_left
    (sub_ne_zero.mpr hne)

lemma detLine_repeated (z : ℂ) (u : Fin (2*n) → Forms n) (i j : Fin (2*n))
    (h : factors z n i = u j) : test (detLine z n) u = 0 := by
  rw [test_apply, detLine, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_mul_ιMulti]
  have hz := (ExteriorAlgebra.ιMulti ℂ (2*n+2*n)).map_eq_zero_of_eq
    (Fin.append (factors z n) u) (i := Fin.castAdd (2*n) i) (j := Fin.natAdd (2*n) j)
    (by rw [Fin.append_left, Fin.append_right, h]) (ne_of_lt (show i.val < 2*n+j.val by omega))
  rw [hz, map_zero]

lemma detLine_pair_ne (a b : ℂ) (hne : a ≠ b) (n : ℕ) :
    test (detLine b n) (factors a n) ≠ 0 := by
  change integrate n ((detLine b n : Coh n) * (detLine a n : Coh n)) ≠ 0
  rw [detLine_mul, map_smul, integrate_volume, smul_eq_mul, mul_one]
  exact pow_ne_zero _ (pow_ne_zero _ (sub_ne_zero.mpr hne))

theorem two_frames (a b : ℂ) (hne : a ≠ b) (n : ℕ) :
    ∃ B : Basis (Fin (2*n) ⊕ Fin (2*n)) ℂ (Forms n),
      (∀ j, B (.inl j) = factors a n j) ∧ (∀ j, B (.inr j) = factors b n j) := by
  let U := factors a n
  let V := factors b n
  have hli : LinearIndependent ℂ (Fin.append U V) := by
    by_contra hd
    have hz := (ExteriorAlgebra.ιMulti ℂ (2*n+2*n)).map_linearDependent _ hd
    rw [← ExteriorAlgebra.ιMulti_mul_ιMulti] at hz
    apply detLine_pair_ne b a hne.symm n
    change integrate n (ExteriorAlgebra.ιMulti ℂ (2*n) U *
      ExteriorAlgebra.ιMulti ℂ (2*n) V) = 0
    rw [hz, map_zero]
  let B := (Basis.mk hli (hli.span_eq_top_of_card_eq_finrank' (by
    rw [Fintype.card_fin, forms_rank, two_mul (2*n)])).ge).reindex finSumFinEquiv.symm
  have hl (j : Fin (2*n)) : B (.inl j) = U j := by simp [B]
  have hr (j : Fin (2*n)) : B (.inr j) = V j := by
    simp only [B, Basis.reindex_apply, Equiv.symm_symm, Basis.coe_mk,
      finSumFinEquiv_apply_right, Fin.append_right]
  exact ⟨B, hl, hr⟩

/-- A determinant class pairs only with the opposite character. -/
theorem detLine_character (c : Cover) (a b : ℂ) (hne : a ≠ b)
    (ha : a^2 + (traceCoeff c : ℂ)*a+1 = 0)
    (hb : b^2 + (traceCoeff c : ℂ)*b+1 = 0) (n : ℕ) :
    CharacterTest c b (detLine a n) := by
  intro u i
  let L := (test (detLine a n)).toMultilinearMap.toLinearMap u i
  obtain ⟨B, hl, hr⟩ := two_frames a b hne n
  have he : L.comp (σStar c n) = b • L := by
    apply B.ext
    rintro (j | j)
    · have hz : L (factors a n j) = 0 :=
        detLine_repeated a _ j i (by simp)
      have h := factor_eigen c a ha j
      rw [eig, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero,
        LinearMap.smul_apply, LinearMap.id_apply] at h
      rw [hl, LinearMap.comp_apply, h, map_smul, LinearMap.smul_apply, hz, smul_zero, smul_zero]
    · have h := factor_eigen c b hb j
      rw [eig, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero,
        LinearMap.smul_apply, LinearMap.id_apply] at h
      rw [hr, LinearMap.comp_apply, h, map_smul, LinearMap.smul_apply]
  have h := LinearMap.congr_fun he (u i)
  change test (detLine a n) (Function.update u i (σStar c n (u i))) =
    b * test (detLine a n) (Function.update u i (u i)) at h
  rwa [Function.update_eq_self] at h

/-- An ordered test that vanishes whenever one entry is from the second
eigenframe is a multiple of the second determinant class. -/
theorem single_character_line (a b : ℂ) (hne : a ≠ b) (x : Middle n)
    (h : ∀ (u : Fin (2*n) → Forms n) (i j : Fin (2*n)), u i = factors b n j → test x u = 0) :
    ∃ s : ℂ, x = s • detLine b n := by
  let U := factors a n
  obtain ⟨B, hl, hr⟩ := two_frames a b hne n
  let s := test x U / test (detLine b n) U
  have hs : test x U = test (s • detLine b n) U := by
    rw [test_apply (s • _), Submodule.coe_smul, smul_mul_assoc, map_smul, smul_eq_mul]
    change test x U = s * test (detLine b n) U
    exact (div_mul_cancel₀ _ (detLine_pair_ne a b hne n)).symm
  refine ⟨s, test_ext (fun u => AlternatingMap.congr_fun (B.ext_alternating ?_) u)⟩
  intro v hv
  by_cases he : ∃ i j, v i = Sum.inr j
  · obtain ⟨i, j, hij⟩ := he
    have hij' : B (v i) = factors b n j := by rw [hij, hr]
    rw [h _ i j hij', test_apply, Submodule.coe_smul, smul_mul_assoc, map_smul]
    exact (show s • test (detLine b n) (fun l => B (v l)) = 0 by
      rw [detLine_repeated b _ j i hij'.symm, smul_zero]).symm
  · have hall : ∀ i, ∃ j, v i = Sum.inl j := by
      intro i
      cases e : v i with
      | inl j => exact ⟨j, rfl⟩
      | inr j => exact (he ⟨i, j, e⟩).elim
    choose f hf using hall
    have hfi : Function.Injective f := fun i j e => hv (by rw [hf, hf, e])
    let τ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfi)
    have et : (fun i => B (v i)) = U ∘ τ := by funext i; rw [hf, hl]; rfl
    rw [et, AlternatingMap.map_perm, AlternatingMap.map_perm, hs]

theorem ζ_diff (c : Cover) : conj (ζ c) ≠ ζ c := by
  intro h
  have e := ζ_delta c
  rw [h, sub_self] at e
  cases c <;> norm_num [m] at e

/-- A common character on every factor restricts the class to the Weil plane.
The character of order two in the quadruple case has no contribution. -/
theorem character_support (c : Cover) (ξ : ℂ) (x : Middle n)
    (h : CharacterTest c ξ x) : x ∈ W c n := by
  by_cases he : ζ c = ξ
  · have hp := ζ_bar_poly c
    obtain ⟨s, hs⟩ := single_character_line (ζ c) (conj (ζ c)) (ζ_diff c).symm x
      (fun u i j hij => character_zero h ((ζ_diff c).trans_eq he) u i
        (by rw [hij]; exact factor_eigen c _ hp j))
    rw [hs]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  · obtain ⟨s, hs⟩ := single_character_line (conj (ζ c)) (ζ c) (ζ_diff c) x
      (fun u i j hij => character_zero h he u i (by rw [hij]; exact factor_eigen c _ (ζ_poly c) j))
    rw [hs]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)

theorem character_absent {c : Cover} {ξ : ℂ} {x : Middle n} (hn : 0 < n)
    (h : CharacterTest c ξ x) (ha : ζ c ≠ ξ) (hb : conj (ζ c) ≠ ξ) : x = 0 := by
  obtain ⟨s, hs⟩ := single_character_line (conj (ζ c)) (ζ c) (ζ_diff c) x
    (fun u i j hij => character_zero h ha u i (by rw [hij]; exact factor_eigen c _ (ζ_poly c) j))
  have hp : conj (ζ c)^2 + (traceCoeff c : ℂ)*conj (ζ c) + 1 = 0 := by
    rw [ζ_conj]
    linear_combination ζ_poly c
  have hz := character_zero h hb (factors (conj (ζ c)) n) ⟨0, by omega⟩ (factor_eigen c _ hp _)
  rw [hs, test_apply, Submodule.coe_smul, smul_mul_assoc, map_smul, smul_eq_mul] at hz
  have h0 := (mul_eq_zero.mp hz).resolve_right (detLine_pair_ne _ _ (ζ_diff c) n)
  rw [hs, h0, zero_smul]

theorem ζ_primitive (c : Cover) : IsPrimitiveRoot (ζ c) (m c) := by
  have hm : ζ c ^ m c = 1 := by
    have h := ζ_poly c
    cases c <;> norm_num [m, traceCoeff] at h ⊢
    · linear_combination (ζ triple - 1) * h
    · linear_combination (ζ quadruple ^ 2 - 1) * h
  have h1 : ζ c ≠ 1 := by
    intro e
    apply ζ_diff c
    rw [e, map_one]
  have h2 : ζ c ^ 2 ≠ 1 := by
    intro e
    have h0 : ζ c ≠ 0 := left_ne_zero_of_mul_eq_one (ζ_unit c)
    apply ζ_diff c
    apply mul_left_cancel₀ h0
    rw [ζ_unit, ← sq, e]
  refine IsPrimitiveRoot.mk_of_lt _ (by cases c <;> decide) hm ?_
  intro k hk hkm
  have hle : m c ≤ 4 := by cases c <;> decide
  have hk' : k < 4 := by omega
  interval_cases k
  · simpa only [pow_one] using h1
  · exact h2
  · intro e
    rw [show m c = 3 + 1 by omega, pow_succ, e, one_mul] at hm
    exact h1 hm

theorem m_ne (c : Cover) : (m c : ℂ) ≠ 0 := by cases c <;> norm_num [m]

section Fourier

variable {T : Type} [AddCommGroup T] [Module ℂ T]

/-- The unnormalised transform, with positive exponent as in Section 3. -/
def fourier (c : Cover) (z : Fin (m c) → T) (l : Fin (m c)) : T :=
  ∑ j, ((ζ c ^ j.val)^l.val) • z j

theorem orthogonality (c : Cover) (j k : Fin (m c)) :
    ∑ l : Fin (m c), (ζ c ^ k.val / ζ c ^ j.val)^l.val =
      if k = j then (m c : ℂ) else 0 := by
  have h := ζ_primitive c
  have hz : ζ c ≠ 0 := left_ne_zero_of_mul_eq_one (ζ_unit c)
  by_cases e : k = j
  · subst k
    simp [div_self (pow_ne_zero _ hz)]
  rw [ite_eq_right e, Fin.sum_univ_eq_sum_range]
  have hne : ζ c ^ k.val / ζ c ^ j.val ≠ 1 :=
    fun he => e (Fin.ext (h.pow_inj k.isLt j.isLt ((div_eq_one_iff_eq (pow_ne_zero _ hz)).mp he)))
  apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
  rw [geom_sum_mul, div_pow, pow_right_comm (ζ c) k.val (m c),
    pow_right_comm (ζ c) j.val (m c), h.pow_eq_one]
  simp

theorem fourier_inversion (c : Cover) (z : Fin (m c) → T) (j : Fin (m c)) :
    ∑ l : Fin (m c), ((ζ c ^ j.val)⁻¹ ^ l.val) • fourier c z l = (m c : ℂ) • z j := by
  simp only [fourier, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have h (k : Fin (m c)) : ∑ l : Fin (m c),
      ((ζ c ^ j.val)⁻¹ ^ l.val * (ζ c ^ k.val)^l.val) • z k =
      (if k = j then (m c : ℂ) else 0) • z k := by
    rw [← Finset.sum_smul, ← orthogonality c j k]
    simp only [div_eq_mul_inv, mul_comm ((ζ c ^ j.val)⁻¹ ^ _), mul_pow]
  simp only [h]
  simp [ite_smul]

/-- Inverting all nonconstant frequencies modulo a subspace. -/
theorem fourier_mod (c : Cover) (z : Fin (m c) → T) (S : Submodule ℂ T)
    (hs : ∀ l : Fin (m c), l.val ≠ 0 → fourier c z l ∈ S) (j : Fin (m c)) :
    z j - (m c : ℂ)⁻¹ • ∑ k, z k ∈ S := by
  let o : Fin (m c) := ⟨0, by cases c <;> decide⟩
  let f := fun l : Fin (m c) => ((ζ c ^ j.val)⁻¹ ^ l.val) • fourier c z l
  have h : ∑ l ∈ Finset.univ.erase o, f l ∈ S := by
    refine Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _ (hs l ?_)
    exact fun e => (Finset.mem_erase.mp hl).1 (Fin.ext e)
  have h0 : f o = ∑ k, z k := by simp [f, o, fourier]
  have hi : ∑ l ∈ Finset.univ.erase o, f l = (m c : ℂ) • z j - ∑ k, z k := by
    rw [← fourier_inversion, ← h0, eq_sub_iff_add_eq]
    exact Finset.sum_erase_add _ f (Finset.mem_univ o)
  rw [hi] at h
  simpa only [smul_sub, inv_smul_smul₀ (m_ne c)] using S.smul_mem (m c : ℂ)⁻¹ h

end Fourier

/-- Rosati multiplier of 1 − σ on P. -/
def r (c : Cover) : ℤ := 2 + traceCoeff c

theorem r_ne (c : Cover) : (r c : ℂ) ≠ 0 := by cases c <;> norm_num [r, traceCoeff]

def pull (c : Cover) (n : ℕ) : Module.End ℂ (Forms n) := LinearMap.id - σStar c n

lemma E_lambda (c : Cover) (u v : Lattice n) :
    E c (u - σ c n u) (v - σ c n v) = r c * E c u v := by
  rw [E, E, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases c <;> simp [block, cross, σ, rotate, p, q, r, traceCoeff] <;> ring

lemma ev_single (i : Idx n) :
    ev (Pi.single i 1) = (basis n).dualBasis i := by
  apply (basis n).ext
  intro j
  rw [ev_basis, Basis.dualBasis_apply_self]
  simp [Pi.single_apply, eq_comm]

lemma ev_separates {x y : Forms n} (h : ∀ v : Lattice n, ev v x = ev v y) : x = y := by
  apply (basis n).repr.injective
  ext i
  simpa only [ev_single, Basis.dualBasis_apply] using h (Pi.single i 1)

theorem E_nondegenerate (c : Cover) (u : Lattice n) (h : ∀ v, E c u v = 0) : u = 0 := by
  have he : contract (θ c n) (ev u) = 0 := ev_separates (fun v => by simp [θ_eval, h])
  have hz := (nondegenerate c n).1 (he.trans (map_zero _).symm)
  funext i
  have hi := LinearMap.congr_fun hz (basis n i)
  simpa using hi

lemma ev_pull (c : Cover) (u : Lattice n) :
    (pull c n).dualMap (ev u) = ev (u - σ c n u) := by
  apply (basis n).ext
  intro i
  simp only [LinearMap.dualMap_apply, pull, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
    ← LinearMap.comp_apply (ev u) (σStar c n), σStar_dual, ev_basis, Pi.sub_apply, Int.cast_sub]

lemma pull_contract (c : Cover) (φ : Dual ℂ (Forms n)) :
    pull c n (contract (θ c n) ((pull c n).dualMap φ)) = (r c : ℂ) • contract (θ c n) φ := by
  suffices he : pull c n ∘ₗ contract (θ c n) ∘ₗ (pull c n).dualMap =
      (r c : ℂ) • contract (θ c n) from LinearMap.congr_fun he φ
  apply (basis n).dualBasis.ext
  intro i
  rw [← ev_single, LinearMap.comp_apply, LinearMap.comp_apply, ev_pull, LinearMap.smul_apply]
  apply ev_separates
  intro v
  rw [← LinearMap.dualMap_apply, ev_pull, θ_eval, E_lambda, map_smul, θ_eval,
    Int.cast_mul, smul_eq_mul]

theorem pull_bijective (c : Cover) (n : ℕ) : Function.Bijective (pull c n) := by
  have hs : Function.Surjective (pull c n) := by
    intro x
    obtain ⟨φ, hφ⟩ := (nondegenerate c n).2 ((r c : ℂ)⁻¹ • x)
    exact ⟨_, (pull_contract c φ).trans (by rw [hφ, smul_inv_smul₀ (r_ne c)])⟩
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hs, hs⟩

lemma pull_dualE (c : Cover) (x y : Forms n) :
    dualE (nondegenerate c n) (pull c n x) (pull c n y) =
      (r c : ℂ) * dualE (nondegenerate c n) x y := by
  let e := LinearEquiv.ofBijective (contract (θ c n)) (nondegenerate c n)
  have he (v : Forms n) : contract (θ c n) (e.symm v) = v := e.apply_symm_apply _
  have h : (pull c n).dualMap (e.symm (pull c n x)) = (r c : ℂ) • e.symm x := by
    apply (nondegenerate c n).1
    apply (pull_bijective c n).1
    rw [pull_contract, he, map_smul, he, map_smul]
  change -(e.symm (pull c n x)) (pull c n y) = (r c : ℂ) * -e.symm x y
  rw [← LinearMap.dualMap_apply, h, LinearMap.smul_apply, smul_eq_mul, mul_neg]

lemma pull_pfaffian (c : Cover) (k : ℕ) (u : Fin (2*k) → Forms n) :
    pfaffian (dualE (nondegenerate c n)) k (pull c n ∘ u) =
      (r c : ℂ)^k * pfaffian (dualE (nondegenerate c n)) k u := by
  induction k with
  | zero => simp [pfaffian]
  | succ k ih =>
    rw [pfaffian, pfaffian, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hv : i.removeNth (Fin.tail (pull c n ∘ u)) =
        pull c n ∘ i.removeNth (Fin.tail u) := rfl
    rw [hv, ih, Function.comp_apply, show Fin.tail (pull c n ∘ u) i =
      pull c n (Fin.tail u i) from rfl, pull_dualE, pow_succ _ k]
    ring

/-- Equation (2) evaluated against d one-forms. -/
def ordered (c : Cover) (x : Middle n) (u : Fin (2*n) → Forms n) : ℂ :=
  ((2*n).factorial : ℂ) * test x (pull c n ∘ u)

/-- The two geometric inputs to the calculation. For the first, singleton
terms have disappeared. Each matching has d!/n! coordinate assignments,
projection degree n! m^n and curve pairing rE. For the second, a deck
translation in *each* coordinate acts by the same character. Since the label
advances by one, the test transforms by the inverse of the Fourier weight. The tests
in this structure refer only to intersection numbers, with no assumption
about membership in a subspace of middle cohomology. -/
structure LiftTests (c : Cover) (z : Fin (m c) → Middle n) : Prop where
  total : ∀ u, ordered c (∑ j, z j) u =
    ((2*n).factorial / (n.factorial : ℂ)) * (n.factorial * (m c : ℂ)^n) *
      ((r c : ℂ)^n * pfaffian (dualE (nondegenerate c n)) n u)
  character : ∀ l : Fin (m c), l.val ≠ 0 →
    ∀ (u : Fin (2*n) → Forms n) (i : Fin (2*n)),
      ordered c (fourier c z l) (Function.update u i (σStar c n (u i))) =
        (ζ c ^ l.val)⁻¹ * ordered c (fourier c z l) u

lemma pull_frame (c : Cover) (u : Fin (2*n) → Forms n) :
    ∃ v, pull c n ∘ v = u := by
  choose v hv using fun i => (pull_bijective c n).2 (u i)
  exact ⟨v, funext hv⟩

theorem LiftTests.sum_eq {c : Cover} {z : Fin (m c) → Middle n} (h : LiftTests c z) :
    ∑ j, z j = ((m c : ℂ)^n / (χ c n : ℂ)) • A c n := by
  apply test_ext
  intro u
  obtain ⟨v, rfl⟩ := pull_frame c u
  have hd : ((2*n).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hc := χ_ne c n
  apply mul_left_cancel₀ hd
  rw [← ordered, h.total, test_apply, Submodule.coe_smul, smul_mul_assoc, map_smul, smul_eq_mul]
  rw [← test_apply, test_A, pull_pfaffian]
  field_simp

lemma pull_update (c : Cover) (v : Fin (2*n) → Forms n) (i : Fin (2*n)) :
    pull c n ∘ Function.update v i (σStar c n (v i)) =
      Function.update (pull c n ∘ v) i (σStar c n ((pull c n ∘ v) i)) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [pull]
  · simp [Function.update_of_ne hj]

theorem LiftTests.character_test {c : Cover} {z : Fin (m c) → Middle n} (h : LiftTests c z)
    (l : Fin (m c)) (hl : l.val ≠ 0) : CharacterTest c (ζ c ^ l.val)⁻¹ (fourier c z l) := by
  intro u i
  obtain ⟨v, rfl⟩ := pull_frame c u
  have hh := h.character l hl v i
  rw [ordered, ordered, pull_update, mul_left_comm (ζ c ^ l.val)⁻¹] at hh
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) : ((2*n).factorial : ℂ) ≠ 0) hh

def meanCoeff (c : Cover) (n : ℕ) : ℂ := (m c : ℂ)^(n-1) / (χ c n : ℂ)

theorem mean_coeff (c : Cover) (hn : 0 < n) :
    (m c : ℂ)⁻¹ * ((m c : ℂ)^n / (χ c n : ℂ)) = meanCoeff c n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [meanCoeff, Nat.succ_sub_one, pow_succ', ← mul_div_assoc, inv_mul_cancel_left₀ (m_ne c)]

/-- Proposition 3.1 for an ordered lift decomposition. The class of each
sheet is recovered modulo the complex Weil plane by Fourier inversion. -/
theorem prop_3_1_lift {c : Cover} (hn : 0 < n) (z : Fin (m c) → Middle n)
    (h : LiftTests c z) :
    (∑ j, z j) = ((m c : ℂ)^n / (χ c n : ℂ)) • A c n ∧
    ∀ j, z j - meanCoeff c n • A c n ∈ W c n := by
  refine ⟨h.sum_eq, fun j => ?_⟩
  have hs := fourier_mod c z (W c n) (fun l hl =>
    character_support c _ _ (h.character_test l hl)) j
  rw [h.sum_eq, smul_smul, mean_coeff c hn] at hs
  exact hs

theorem order_two_vanishes (hn : 0 < n) (z : Fin 4 → Middle n) (h : LiftTests quadruple z) :
    fourier quadruple z 2 = 0 := by
  refine character_absent hn (h.character_test 2 (by decide)) ?_ ?_
  · change Complex.I ≠ (Complex.I ^ 2)⁻¹
    rw [Complex.I_sq, inv_neg, inv_one]
    intro he
    have hi := congrArg Complex.im he
    norm_num at hi
  · change conj Complex.I ≠ (Complex.I ^ 2)⁻¹
    rw [Complex.I_sq, inv_neg, inv_one, Complex.conj_I]
    intro he
    have hi := congrArg Complex.im he
    norm_num at hi

/-- Coordinates of the two primitive frequencies are arbitrary. This gives
a concrete family for which the two assertions hold without any hypotheses
on intersection numbers. -/
def sheet (c : Cover) (n : ℕ) (s t : ℂ) (j : Fin (m c)) : Middle n :=
  meanCoeff c n • A c n + ((conj (ζ c) ^ j.val * s) • w c n +
    (ζ c ^ j.val * t) • wBar c n)

theorem prop_3_1_fourier (c : Cover) (hn : 0 < n) (s t : ℂ) :
    (∑ j, sheet c n s t j) = ((m c : ℂ)^n / (χ c n : ℂ)) • A c n ∧
    ∀ j, sheet c n s t j - meanCoeff c n • A c n ∈ W c n := by
  have hz : ∑ j : Fin (m c), ζ c ^ j.val = 0 := by
    rw [Fin.sum_univ_eq_sum_range]
    exact (ζ_primitive c).geom_sum_eq_zero (by cases c <;> decide)
  have hb : ∑ j : Fin (m c), conj (ζ c) ^ j.val = 0 := by
    simpa only [map_sum, map_pow, map_zero] using congrArg (conj : ℂ →+* ℂ) hz
  constructor
  · simp only [sheet, Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_mul,
      hz, hb, zero_mul, zero_smul, add_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul, ← mean_coeff c hn,
      mul_inv_cancel_left₀ (m_ne c)]
  · intro j
    rw [sheet, add_sub_cancel_left]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))


lemma test_smul (x : Middle n) (s : ℂ) (u : Fin (2*n) → Forms n) :
    test (s • x) u = s * test x u := by
  rw [test_apply, Submodule.coe_smul, smul_mul_assoc, map_smul, smul_eq_mul, test_apply]

lemma test_add (x y : Middle n) (u : Fin (2*n) → Forms n) :
    test (x + y) u = test x u + test y u := by
  simp only [test_apply, Submodule.coe_add, add_mul, map_add]

lemma CharacterTest.add {c : Cover} {ξ : ℂ} {x y : Middle n}
    (hx : CharacterTest c ξ x) (hy : CharacterTest c ξ y) : CharacterTest c ξ (x+y) := by
  intro u i
  rw [test_add, hx, hy, test_add, mul_add]

def series (c : Cover) (v : ℂ) : ℂ := ∑ j : Fin (m c), v^j.val

lemma series_zero (c : Cover) (v : ℂ) (hv : v^m c = 1) (hne : v ≠ 1) :
    series c v = 0 := by
  unfold series
  rw [Fin.sum_univ_eq_sum_range]
  apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
  rw [geom_sum_mul, hv, sub_self, zero_mul]

lemma weighted_character (c : Cover) (a b s : ℂ) (ha : a^m c = 1) (hb : b^m c = 1)
    (x : Middle n) (h : CharacterTest c b x) :
    CharacterTest c a⁻¹ ((series c (a*b) * s) • x) := by
  by_cases he : a * b = 1
  · rw [inv_eq_of_mul_eq_one_right he]
    intro u i
    rw [test_smul, h, test_smul, mul_left_comm]
  · rw [series_zero c _ (by rw [mul_pow, ha, hb, one_mul]) he]
    intro u i
    simp [test_apply]

theorem sheet_character (c : Cover) (n : ℕ) (s t : ℂ) (l : Fin (m c)) (hl : l.val ≠ 0) :
    CharacterTest c (ζ c ^ l.val)⁻¹ (fourier c (sheet c n s t) l) := by
  let a := ζ c ^ l.val
  have ha : a^m c = 1 := by
    unfold a
    rw [pow_right_comm, (ζ_primitive c).pow_eq_one, one_pow]
  have hb : conj (ζ c)^m c = 1 := by rw [← map_pow, (ζ_primitive c).pow_eq_one, map_one]
  have hp := ζ_bar_poly c
  have h0 := series_zero c a ha ((ζ_primitive c).pow_ne_one_of_pos_of_lt hl l.isLt)
  have he : fourier c (sheet c n s t) l =
      (series c (a * conj (ζ c)) * s) • w c n + (series c (a * ζ c) * t) • wBar c n := by
    have hw (j : Fin (m c)) : (ζ c ^ j.val) ^ l.val = a ^ j.val := pow_right_comm _ _ _
    unfold series at h0 ⊢
    simp only [fourier, sheet, hw, smul_add, smul_smul, ← mul_assoc, ← mul_pow,
      Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_mul, h0,
      zero_mul, zero_smul, zero_add]
  rw [he]
  exact (weighted_character c a _ s ha hb _ (detLine_character c _ _ (ζ_diff c).symm
    (ζ_poly c) hp n)).add (weighted_character c a _ t ha (ζ_primitive c).pow_eq_one _
      (detLine_character c _ _ (ζ_diff c) hp (ζ_poly c) n))

/-- Realize the ordered tests for every pair of primitive Fourier coefficients.
This is an algebraic construction, independent of the existence of geometric cycles. -/
theorem sheet_lift_tests (c : Cover) (hn : 0 < n) (s t : ℂ) :
    LiftTests c (sheet c n s t) := by
  constructor
  · intro u
    rw [(prop_3_1_fourier c hn s t).1, ordered, test_smul, test_A, pull_pfaffian]
    have h1 := χ_ne c n
    have h2 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  · intro l hl u i
    rw [ordered, ordered, pull_update, sheet_character c n s t l hl, mul_left_comm]

theorem triple_coefficients (hn : 0 < n) :
    (m triple : ℂ)^n / (χ triple n : ℂ) = 1 ∧ meanCoeff triple n = 1/3 := by
  have h : (m triple : ℂ)^n / (χ triple n : ℂ) = 1 := by simp [m]
  exact ⟨h, by rw [← mean_coeff triple hn, h]; norm_num [m]⟩

theorem quadruple_coefficients (n : ℕ) :
    (m quadruple : ℂ)^n / (χ quadruple n : ℂ) = 4^n ∧ meanCoeff quadruple n = 4^(n-1) := by
  simp [meanCoeff, m]

/-- Algebraic part of Lemma 2.1. The standard integral basis consists of the
aPair and bPair coordinates of each handle, in that order. -/
theorem lemma_2_1_symplectic_blocks (c : Cover) (hn : 0 < n) :
    finrank ℤ (Lattice n) = 4*n ∧
    (∀ i : Fin n, σ c n (aPair i 0) = aPair i 1 ∧ σ c n (bPair i 0) = bPair i 1) ∧
    (∀ i j : Fin n, ∀ s t,
      E c (aPair i s) (aPair j t) = 0 ∧ E c (bPair i s) (bPair j t) = 0 ∧
      E c (aPair i s) (bPair j t) = if i = j then M c s t else 0) ∧
    (∀ u : Lattice n, σ c n (σ c n u) + traceCoeff c • σ c n u + u = 0) ∧
    (σ c n ^ m c = 1 ∧ ∀ k : ℕ, 0 < k → k < m c → σ c n ^ k ≠ 1) ∧
    (∀ u v : Lattice n, E c (σ c n u) (σ c n v) = E c u v) ∧
    (∀ u : Lattice n, E c u u = 0) ∧
    (∀ u : Lattice n, (∀ v, E c u v = 0) → u = 0) ∧
    (∀ u v : Lattice n, ev v (contract (θ c n) (ev u)) = (E c u v : ℂ)) ∧
    integrate n (divided (θ c n) (2*n)) = (χ c n : ℂ) ∧
    χ c n = (if c = triple then 3^n else 1) ∧
    (w c n ∈ eigenWedge c (ζ c) n ∧ wBar c n ∈ eigenWedge c (ζ c)⁻¹ n) ∧
    finrank ℂ (W c n) = 2 ∧
    integrate n ((w c n : Coh n) * wBar c n) = (-1 : ℂ)^n * (m c : ℂ)^n := by
  exact ⟨lattice_rank n, σ_basis c, basis_pairings c, σ_polynomial c, σ_order c hn,
    σ_preserves c, fun u => (E_alternating c u u).1, E_nondegenerate c, θ_eval c,
    integral_top c n, by cases c <;> simp, weil_eigen c n, weil_plane c hn, integral_weil c n⟩

theorem weil_m3_n2 :
    integrate 2 ((w triple 2 : Coh 2) * wBar triple 2) = 9 := by
  rw [integral_weil]
  norm_num [m]

theorem weil_m3_n3 :
    integrate 3 ((w triple 3 : Coh 3) * wBar triple 3) = -27 := by
  rw [integral_weil]
  norm_num [m]

theorem weil_m3_n4 :
    integrate 4 ((w triple 4 : Coh 4) * wBar triple 4) = 81 := by
  rw [integral_weil]
  norm_num [m]

theorem weil_m4_n2 :
    integrate 2 ((w quadruple 2 : Coh 2) * wBar quadruple 2) = 16 := by
  rw [integral_weil]
  norm_num [m]

theorem weil_m4_n3 :
    integrate 3 ((w quadruple 3 : Coh 3) * wBar quadruple 3) = -64 := by
  rw [integral_weil]
  norm_num [m]

theorem weil_m4_n4 :
    integrate 4 ((w quadruple 4 : Coh 4) * wBar quadruple 4) = 256 := by
  rw [integral_weil]
  norm_num [m]

theorem A_ne_zero (c : Cover) (n : ℕ) : A c n ≠ 0 := by
  intro h
  have hn : (n.factorial : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hz : (n.factorial : ℂ)⁻¹ • (θ c n : Coh n)^n = 0 := congrArg Subtype.val h
  have hpow := (smul_eq_zero.mp hz).resolve_left hn
  have ht := integral_top c n
  rw [divided, two_mul, pow_add, hpow, zero_mul, smul_zero, map_zero] at ht
  exact χ_ne c n ht.symm

/-- A deck orbit alone cannot imply Proposition 3.1. Even the zero class
has a cyclic orbit under the induced action on the middle exterior power. -/
theorem zero_orbit_counterexample (c : Cover) (n : ℕ) :
    (∑ j : Fin (m c), (exteriorPower.map (2*n) (σStar c n) ^ j.val) (0 : Middle n)) ≠
      ((m c : ℂ)^n / (χ c n : ℂ)) • A c n := by
  simp only [map_zero, Finset.sum_const_zero]
  exact Ne.symm (smul_ne_zero (div_ne_zero (pow_ne_zero _ (m_ne c)) (χ_ne c n)) (A_ne_zero c n))


end Proofs.CyclicPryms.CP_A1
