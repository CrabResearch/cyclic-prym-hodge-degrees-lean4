import Proofs.CyclicPryms.CP_A2_IntegralBasisGCD
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Cyclic Pryms — homology and pushforward (Paper E, §§2–3 and end of §6)

The marking is obtained by cutting off the n trivial handles. The remaining
capped torus contributes two fixed generators. Its norm is injective.
We compute the kernel, intersection and adjoints over ℤ in this marking.

The geometric comparison maps below have separate input types. In particular,
no comparison is inferred just from a cyclic action on a list of classes.
Labels on the ordered lifts advance by +1. The transform uses positive
exponents, so its test character is inverse, as in CP-A1.
-/

noncomputable section

open Module HodgeLean.Foundations.Symplectic HodgeLean.Foundations.Lefschetz
open Proofs.CyclicPryms.CP_A1 Proofs.CyclicPryms.CP_A1.Cover
open Proofs.CyclicPryms.CP_A2
open scoped ComplexConjugate

namespace Proofs.CyclicPryms.CP_G1

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

variable {n k : ℕ}

/-! ## Integral homology of the capped pieces -/

abbrev Copies (c : Cover) := Fin (m c) → ℤ
abbrev Jac (c : Cover) (n : ℕ) :=
  (ℤ × ℤ) × (Fin n → Copies c) × (Fin n → Copies c)

def shift : (c : Cover) → Copies c → Copies c
  | triple, u => ![u 2, u 0, u 1]
  | quadruple, u => ![u 3, u 0, u 1, u 2]

def deck (c : Cover) (u : Jac c n) : Jac c n :=
  (u.1, shift c ∘ u.2.1, shift c ∘ u.2.2)

def normZero (c : Cover) (u : Jac c n) : Prop :=
  u.1 = 0 ∧ (∀ i, normKernel c (u.2.1 i)) ∧ ∀ i, normKernel c (u.2.2 i)

def liftSide (c : Cover) (v : Half n → ℤ) (i : Fin n) : Copies c :=
  differences c (v (.inl i)) (v (.inr i))

def incl (c : Cover) (n : ℕ) : Lattice n →ₗ[ℤ] Jac c n where
  toFun v := (0, liftSide c (v ∘ Sum.inl), liftSide c (v ∘ Sum.inr))
  map_add' v w := by
    refine Prod.ext (by simp) (Prod.ext ?_ ?_) <;> funext i j <;> cases c <;>
      simp only [m] at j <;> fin_cases j <;>
      simp [liftSide, differences] <;> ring
  map_smul' a v := by
    refine Prod.ext (by simp) (Prod.ext ?_ ?_) <;> funext i j <;> cases c <;>
      simp only [m] at j <;> fin_cases j <;>
      simp [liftSide, differences] <;> ring

def readPair : (c : Cover) → Copies c → ℤ × ℤ
  | triple, u => (u 0, -u 2)
  | quadruple, u => (u 0, u 1)

def assemble (s : Fin n → ℤ × ℤ) : Half n → ℤ :=
  Sum.elim (fun i => (s i).1) (fun i => (s i).2)

def readJac (c : Cover) (u : Jac c n) : Lattice n :=
  Sum.elim (assemble (readPair c ∘ u.2.1)) (assemble (readPair c ∘ u.2.2))

lemma read_incl (c : Cover) (v : Lattice n) : readJac c (incl c n v) = v := by
  funext i
  rcases i with (i|i)|(i|i) <;> cases c <;>
    simp [readJac, assemble, readPair, incl, liftSide, differences]

lemma recoverSide (c : Cover) (u : Copies c) (h : normKernel c u) :
    differences c (readPair c u).1 (readPair c u).2 = u := by
  obtain ⟨⟨a,b⟩,rfl,_⟩ := (differences_basis c u).mp h
  cases c <;> simp [readPair,differences]

theorem kernel_basis (c : Cover) (u : Jac c n) :
    normZero c u ↔ ∃! v : Lattice n, incl c n v = u := by
  constructor
  · rintro ⟨ht,ha,hb⟩
    refine ⟨readJac c u, Prod.ext ht.symm (Prod.ext ?_ ?_), ?_⟩
    · exact funext fun i => recoverSide c _ (ha i)
    · exact funext fun i => recoverSide c _ (hb i)
    · rintro v rfl
      exact (read_incl c v).symm
  · rintro ⟨v,rfl,_⟩
    refine ⟨rfl, fun i => ?_, fun i => ?_⟩ <;> cases c <;>
      simp [incl,liftSide,normKernel,differences]

/-- Coordinates of (1−σ)a′ or (1−σ²)a′ on an arbitrary sheet vector. -/
def projectPair : (c : Cover) → Copies c → ℤ × ℤ
  | triple, u => (u 0 - u 2, u 1 - u 2)
  | quadruple, u => (u 0 - u 2, u 1 - u 3)

def prymQ (c : Cover) (n : ℕ) : Jac c n →ₗ[ℤ] Lattice n where
  toFun u := Sum.elim (assemble (projectPair c ∘ u.2.1)) (assemble (projectPair c ∘ u.2.2))
  map_add' u v := by
    funext i
    rcases i with (i|i)|(i|i) <;> cases c <;> simp [assemble,projectPair] <;> ring
  map_smul' a u := by
    funext i
    rcases i with (i|i)|(i|i) <;> cases c <;> simp [assemble,projectPair] <;> ring

def bMap (c : Cover) (u : Jac c n) : Jac c n :=
  if c = triple then u else u + deck c u

lemma incl_deck (c : Cover) (v : Lattice n) :
    incl c n (σ c n v) = deck c (incl c n v) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> funext i j <;> cases c <;>
    simp only [m] at j <;> fin_cases j <;>
    simp [incl, liftSide, deck, differences, shift, σ, rotate, traceCoeff]

theorem jq (c : Cover) (u : Jac c n) :
    incl c n (prymQ c n u) =
      (if c = triple then u - deck c u else u - deck c (deck c u)) ∧
    incl c n (prymQ c n u) = bMap c u - deck c (bMap c u) := by
  constructor <;> cases c <;>
    refine Prod.ext (by simp [incl,deck,bMap]) (Prod.ext ?_ ?_) <;> funext i j <;>
    simp only [m] at j <;> fin_cases j <;>
    simp [incl,liftSide,prymQ,assemble,projectPair,differences,bMap,deck,shift,Matrix.vecHead,Matrix.vecTail] <;> ring

def jacForm (c : Cover) (u v : Jac c n) : ℤ :=
  u.1.1 * v.1.2 - v.1.1 * u.1.2 + ∑ i,
    ((∑ j, u.2.1 i j * v.2.2 i j) - ∑ j, v.2.1 i j * u.2.2 i j)

theorem restrict_theta (c : Cover) (u v : Lattice n) :
    jacForm c (incl c n u) (incl c n v) = (if c = triple then 1 else 2) * E c u v := by
  simp only [jacForm, incl, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_zero, Prod.snd_zero,
    zero_mul, sub_self, zero_add, liftSide, Function.comp_apply, differences_dot, E,
    Finset.mul_sum, block, mul_sub]

def invDeck (c : Cover) (v : Lattice n) : Lattice n := -σ c n v - traceCoeff c • v

lemma rosati (c : Cover) (u v : Lattice n) :
    σ c n (invDeck c v) = v ∧ invDeck c (σ c n v) = v ∧
    E c (σ c n u) v = E c u (invDeck c v) := by
  have h : σ c n (invDeck c v) = v := by
    rw [invDeck, map_sub, map_neg, map_smul, sub_eq_add_neg, ← neg_add, neg_eq_iff_add_eq_zero]
    exact σ_polynomial c v
  exact ⟨h, by simpa only [invDeck,map_sub,map_neg,map_smul] using h,
    by simpa only [h] using σ_preserves c u (invDeck c v)⟩

def adjointQ (c : Cover) (v : Lattice n) : Jac c n :=
  incl c n (if c = triple then v - invDeck c v else v)

theorem adjunction (c : Cover) (u : Jac c n) (v : Lattice n) :
    jacForm c u (adjointQ c v) = E c (prymQ c n u) v := by
  simp only [jacForm, adjointQ, incl, LinearMap.coe_mk, AddHom.coe_mk,
    Prod.fst_zero, Prod.snd_zero, mul_zero, zero_mul, sub_self, zero_add, E]
  apply Finset.sum_congr rfl
  intro i _
  cases c
  · erw [Fin.sum_univ_three,Fin.sum_univ_three]
    simp [liftSide,differences,invDeck,σ,rotate,traceCoeff,block,cross,p,q,
      prymQ,assemble,projectPair]
    ring
  · erw [Fin.sum_univ_four,Fin.sum_univ_four]
    simp [liftSide,differences,block,cross,p,q,traceCoeff,prymQ,assemble,projectPair]
    ring

theorem qq_adjoint (c : Cover) (v : Lattice n) :
    prymQ c n (adjointQ c v) = r c • v := by
  funext i
  rcases i with (i|i)|(i|i) <;> cases c <;>
    simp [adjointQ,invDeck,prymQ,assemble,projectPair,incl,liftSide,differences,
      σ,rotate,traceCoeff,r] <;> ring

/-! ## The polarization on exterior forms -/

local notation "ι" => ExteriorAlgebra.ι ℂ

lemma map_one_form (f : Module.End ℂ (Forms n)) (x : Forms n) :
    ExteriorAlgebra.map f (ι x) = ι (f x) := by simp [ExteriorAlgebra.map]; rfl

theorem lambda_theta (c : Cover) (n : ℕ) :
    ExteriorAlgebra.map (pull c n) (θ c n : Coh n) = (r c : ℂ) • (θ c n : Coh n) := by
  rw [theta_blocks, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_add, map_mul, map_one_form, map_smul, pull, LinearMap.sub_apply,
    LinearMap.id_apply, σStar, xa, ya, xb, yb, Basis.constr_basis, map_sub]
  cases c <;> norm_num [r,p,q,traceCoeff,add_mul,mul_add,sub_mul,mul_sub,
    mul_smul_comm,smul_mul_assoc] <;> module

theorem lambda_divided (c : Cover) (n k : ℕ) :
    ExteriorAlgebra.map (pull c n) (divided (θ c n) k) =
      (r c : ℂ)^k • divided (θ c n) k := by
  rw [divided, map_smul, map_pow, lambda_theta, smul_pow, smul_comm]

lemma primitive_quad (z : ℂ) (hz : z^2+1 = 0) (n : ℕ) :
    (θ quadruple n : Coh n) * (detLine z n : Coh n) = 0 := by
  rw [theta_blocks,Finset.sum_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  let a := xa i + z • ya i
  let b := xb i + z • yb i
  have ha : ι a * (detLine z n : Coh n) = 0 := by
    have h := annihilate z ((reindexHalf n).symm (.inl i))
    have hi : interleaveIdx n ((reindexHalf n).symm (.inl i)) = .inl i :=
      (reindexHalf _).apply_symm_apply _
    simpa only [factors,interleave,Function.comp_apply,hi,Sum.elim_inl] using h
  have hb : ι b * (detLine z n : Coh n) = 0 := by
    have h := annihilate z ((reindexHalf n).symm (.inr i))
    have hi : interleaveIdx n ((reindexHalf n).symm (.inr i)) = .inr i :=
      (reindexHalf _).apply_symm_apply _
    simpa only [factors,interleave,Function.comp_apply,hi,Sum.elim_inr] using h
  have he : ι (xa i) * ι (xb i) + ι (ya i) * ι (yb i) =
      ι a * ι (xb i) - z • (ι (ya i) * ι b) := by
    simp only [a,b,map_add,map_smul,add_mul,mul_add,mul_smul_comm,smul_mul_assoc,
      smul_add,smul_smul,← sq,show z^2 = -1 by linear_combination hz]
    module
  norm_num only [p,q,traceCoeff,Int.cast_add,Int.cast_one,Int.cast_zero,Int.cast_neg,
    add_zero,neg_zero,zero_smul,one_smul,zero_add]
  rw [he,sub_mul,ι_mul_ι_swap (xb i) a,neg_mul,mul_assoc,ha,smul_mul_assoc,mul_assoc,hb]
  simp

theorem theta_weil (c : Cover) (n : ℕ) :
    (θ c n : Coh n) * w c n = 0 ∧ (θ c n : Coh n) * wBar c n = 0 := by
  cases c
  · exact ⟨theta_det _ triple_root n, theta_det _ bar_root n⟩
  · exact ⟨primitive_quad _ (by simp [ζ,Complex.I_sq]) n,
      primitive_quad _ (by simp [ζ,Complex.I_sq]) n⟩

/-- The Abel–Jacobi comparison in degree one. If the form pulled to JC is
the contraction with an integral a, evaluation of the cup against a second
pullback is minus its period on a. The sign agrees with CP-A1.dualE. -/
structure AbelComparison (c : Cover) (n : ℕ) where
  cup : Forms n →ₗ[ℂ] Dual ℂ (Forms n)
  periods : ∀ (x : Forms n) (a : Jac c n),
    (∀ v, ev (prymQ c n v) x = -(jacForm c v a : ℂ)) →
    cup x = -ev (prymQ c n a)

lemma ev_scale (u : Lattice n) (a : ℤ) : ev (a • u) = (a : ℂ) • ev u := by
  apply (basis n).ext
  intro i
  simp

theorem curve_pairing {c : Cover} (f : AbelComparison c n) (x y : Forms n) :
    f.cup x y = (r c : ℂ) * dualE (nondegenerate c n) x y := by
  let e := LinearEquiv.ofBijective (contract (θ c n)) (nondegenerate c n)
  have he : f.cup.comp (contract (θ c n)) =
      -(r c : ℂ) • (LinearMap.id : Module.End ℂ (Dual ℂ (Forms n))) := by
    apply (basis n).dualBasis.ext
    intro i
    rw [← ev_single, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
      f.periods _ (adjointQ c (Pi.single i 1)) (fun v => by
        rw [θ_eval, adjunction, (E_alternating c _ _).2, Int.cast_neg]),
      qq_adjoint,ev_scale,neg_smul]
  have h := LinearMap.congr_fun he (e.symm x)
  change f.cup (e (e.symm x)) = -(r c : ℂ) • e.symm x at h
  rw [e.apply_symm_apply] at h
  change f.cup x y = (r c : ℂ) * -(e.symm x y)
  rw [h, LinearMap.smul_apply, smul_eq_mul, neg_mul, mul_neg]

abbrev Handle (c : Cover) (n : ℕ) := Option (Fin n × Fin (m c))

/-! ## The dual Jacobian pairing in marked coordinates -/

/-- Basis handles of JC, including the torus summand. -/
def jacA (c : Cover) (n : ℕ) : Handle c n → Jac c n
  | none => ((1,0),0,0)
  | some (i,j) => (0,Pi.single i (Pi.single j 1),0)

def jacB (c : Cover) (n : ℕ) : Handle c n → Jac c n
  | none => ((0,1),0,0)
  | some (i,j) => (0,0,Pi.single i (Pi.single j 1))

lemma jac_reconstruct {c : Cover} (a : Jac c n) :
    (∑ h : Handle c n, (jacForm c (jacA c n h) a • jacB c n h -
      jacForm c (jacB c n h) a • jacA c n h)) = a := by
  have ha (i : Fin n) (j : Fin (m c)) : jacForm c (jacA c n (some (i,j))) a = a.2.2 i j := by
    simp [jacForm,jacA,Pi.single_apply,ite_apply]
  have hb (i : Fin n) (j : Fin (m c)) : jacForm c (jacB c n (some (i,j))) a = -a.2.1 i j := by
    simp [jacForm,jacB,Pi.single_apply,ite_apply]
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp only [ha,hb]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
    simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sum,Prod.snd_sum]
  · simp [jacA,jacB,jacForm]
  · simp [jacA,jacB,jacForm]
  · funext i j
    simp [jacA,jacB,Finset.sum_apply,Pi.single_apply]
  · funext i j
    simp [jacA,jacB,Finset.sum_apply,Pi.single_apply]

def qPeriod (c : Cover) (n : ℕ) (a : Jac c n) : Dual ℂ (Forms n) := ev (prymQ c n a)

/-- Pull both entries back by q before taking the standard symplectic
cup on the curve. -/
def markedCup (c : Cover) (n : ℕ) : Forms n →ₗ[ℂ] Dual ℂ (Forms n) :=
  ∑ h : Handle c n, ((qPeriod c n (jacA c n h)).smulRight (qPeriod c n (jacB c n h)) -
    (qPeriod c n (jacB c n h)).smulRight (qPeriod c n (jacA c n h)))

def periodMap (c : Cover) (n : ℕ) : Jac c n →ₗ[ℤ] Dual ℂ (Forms n) where
  toFun := qPeriod c n
  map_add' a b := by
    apply (basis n).ext
    intro i
    simp [qPeriod]
  map_smul' t a := by
    rw [qPeriod,map_smul,ev_scale,Int.cast_smul_eq_zsmul]
    rfl

def markedAbel (c : Cover) (n : ℕ) : AbelComparison c n where
  cup := markedCup c n
  periods x a h := by
    have e := congrArg (periodMap c n) (jac_reconstruct a)
    rw [map_sum] at e
    simp only [map_sub,map_smul,← Int.cast_smul_eq_zsmul ℂ] at e
    change markedCup c n x = -(periodMap c n a)
    rw [← e,← Finset.sum_neg_distrib,markedCup,LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [LinearMap.sub_apply, LinearMap.smulRight_apply,qPeriod,h,periodMap,
      LinearMap.coe_mk,AddHom.coe_mk]
    module

theorem marked_cup_eq (c : Cover) (x y : Forms n) :
    markedCup c n x y = (r c : ℂ) * dualE (nondegenerate c n) x y :=
  curve_pairing (markedAbel c n) x y

/-- Transfer after the norm, for C/X or for the intermediate double
quotient. On the capped torus this is multiplication by 3 or 2. -/
def normTrace (c : Cover) (v : Jac c n) : Jac c n :=
  if c = triple then v + deck c v + deck c (deck c v) else v + deck c (deck c v)

theorem norm_trace_kernel (c : Cover) (v : Jac c n) :
    normTrace c v = 0 ↔ normZero c v := by
  constructor
  · intro h
    have hx := congrArg (fun a : Jac c n => a.1.1) h
    have hy := congrArg (fun a : Jac c n => a.1.2) h
    refine ⟨Prod.ext ?_ ?_,fun i => ?_,fun i => ?_⟩
    · cases c <;> simp [normTrace,deck] at hx ⊢ <;> omega
    · cases c <;> simp [normTrace,deck] at hy ⊢ <;> omega
    · have he := congrArg (fun a : Jac c n => a.2.1 i) h
      cases c
      · have h₀ := congrFun he 0
        change v.2.1 i 0 + v.2.1 i 2 + v.2.1 i 1 = 0 at h₀
        rw [normKernel]
        omega
      · exact ⟨congrFun he 0,congrFun he 1⟩
    · have he := congrArg (fun a : Jac c n => a.2.2 i) h
      cases c
      · have h₀ := congrFun he 0
        change v.2.2 i 0 + v.2.2 i 2 + v.2.2 i 1 = 0 at h₀
        rw [normKernel]
        omega
      · exact ⟨congrFun he 0,congrFun he 1⟩
  · rintro ⟨ht,ha,hb⟩
    refine Prod.ext (by cases c <;> simp [normTrace,deck,ht]) (Prod.ext ?_ ?_)
    · funext i j
      have h := ha i
      cases c <;> simp only [m] at j <;> fin_cases j <;>
        simp [normTrace,deck,shift,normKernel,Matrix.vecHead,Matrix.vecTail] at h ⊢ <;> omega
    · funext i j
      have h := hb i
      cases c <;> simp only [m] at j <;> fin_cases j <;>
        simp [normTrace,deck,shift,normKernel,Matrix.vecHead,Matrix.vecTail] at h ⊢ <;> omega

/-- External surface topology: cutting off the trivial handles identifies
integral homology, deck action and intersection with the capped pieces.
Transfer is injective downstairs. The Prym kernel is not part of this input. -/
structure SurfaceMark (c : Cover) (n : ℕ) (H N : Type*) [AddCommGroup H] [AddCommGroup N] where
  mark : H ≃ₗ[ℤ] Jac c n
  generator : Module.End ℤ H
  norm : H →ₗ[ℤ] N
  transfer : N →ₗ[ℤ] H
  injective : Function.Injective transfer
  intersection : H → H → ℤ
  trace : ∀ x, mark (transfer (norm x)) = normTrace c (mark x)
  equivariant : ∀ x, mark (generator x) = deck c (mark x)
  symplectic : ∀ x y, intersection x y = jacForm c (mark x) (mark y)

theorem marked_kernel {H N : Type*} [AddCommGroup H] [AddCommGroup N] {c : Cover}
    (s : SurfaceMark c n H N) :
    ∃ j : Lattice n →ₗ[ℤ] H, Function.Injective j ∧ LinearMap.range j = LinearMap.ker s.norm ∧
      (∀ v, s.generator (j v) = j (σ c n v)) ∧
      ∀ u v, s.intersection (j u) (j v) = (if c = triple then 1 else 2) * E c u v := by
  let j := s.mark.symm.toLinearMap.comp (incl c n)
  have hj (v) : s.mark (j v) = incl c n v := s.mark.apply_symm_apply _
  refine ⟨j,fun x y h => ?_,?_,fun v => ?_,fun u v => ?_⟩
  · simpa only [hj,read_incl] using congrArg (fun a => readJac c (s.mark a)) h
  · ext x
    have eq : s.norm x = 0 ↔ normTrace c (s.mark x) = 0 := by
      rw [← s.trace, map_eq_zero_iff _ s.mark.injective, map_eq_zero_iff _ s.injective]
    rw [LinearMap.mem_ker,eq,norm_trace_kernel,kernel_basis]
    constructor
    · rintro ⟨v,rfl⟩
      rw [hj]
      exact ⟨v,rfl,fun w hw => by simpa only [read_incl] using congrArg (readJac c) hw⟩
    · rintro ⟨v,hv,_⟩
      exact ⟨v,s.mark.injective ((hj v).trans hv)⟩
  · apply s.mark.injective
    rw [s.equivariant,hj,hj,incl_deck]
  · rw [s.symplectic,hj,hj,restrict_theta]

/-! ## The primitive characters and Hodge bidegree -/

lemma eig_eq_span (c : Cover) (a b : ℂ) (hab : a ≠ b)
    (ha : a^2 + (traceCoeff c : ℂ)*a+1 = 0)
    (hb : b^2 + (traceCoeff c : ℂ)*b+1 = 0) (n : ℕ) :
    LinearIndependent ℂ (factors a n) ∧
    Submodule.span ℂ (Set.range (factors a n)) = eig c a n := by
  obtain ⟨e,he,hf⟩ := two_frames a b hab n
  have hli : LinearIndependent ℂ (factors a n) := by
    rw [show factors a n = e ∘ Sum.inl from (funext he).symm]
    exact e.linearIndependent.comp _ Sum.inl_injective
  let S := Submodule.span ℂ (Set.range (factors a n))
  let P := σStar c n - b • LinearMap.id
  have ha' (x : Forms n) (hx : x ∈ eig c a n) : P x = (a-b) • x := by
    rw [eig,LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero,LinearMap.smul_apply,
      LinearMap.id_apply] at hx
    rw [sub_smul,← hx]
    rfl
  have hr : LinearMap.range P ≤ S := by
    rw [LinearMap.range_le_iff_comap,eq_top_iff,← e.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨(i|i),rfl⟩
    · rw [SetLike.mem_coe,Submodule.mem_comap,he,ha' _ (factor_eigen c a ha i)]
      exact S.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
    · rw [SetLike.mem_coe,Submodule.mem_comap,hf]
      have h : P (factors b n i) = 0 := factor_eigen c b hb i
      rw [h]
      exact S.zero_mem
  refine ⟨hli,le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact factor_eigen c a ha i
  · intro x hx
    have h : P x ∈ S := hr ⟨x,rfl⟩
    rw [ha' x hx] at h
    simpa only [inv_smul_smul₀ (sub_ne_zero.mpr hab)] using S.smul_mem (a-b)⁻¹ h

/-- The Hodge (n,n) summand in the marked exterior model, generated by
interleaving n holomorphic and n antiholomorphic one-forms. -/
def diagonalType (U V : Submodule ℂ (Forms n)) : Submodule ℂ (Middle n) :=
  Submodule.span ℂ {x | ∃ a b : Fin n → Forms n,
    (∀ i, a i ∈ U) ∧ (∀ i, b i ∈ V) ∧ x = exteriorPower.ιMulti ℂ (2*n) (interleave a b)}

/-- Input from the Hodge splitting and Riemann–Roch on X. For a primitive
character, the two halves of the adapted basis have n members each. -/
def Balanced (c : Cover) (z : ℂ) (U V : Submodule ℂ (Forms n)) : Prop :=
  ∃ e : Basis (Fin n ⊕ Fin n) ℂ (eig c z n),
    (∀ i, (e (.inl i) : Forms n) ∈ U) ∧ (∀ i, (e (.inr i) : Forms n) ∈ V)

theorem determinant_type {c : Cover} {z : ℂ} {U V : Submodule ℂ (Forms n)}
    (g : Balanced c z U V) : eigenWedge c z n ≤ diagonalType U V := by
  obtain ⟨e,ha,hb⟩ := g
  let d := interleaveBasis e
  have hr : finrank ℂ (⋀[ℂ]^(2*n) (eig c z n)) = 1 := by
    rw [exteriorPower.finrank_eq,finrank_eq_card_basis d,Fintype.card_fin,Nat.choose_self]
  rintro _ ⟨x,rfl⟩
  obtain ⟨s,rfl⟩ := (finrank_eq_one_iff_of_nonzero' _ (ιMulti_basis_ne_zero d)).mp hr x
  rw [map_smul, exteriorPower.map_apply_ιMulti]
  apply Submodule.smul_mem
  refine Submodule.subset_span ⟨fun i => (e (.inl i) : Forms n),
    fun i => (e (.inr i) : Forms n),ha,hb,?_⟩
  congr 1
  funext i
  simp only [d,coe_interleaveBasis,interleave,Function.comp_apply]
  cases interleaveIdx n i <;> rfl

theorem weil_type (c : Cover) (U V : Submodule ℂ (Forms n))
    (g : Balanced c (ζ c) U V) (h : Balanced c (conj (ζ c)) U V) :
    W c n ≤ diagonalType U V := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact determinant_type g (detLine_eigen c _ (ζ_poly c) n)
  · exact determinant_type h (detLine_eigen c _ (ζ_bar_poly c) n)

abbrev JacForms (c : Cover) (n : ℕ) := (Handle c n ⊕ Handle c n) → ℂ
abbrev JacCoh (c : Cover) (n : ℕ) := ExteriorAlgebra ℂ (JacForms c n)

def jacTheta (c : Cover) (n : ℕ) : ⋀[ℂ]^2 (JacForms c n) :=
  ∑ h : Handle c n, exteriorPower.ιMulti ℂ 2
    ![Pi.basisFun ℂ _ (Sum.inl h),Pi.basisFun ℂ _ (Sum.inr h)]

/-- The columns of the inclusion on a side are the two shifted
differences. The torus column, indexed by none, is zero. -/
def restrictSide (c : Cover) (x y : Fin n → Forms n) : Handle c n → Forms n
  | none => 0
  | some (i,j) => (differences c 1 0 j : ℂ) • x i + (differences c 0 1 j : ℂ) • y i

def inclStar (c : Cover) (n : ℕ) : JacForms c n →ₗ[ℂ] Forms n :=
  (Pi.basisFun ℂ _).constr ℂ
    (Sum.elim (restrictSide c xa ya) (restrictSide c xb yb))

lemma map_jac_ι (c : Cover) (x : JacForms c n) :
    ExteriorAlgebra.map (inclStar c n) (ι x) = ι (inclStar c n x) := by
  simp [ExteriorAlgebra.map]; rfl

theorem incl_theta (c : Cover) (n : ℕ) :
    ExteriorAlgebra.map (inclStar c n) (jacTheta c n : JacCoh c n) =
      (if c = triple then (1 : ℂ) else 2) • (θ c n : Coh n) := by
  rw [jacTheta,Submodule.coe_sum,map_sum,theta_blocks,Finset.smul_sum]
  simp only [coe_ιMulti_two,map_mul,map_jac_ι]
  simp only [inclStar,Basis.constr_basis,
    Sum.elim_inl,Sum.elim_inr,Fintype.sum_option,restrictSide,map_zero,zero_mul,zero_add,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases c
  · erw [Fin.sum_univ_three]
    norm_num [restrictSide,differences,p,q,traceCoeff,add_mul,mul_add,
      mul_smul_comm,smul_mul_assoc]
    module
  · erw [Fin.sum_univ_four]
    norm_num [restrictSide,differences,p,q,traceCoeff]
    module

/-- Section 2 and the isogeny identities preceding Proposition 3.1.
All integral statements use the capped-handle model, including the two
fixed torus cycles in JC. The last assertion compares a marked curve cup. -/
theorem cyclic_cover_prym_polarization (c : Cover) (hn : 2 ≤ n) :
    (∀ u : Jac c n, normTrace c u = 0 ↔ normZero c u) ∧
    (∀ u : Jac c n, normZero c u ↔ ∃! v, incl c n v = u) ∧
    (∀ (H N : Type) [AddCommGroup H] [AddCommGroup N] (s : SurfaceMark c n H N),
      ∃ j : Lattice n →ₗ[ℤ] H, Function.Injective j ∧ LinearMap.range j = LinearMap.ker s.norm ∧
        (∀ v, s.generator (j v) = j (σ c n v)) ∧
        ∀ u v, s.intersection (j u) (j v) = (if c = triple then 1 else 2) * E c u v) ∧
    ExteriorAlgebra.map (inclStar c n) (jacTheta c n : JacCoh c n) =
      (if c = triple then (1 : ℂ) else 2) • (θ c n : Coh n) ∧
    (∀ v, incl c n (σ c n v) = deck c (incl c n v)) ∧
    (∀ u, incl c n (prymQ c n u) =
      (if c = triple then u - deck c u else u - deck c (deck c u)) ∧
      incl c n (prymQ c n u) = bMap c u - deck c (bMap c u)) ∧
    (∀ u v : Lattice n, jacForm c (incl c n u) (incl c n v) =
      (if c = triple then 1 else 2) * E c u v) ∧
    (∀ u v, jacForm c u (adjointQ c v) = E c (prymQ c n u) v) ∧
    (∀ v : Lattice n, prymQ c n (adjointQ c v) = r c • v) ∧
    (∀ u v, E c (σ c n u) v = E c u (invDeck c v)) ∧
    (∀ u v, E c (u - σ c n u) (v - σ c n v) = r c * E c u v) ∧
    Function.Bijective (pull c n) ∧
    ExteriorAlgebra.map (pull c n) (θ c n : Coh n) = (r c : ℂ) • (θ c n : Coh n) ∧
    (∀ k, ExteriorAlgebra.map (pull c n) (divided (θ c n) k) =
      (r c : ℂ)^k • divided (θ c n) k) ∧
    finrank ℤ (Lattice n) = 4*n ∧
    (∀ i : Fin n, σ c n (aPair i 0) = aPair i 1 ∧ σ c n (bPair i 0) = bPair i 1) ∧
    (∀ i j : Fin n, ∀ s t,
      E c (aPair i s) (aPair j t) = 0 ∧ E c (bPair i s) (bPair j t) = 0 ∧
      E c (aPair i s) (bPair j t) = if i = j then M c s t else 0) ∧
    M triple = !![(2 : ℤ), -1; -1, 2] ∧ M quadruple = 1 ∧
    integrate n (divided (θ c n) (2*n)) = (χ c n : ℂ) ∧
    χ c n = (if c = triple then 3^n else 1) ∧
    LinearIndependent ℂ (factors (ζ c) n) ∧
    Submodule.span ℂ (Set.range (factors (ζ c) n)) = eig c (ζ c) n ∧
    (∀ U V : Submodule ℂ (Forms n), Balanced c (ζ c) U V → Balanced c (conj (ζ c)) U V →
      W c n ≤ diagonalType U V) ∧
    (w c n ∈ eigenWedge c (ζ c) n ∧ wBar c n ∈ eigenWedge c (ζ c)⁻¹ n) ∧
    finrank ℚ (WQ c n) = 2 ∧ Submodule.span ℂ (WQ c n : Set (Middle n)) = W c n ∧
    ((θ c n : Coh n) * w c n = 0 ∧ (θ c n : Coh n) * wBar c n = 0) ∧
    integrate n ((w c n : Coh n) * wBar c n) = (-1 : ℂ)^n * (m c : ℂ)^n ∧
    (∀ x y, markedCup c n x y = (r c : ℂ) * dualE (nondegenerate c n) x y) ∧
    ∀ (f : AbelComparison c n) x y,
      f.cup x y = (r c : ℂ) * dualE (nondegenerate c n) x y := by
  obtain ⟨hr,hs,hb,_,_,_,_,_,_,ht,hχ,hw,_,hi⟩ :=
    lemma_2_1_symplectic_blocks c (show 0 < n by omega)
  obtain ⟨hli,hsp⟩ := eig_eq_span c _ _ (ζ_diff c).symm (ζ_poly c) (ζ_bar_poly c) n
  exact ⟨norm_trace_kernel c,kernel_basis c,fun _ _ _ _ => marked_kernel,
    incl_theta c n,incl_deck c,jq c,restrict_theta c,adjunction c,qq_adjoint c,
    fun u v => (rosati c u v).2.2,E_lambda c,pull_bijective c n,lambda_theta c n,
    lambda_divided c n,hr,hs,hb,matrices.1,matrices.2.1,ht,hχ,hli,hsp,weil_type c,hw,
    (rational_plane c hn).1,(rational_plane c hn).2,theta_weil c n,hi,marked_cup_eq c,curve_pairing⟩

/-! ## Ordered products

Match the first remaining factor with position i in its tail, and delete
both. A matching has no ordering of its own pairs to divide out. Assigning
its pairs to curve coordinates therefore uses injections. -/

def Matching : ℕ → Type
  | 0 => Unit
  | k+1 => Fin (2*k+1) × Matching k

instance matchingFintype : ∀ k, Fintype (Matching k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k+1 =>
    letI := matchingFintype k
    inferInstanceAs (Fintype (Fin (2*k+1) × Matching k))

def signedCup {c : Cover} (f : AbelComparison c n) :
    (k : ℕ) → (Fin (2*k) → Forms n) → Matching k → ℂ
  | 0, _, _ => 1
  | k+1, u, a =>
    let b : Fin (2*k+1) × Matching k := a
    (-1 : ℂ)^b.1.val * f.cup (u 0) (Fin.tail u b.1) *
      signedCup f k (b.1.removeNth (Fin.tail u)) b.2

theorem sum_signedCup {c : Cover} (f : AbelComparison c n) (k : ℕ)
    (u : Fin (2*k) → Forms n) :
    ∑ a, signedCup f k u a = (r c : ℂ)^k * pfaffian (dualE (nondegenerate c n)) k u := by
  induction k with
  | zero =>
    change (∑ _ : Unit, (1 : ℂ)) = _
    simp [pfaffian]
  | succ k ih =>
    change (∑ b : Fin (2*k+1) × Matching k,
      (-1 : ℂ)^b.1.val * f.cup (u 0) (Fin.tail u b.1) *
        signedCup f k (b.1.removeNth (Fin.tail u)) b.2) = _
    rw [Fintype.sum_prod_type, pfaffian, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [← Finset.mul_sum,ih,curve_pairing,pow_succ (r c : ℂ) k]
    ring

abbrev Ordering (k : ℕ) := Equiv.Perm (Fin k)
abbrev Assignment (n : ℕ) := Fin n ↪ Fin (2*n)

/-- Once n independent points have been specified, the residual points of
the reduced divisor can be ordered arbitrarily. All lifts except the first
are free when the total sheet label is fixed. -/
abbrev Residual (c : Cover) (n : ℕ) := Ordering n × (Fin (n-1) → Fin (m c))

lemma assignment_count (n : ℕ) :
    (Fintype.card (Assignment n) : ℂ) = (2*n).factorial / (n.factorial : ℂ) := by
  rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
  apply (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))).mpr
  rw [mul_comm,← Nat.cast_mul]
  have h := Nat.factorial_mul_descFactorial (show n ≤ 2*n by omega)
  rw [show 2*n-n = n by omega] at h
  rw [h]

lemma residual_count (c : Cover) (hn : 0 < n) :
    (m c : ℂ) * Fintype.card (Residual c n) = (n.factorial : ℂ) * (m c : ℂ)^n := by
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, mul_left_comm,
    ← pow_succ',Nat.sub_add_cancel hn]

/-- Signed Künneth sum for a full product of k curves. -/
def productTrace {c : Cover} (f : AbelComparison c n) (k : ℕ)
    (u : Fin (2*k) → Forms n) : ℂ :=
  ∑ _ : Ordering k, ∑ a, signedCup f k u a

theorem product_trace {c : Cover} (f : AbelComparison c n) (k : ℕ)
    (u : Fin (2*k) → Forms n) :
    productTrace f k u =
      (k.factorial : ℂ) * ((r c : ℂ)^k * pfaffian (dualE (nondegenerate c n)) k u) := by
  rw [productTrace, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, sum_signedCup]

/-- The paired terms over one sheet. The residual fibre and assignment
spaces are independent, so no factorial has been cancelled here. -/
def pairedTrace {c : Cover} (f : AbelComparison c n)
    (u : Fin (2*n) → Forms n) : ℂ :=
  ∑ _ : Assignment n, ∑ _ : Residual c n, ∑ a, signedCup f n u a

theorem paired_trace {c : Cover} (hn : 0 < n) (f : AbelComparison c n)
    (u : Fin (2*n) → Forms n) :
    (m c : ℂ) * pairedTrace f u =
      ((2*n).factorial / (n.factorial : ℂ)) * (n.factorial * (m c : ℂ)^n) *
        ((r c : ℂ)^n * pfaffian (dualE (nondegenerate c n)) n u) := by
  simp only [pairedTrace, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    sum_signedCup, assignment_count]
  rw [← residual_count c hn]
  ring

/-! ## Deck translations on the individual curve coordinates -/

instance sheetNeZero (c : Cover) : NeZero (m c) := by cases c <;> exact ⟨by decide⟩

abbrev Label (c : Cover) := Fin (m c)
abbrev Frame (n : ℕ) := Fin (2*n) → Forms n

/-- A fixed label on a reduced divisor is exactly one equation on all
the sheet choices. Forgetting the first lift is a bijection. -/
abbrev FixedLabel (c : Cover) (k : ℕ) (j : Label c) :=
  {v : Fin k → Label c // ∑ i, v i = j}

def freeLifts (c : Cover) (k : ℕ) (j : Label c) :
    FixedLabel c (k+1) j ≃ (Fin k → Label c) where
  toFun v := Fin.tail v.val
  invFun w := ⟨Fin.cons (j - ∑ i, w i) w, by simp [Fin.sum_univ_succ]⟩
  left_inv v := by
    apply Subtype.ext
    have hv := v.property
    rw [Fin.sum_univ_succ] at hv
    have he : j - ∑ i, Fin.tail v.val i = v.val 0 := by
      exact sub_eq_iff_eq_add.mpr hv.symm
    change Fin.cons (j - ∑ i, Fin.tail v.val i) (Fin.tail v.val) = v.val
    rw [he,Fin.cons_self_tail]
  right_inv w := by
    funext i
    simp [Fin.tail_def]

theorem fixed_label_degree (c : Cover) (hk : 0 < k) (j : Label c) :
    Fintype.card (FixedLabel c k j) = m c ^ (k-1) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Fintype.card_congr (freeLifts c d j),Fintype.card_fun,Fintype.card_fin,
    Fintype.card_fin,Nat.succ_sub_one]

theorem projection_fibre (c : Cover) (hn : 0 < n) (j : Label c) :
    Nonempty ((Ordering n × FixedLabel c n j) ≃ Residual c n) ∧
    Fintype.card (Ordering n × (Fin n → Label c)) = n.factorial * m c ^ n := by
  constructor
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact ⟨Equiv.prodCongr (Equiv.refl _) (freeLifts c k j)⟩
  · rw [Fintype.card_prod,Fintype.card_perm,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

def SingleAt (a : Fin (2*n) → Fin (2*n)) (i : Fin (2*n)) : Prop :=
  ∀ t, a t = a i → t = i

/-- Assignments not made exclusively of pairs. Triple or higher
occupancy gives zero on a curve and may be discarded in the expansion. -/
abbrev SinglePlacement (n : ℕ) :=
  {a : Fin (2*n) → Fin (2*n) // ∃ i, SingleAt a i}

open scoped Classical

/-- The remaining Künneth integrals before summing over Bⱼ. Translation in
a vacant coordinate fixes the integrand. In a singleton coordinate it
replaces exactly one argument by its pullback. These are local rules,
including for non-bijective placements. -/
structure CoordinateTraces (c : Cover) (n : ℕ) where
  term : SinglePlacement n → Label c → MultilinearMap ℂ (fun _ : Fin (2*n) => Forms n) ℂ
  vacant : ∀ a i, (∀ t, a.val t ≠ i) → ∀ j u, term a (j+1) u = term a j u
  single : ∀ a i, SingleAt a.val i → ∀ j u,
    term a j (Function.update u i (σStar c n (u i))) = term a (j+1) u

variable {c : Cover}

lemma single_sum_zero (T : CoordinateTraces c n) (a : SinglePlacement n) (u : Frame n) :
    ∑ j, T.term a j u = 0 := by
  obtain ⟨i,hi⟩ := a.property
  obtain ⟨x,hx⟩ := (pull_bijective c n).2 (u i)
  let L := fun j => (T.term a j).toLinearMap u i
  have h (j : Label c) : L j (σStar c n x) = L (j+1) x := by
    have e := T.single a i hi j (Function.update u i x)
    rw [Function.update_self, Function.update_idem] at e
    exact e
  have eq (j : Label c) : T.term a j u = L j x - L (j+1) x := by
    rw [← h, ← map_sub]
    change _ = L j (pull c n x)
    rw [hx]
    change _ = T.term a j (Function.update u i (u i))
    rw [Function.update_eq_self]
  simp only [eq,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight (1 : Label c)) (fun j => L j x)).symm

def weight (c : Cover) (l j : Label c) : ℂ := (ζ c ^ j.val)^l.val

lemma root_step (j : Label c) : ζ c ^ (j+1 : Label c).val = ζ c ^ j.val * ζ c := by
  rw [← pow_succ,Fin.val_add_eq_ite,show (1 : Label c).val = 1 by cases c <;> rfl]
  split
  · have hj : j.val + 1 = m c := by omega
    rw [hj,Nat.sub_self,pow_zero,(ζ_primitive c).pow_eq_one]
  · rfl

def frequency (c : Cover) (l : Label c) (v : Label c → ℂ) :=
  ∑ j, weight c l j * v j

lemma frequency_step (l : Label c) (v : Label c → ℂ) :
    frequency c l (fun j => v (j+1)) = (ζ c ^ l.val)⁻¹ * frequency c l v := by
  have hn : ζ c ^ l.val ≠ 0 := pow_ne_zero _ (left_ne_zero_of_mul_eq_one (ζ_unit c))
  apply mul_left_cancel₀ hn
  rw [mul_inv_cancel_left₀ hn]
  rw [frequency,frequency,Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.addRight (1 : Label c))
  intro j
  change _ = weight c l (j+1) * v (j+1)
  rw [weight,weight,root_step,mul_pow]
  ring

lemma frequency_constant (l : Label c) (hl : l.val ≠ 0) (v : Label c → ℂ)
    (hv : ∀ j, v (j+1) = v j) : frequency c l v = 0 := by
  have h := frequency_step l v
  simp only [hv] at h
  have hn : (ζ c ^ l.val)⁻¹ ≠ 1 := by
    rw [Ne,inv_eq_one]
    intro he
    exact hl ((ζ_primitive c).pow_inj l.isLt (show 0 < m c by cases c <;> decide)
      (he.trans (pow_zero _).symm))
  exact (mul_eq_zero.mp (show ((ζ c ^ l.val)⁻¹-1) * frequency c l v = 0 by
    rw [sub_mul,one_mul,← h,sub_self])).resolve_left (sub_ne_zero.mpr hn)

lemma frequency_single (T : CoordinateTraces c n) (a : SinglePlacement n)
    (l : Label c) (hl : l.val ≠ 0) (u : Frame n) (i : Fin (2*n)) :
    frequency c l (fun j => T.term a j (Function.update u i (σStar c n (u i)))) =
      (ζ c ^ l.val)⁻¹ * frequency c l (fun j => T.term a j u) := by
  by_cases ha : Function.Surjective a.val
  · have hi : SingleAt a.val i := fun t ht => Finite.injective_iff_surjective.mpr ha ht
    simp only [T.single a i hi]
    exact frequency_step l (fun j => T.term a j u)
  · unfold Function.Surjective at ha
    push Not at ha
    obtain ⟨t,ht⟩ := ha
    have hz (v : Frame n) : frequency c l (fun j => T.term a j v) = 0 :=
      frequency_constant l hl _ (fun j => T.vacant a t ht j v)
    rw [hz,hz,mul_zero]

/-- The ordered trace is evaluated on top degree of the n-cycle. -/
def liftTrace (f : AbelComparison c n) (T : CoordinateTraces c n)
    (j : Label c) (u : Frame n) := pairedTrace f u + ∑ a, T.term a j u

theorem trace_sum (hn : 0 < n) (f : AbelComparison c n) (T : CoordinateTraces c n)
    (u : Frame n) :
    ∑ j, liftTrace f T j u =
      ((2*n).factorial / (n.factorial : ℂ)) * (n.factorial * (m c : ℂ)^n) *
        ((r c : ℂ)^n * pfaffian (dualE (nondegenerate c n)) n u) := by
  rw [← paired_trace hn f u]
  simp only [liftTrace,Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_comm (f := fun j a => T.term a j u)]
  simp [single_sum_zero]

lemma trace_frequency (f : AbelComparison c n) (T : CoordinateTraces c n)
    (l : Label c) (hl : l.val ≠ 0) (u : Frame n) :
    frequency c l (fun j => liftTrace f T j u) =
      ∑ a, frequency c l (fun j => T.term a j u) := by
  have hz := frequency_constant l hl (fun _ => pairedTrace f u) (fun _ => rfl)
  simp only [frequency,liftTrace,mul_add,Finset.sum_add_distrib,Finset.mul_sum] at hz ⊢
  rw [hz,zero_add,Finset.sum_comm]

theorem trace_character (f : AbelComparison c n) (T : CoordinateTraces c n)
    (l : Label c) (hl : l.val ≠ 0) (u : Frame n) (i : Fin (2*n)) :
    frequency c l (fun j => liftTrace f T j (Function.update u i (σStar c n (u i)))) =
      (ζ c ^ l.val)⁻¹ * frequency c l (fun j => liftTrace f T j u) := by
  rw [trace_frequency f T l hl,trace_frequency f T l hl,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => frequency_single T a l hl u i

/-! ## Comparison with the canonical linear system

The unformalized curve inputs are a marked degree-one Abel comparison,
Künneth expansion on the actual fundamental cycles (the reduced generic
projection fibre is parametrized by Residual), and change of variables
for the ordering and translated component maps. Here sym j is the trace
on Tⱼ against the sum of the f's. Multiplicities are retained. The class
z j is that of the translated pushforward by b AJ. No equality for a
sum or character of these classes is required. -/

structure CanonicalComparison (c : Cover) (z : Label c → Middle n) where
  curve : AbelComparison c n
  coordinates : CoordinateTraces c n
  sym : Label c → Frame n → ℂ
  ordering : ∀ j u, liftTrace curve coordinates j u = ∑ _ : Ordering (2*n), sym j u
  translated : ∀ j u, sym j u = test (z j) (pull c n ∘ u)

variable {z : Label c → Middle n}

theorem equation_two (g : CanonicalComparison c z) (j : Label c) (u : Frame n) :
    liftTrace g.curve g.coordinates j u = ordered c (z j) u := by
  rw [g.ordering, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, g.translated, ordered]

lemma ordered_sum (c : Cover) (z : Label c → Middle n) (u : Frame n) :
    ordered c (∑ j, z j) u = ∑ j, ordered c (z j) u := by
  simp only [ordered,test_apply,Submodule.coe_sum,Finset.sum_mul,map_sum,Finset.mul_sum]

lemma ordered_frequency (g : CanonicalComparison c z) (l : Label c) (u : Frame n) :
    ordered c (fourier c z l) u =
      frequency c l (fun j => liftTrace g.curve g.coordinates j u) := by
  unfold CP_A1.fourier
  rw [ordered_sum]
  simp only [frequency,weight,equation_two g,ordered,test_smul]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem lift_tests (hn : 0 < n) (g : CanonicalComparison c z) : LiftTests c z where
  total u := by
    rw [ordered_sum, ← trace_sum hn g.curve g.coordinates u]
    exact Finset.sum_congr rfl fun j _ => (equation_two g j u).symm
  character l hl u i := by
    rw [ordered_frequency g,ordered_frequency g]
    exact trace_character _ _ _ hl u i

theorem pushforward (hn : 0 < n) (g : CanonicalComparison c z) :
    (∑ j, z j) = ((m c : ℂ)^n / (χ c n : ℂ)) • A c n ∧
    ∀ j, z j - ((m c : ℂ)^(n-1) / (χ c n : ℂ)) • A c n ∈ W c n :=
  prop_3_1_lift hn z (lift_tests hn g)

/-- Recover rational, rather than merely complex, coefficients by the
integral test rows. This uses no very-general hypothesis. -/
theorem rational_coset (hn : 2 ≤ n) {x : Middle n} {t : ℚ}
    (hx : (x : Coh n) ∈ HZ n (2*n)) (hw : x - (t : ℂ) • A c n ∈ W c n) :
    x - t • A c n ∈ WQ c n := by
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hw
  rw [Fin.sum_univ_two] at ha
  change a 0 • w c n + a 1 • wBar c n = _ at ha
  let b := a 0 + a 1
  let d := ζ c*a 0 + conj (ζ c)*a 1
  have ex : x = frame c n t b d := by
    rw [← sub_add_cancel x ((t : ℂ) • A c n),← ha,w_expand,wBar_expand,frame]
    unfold b d
    module
  rw [ex] at hx
  obtain ⟨⟨v,hv⟩,⟨s,hs⟩,_⟩ := row_values c hn hx
  rw [WQ,Submodule.mem_span_pair]
  refine ⟨(v : ℚ)-t*(p c : ℚ)^n,(s : ℚ)-t*((q c : ℚ)*(p c : ℚ)^(n-1)),?_⟩
  rw [ex,frame,← Rat.cast_smul_eq_qsmul ℂ,← Rat.cast_smul_eq_qsmul ℂ,
    ← Rat.cast_smul_eq_qsmul ℂ]
  push_cast
  rw [← hv,← hs]
  module

def rationalMean (c : Cover) (n : ℕ) : ℚ := (m c : ℚ)^(n-1) / (χ c n : ℚ)

theorem integral_lifts (hn : 2 ≤ n) (g : CanonicalComparison c z)
    (hz : ∀ j, (z j : Coh n) ∈ HZ n (2*n)) (j : Label c) :
    z j - rationalMean c n • A c n ∈ WQ c n ∧ z j ∈ L c n := by
  have hr := rational_coset (c := c) (t := rationalMean c n) hn (hz j) (by
    unfold rationalMean
    push_cast
    exact (pushforward (by omega) g).2 j)
  refine ⟨hr,Submodule.mem_sup.mpr ⟨_,Submodule.mem_span_singleton.mpr
    ⟨rationalMean c n,rfl⟩,_,hr,?_⟩,hz j⟩
  abel

theorem quadruple_lifts (hn : 2 ≤ n) {z : Fin 4 → Middle n}
    (g : CanonicalComparison quadruple z) (hz : ∀ j, (z j : Coh n) ∈ HZ n (2*n)) :
    fourier quadruple z 2 = 0 ∧
    ∀ j, ∃ a b d : ℤ, z j = frame quadruple n a b d := by
  refine ⟨order_two_vanishes (by omega) z (lift_tests (by omega) g),fun j => ?_⟩
  exact (quadruple_lattice hn _).mp (integral_lifts hn g hz j).2

/-! ## Symmetric products in complementary degree -/

/-- Restrict integration to degree 4n, including at the two endpoints. -/
def topTrace (n : ℕ) : Dual ℂ (⋀[ℂ]^(2*(2*n)) (Forms n)) :=
  (integrate n).comp (⋀[ℂ]^(2*(2*n)) (Forms n)).subtype

abbrev CycleClass (n p : ℕ) := ⋀[ℂ]^(2*p) (Forms n)

variable {p₀ : ℕ}

def complementary (hp : p₀ ≤ 2*n) (x : CycleClass n p₀)
    (u : Fin (2*(2*n-p₀)) → Forms n) : ℂ :=
  topTrace n ⟨(x : Coh n) * ExteriorAlgebra.ιMulti ℂ _ u, by
    rw [show 2*(2*n) = 2*p₀ + 2*(2*n-p₀) by omega]
    exact mul_mem_of_mem x.property (exteriorPower.ιMulti ℂ _ u).property⟩

theorem complementary_ext (hp : p₀ ≤ 2*n) {x y : CycleClass n p₀}
    (h : ∀ u, complementary hp x u = complementary hp y u) : x = y := by
  let vol := LinearEquiv.ofFinrankEq (R := ℂ) (⋀[ℂ]^(finrank ℂ (Forms n)) (Forms n)) ℂ
    (by rw [exteriorPower.finrank_eq, Nat.choose_self, finrank_self])
  have hd : 2*p₀ + 2*(2*n-p₀) = finrank ℂ (Forms n) := by rw [forms_rank]; omega
  apply (LinearMap.IsPerfPair.bijective_left (exteriorPower.wedgePairing vol hd)).1
  apply LinearMap.ext_on (exteriorPower.ιMulti_span ℂ (2*(2*n-p₀)) (Forms n))
  rintro _ ⟨u, rfl⟩
  have he : exteriorPower.wedge ℂ (Forms n) (2*p₀) (2*(2*n-p₀)) x
      (exteriorPower.ιMulti ℂ _ u) =
      exteriorPower.wedge ℂ (Forms n) (2*p₀) (2*(2*n-p₀)) y (exteriorPower.ιMulti ℂ _ u) := by
    apply Subtype.ext
    rw [coe_wedge, coe_wedge, exteriorPower.ιMulti_apply_coe]
    unfold complementary at h
    exact congrArg Subtype.val (integral_injective n (h u))
  simp only [exteriorPower.wedgePairing, LinearMap.compr₂_apply, he]

/-- The geometric comparison for the Abel sum C^(d−p) → P. An ordered
point of a generic fibre is an ordering of its distinct support, also for
k = 0. No class or numerical pairing of the image is specified. -/
structure SymmetricComparison (c : Cover) (hp : p₀ ≤ 2*n) (y : CycleClass n p₀) where
  curve : AbelComparison c n
  ordering : ∀ u, productTrace curve (2*n-p₀) u =
    ∑ _ : Ordering (2*n-p₀), complementary hp y u

def powerClass (c : Cover) (n p₀ : ℕ) : CycleClass n p₀ :=
  ⟨divided (θ c n) p₀, divided_mem _ _⟩

theorem symmetric_pushforward {hp : p₀ ≤ 2*n} {y : CycleClass n p₀}
    (g : SymmetricComparison c hp y) :
    y = ((r c : ℂ)^(2*n-p₀) / (χ c n : ℂ)) • powerClass c n p₀ := by
  apply complementary_ext hp
  intro u
  have h := g.ordering u
  rw [product_trace,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,
    nsmul_eq_mul] at h
  rw [← mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) :
    ((2*n-p₀).factorial : ℂ) ≠ 0) h]
  have ht := pfaffian_wedge (forms_rank n) (nondegenerate c n) (2*n-p₀) (by omega) u
  rw [show 2*n-(2*n-p₀) = p₀ by omega] at ht
  change _ = integrate n ((((r c : ℂ)^(2*n-p₀) / (χ c n : ℂ)) • divided (θ c n) p₀) *
    ExteriorAlgebra.ιMulti ℂ _ u)
  rw [smul_mul_assoc, ht, map_smul, map_smul, integral_top, smul_eq_mul, smul_eq_mul]
  have hc := χ_ne c n
  field_simp

theorem symmetric_generator {hp : p₀ ≤ 2*n} (hmid : n ≤ p₀)
    {y : CycleClass n p₀} (g : SymmetricComparison triple hp y) :
    (y : Coh n) = generator n p₀ := by
  have h : (r triple : ℂ)^(2*n-p₀) / (χ triple n : ℂ) = ((3 : ℂ)^(p₀-n))⁻¹ := by
    norm_num [r,traceCoeff]
    have he : (3 : ℂ)^n = 3^(2*n-p₀)*3^(p₀-n) := by
      rw [← pow_add,show 2*n-p₀+(p₀-n) = n by omega]
    rw [he]
    field_simp
  rw [symmetric_pushforward g,h]
  rfl

/-! ## Translation of the Abel locus in JC for p < n -/

/-- The Poincaré formula on the Jacobian and the proper general translate
intersection with j(P). These are statements before restriction and the
usual pullback comparison, respectively. -/
structure AbelSection (n p₀ : ℕ) (y : CycleClass n p₀) where
  abel : ⋀[ℂ]^(2*p₀) (JacForms triple n)
  poincare : (abel : JacCoh triple n) = divided (jacTheta triple n) p₀
  intersection : (y : Coh n) = ExteriorAlgebra.map (inclStar triple n) (abel : JacCoh triple n)

theorem section_generator (hl : p₀ ≤ n) {y : CycleClass n p₀} (g : AbelSection n p₀ y) :
    (y : Coh n) = generator n p₀ := by
  rw [g.intersection,g.poincare,divided,map_smul,map_pow,incl_theta,generator,
    Nat.sub_eq_zero_of_le hl,pow_zero,inv_one,one_smul]
  simp [divided]

/-! ## Bridges to the integral lattice and the two geometric interfaces

We first compute each class without a generic Hodge-group hypothesis.
The independent Hodge inputs are needed only to characterize *all*
integral Hodge classes. -/

structure OtherCycles (n p₀ : ℕ) (hp : p₀ ≤ 2*n) where
  effective : Set (Coh n)
  lower : p₀ < n → ∃ y : CycleClass n p₀, (y : Coh n) ∈ effective ∧
    Nonempty (AbelSection n p₀ y)
  symmetric : n < p₀ → ∃ y : CycleClass n p₀, (y : Coh n) ∈ effective ∧
    Nonempty (SymmetricComparison triple hp y)

theorem constructed_generator {hp : p₀ ≤ 2*n} (hne : p₀ ≠ n) (g : OtherCycles n p₀ hp) :
    generator n p₀ ∈ g.effective := by
  rcases lt_or_gt_of_ne hne with h|h
  · obtain ⟨y,hy,⟨a⟩⟩ := g.lower h
    rwa [← section_generator h.le a]
  · obtain ⟨y,hy,⟨a⟩⟩ := g.symmetric h
    rwa [← symmetric_generator h.le a]

theorem generator_pairing (hp : p₀ ≤ 2*n) :
    integrate n (generator n p₀ * divided (θ triple n) (2*n-p₀)) =
      ((2*n).choose p₀ : ℂ) * 3^(min n (2*n-p₀)) := by
  rw [generator,smul_mul_assoc,map_smul,smul_eq_mul,divided_pair hp]
  have he : (3 : ℂ)^n = 3^(p₀-n)*3^(min n (2*n-p₀)) := by
    rw [← pow_add,show p₀-n+min n (2*n-p₀) = n by omega]
  rw [he]
  field_simp

structure OtherHodge {hp : p₀ ≤ 2*n} (g : OtherCycles n p₀ hp) where
  hodge : Set (Coh n)
  generic : ∀ x, x ∈ hodge ↔ ∃ q : ℚ, x = (q : ℂ) • divided (θ triple n) p₀
  cycle : g.effective ⊆ hodge

def otherGeometry {hp : p₀ ≤ 2*n} (hne : p₀ ≠ n) (g : OtherCycles n p₀ hp)
    (H : OtherHodge g) : OtherGeometry n p₀ where
  hodge := H.hodge
  effective := g.effective
  generic := H.generic
  cycle := H.cycle
  pairing _ := ⟨((3 : ℂ)^(p₀-n))⁻¹ • powerClass triple n p₀,
    constructed_generator hne g,generator_pairing hp⟩

theorem other_classes {hp : p₀ ≤ 2*n} (hne : p₀ ≠ n) (g : OtherCycles n p₀ hp)
    (H : OtherHodge g) :
    generator n p₀ ∈ g.effective ∧
    ∀ x, x ∈ H.hodge ∧ x ∈ HZ n (2*p₀) ↔ ∃ a : ℤ, x = a • generator n p₀ :=
  effective_generator hp (otherGeometry hne g H)

variable {Y : Type*} [AddCommMonoid Y]

structure MiddleCycles (n : ℕ) (Y : Type*) [AddCommMonoid Y] where
  cl : Y →+ Middle n
  lift : Fin 3 → Y
  comparison : CanonicalComparison triple (cl ∘ lift)
  integral : ∀ y, (cl y : Coh n) ∈ HZ n (2*n)
  gram : ∀ y t s, cl y = realClass n t s → Restriction n t s

structure MiddleHodge (g : MiddleCycles n Y) where
  hodge : Set (Middle n)
  generic : ∀ x, x ∈ hodge ↔ x ∈ ℚ ∙ A triple n ⊔ WQ triple n
  cycle : ∀ y, g.cl y ∈ hodge
  ample : ∀ y, y ≠ 0 → 0 < degree (g.cl y)

theorem liftGeometry (hn : 0 < n) (g : MiddleCycles n Y) : LiftGeometry (g.cl ∘ g.lift) :=
  ⟨lift_tests hn g.comparison,fun i => g.integral (g.lift i),fun i => g.gram (g.lift i)⟩

def middleGeometry (hn : 0 < n) (g : MiddleCycles n Y) (H : MiddleHodge g) :
    MiddleGeometry n Y where
  cl := g.cl
  lift := g.lift
  data := liftGeometry hn g
  hodge := H.hodge
  generic := H.generic
  cycle y := ⟨H.cycle y,g.integral y⟩
  ample := H.ample
  gram := g.gram

theorem middle_classes (hn : 2 ≤ n) (g : MiddleCycles n Y) (H : MiddleHodge g) :
    (∀ x, x ∈ H.hodge ∧ (x : Coh n) ∈ HZ n (2*n) ↔
      ∃! a : Fin 3 → ℤ, ∑ i, a i • g.cl (g.lift i) = x) ∧
    (∀ y, y ≠ 0 → leastDegree n ≤ degree (g.cl y) ∧
      (degree (g.cl y) = leastDegree n ↔ ∃ i, g.cl y = g.cl (g.lift i))) ∧
    (∀ i, degree (g.cl (g.lift i)) = leastDegree n ∧ g.lift i ≠ 0 ∧
      ∀ a b, g.lift i = a+b → a = 0 ∨ b = 0) :=
  geometric_minimum hn (middleGeometry (by omega) g H)

/-! ## Fixing the orientation of the deck labelling -/

lemma frequency_injective {v w : Label c → ℂ}
    (h : ∀ l, frequency c l v = frequency c l w) : v = w := by
  have e : CP_A1.fourier c v = CP_A1.fourier c w := by
    funext l
    exact h l
  funext j
  apply mul_left_cancel₀ (m_ne c)
  change (m c : ℂ) • v j = (m c : ℂ) • w j
  rw [← fourier_inversion c v,← fourier_inversion c w,e]

lemma frequency_difference (z y : Label c → Middle n) (l : Label c) (u : Frame n) :
    frequency c l (fun j => test (z j) u - test (y j) u) =
      test (CP_A1.fourier c z l) u - test (CP_A1.fourier c y l) u := by
  simp only [frequency,weight,mul_sub,Finset.sum_sub_distrib,CP_A1.fourier,
    test_apply,Submodule.coe_sum,Finset.sum_mul,map_sum,Submodule.coe_smul,
    smul_mul_assoc,map_smul,smul_eq_mul]

/-- The common mean and the local character tests force progression in
deck order. Thus it suffices to identify the class over one origin. -/
theorem lifts_unique (hn : 0 < n) {y : Label c → Middle n}
    (g : LiftTests c z) (h : LiftTests c y) (first : z 0 = y 0) : z = y := by
  have step (j : Label c) (hj : z j = y j) : z (j+1) = y (j+1) := by
    apply test_ext
    intro u
    let i : Fin (2*n) := ⟨0,by omega⟩
    let v := Function.update u i (σStar c n (u i))
    let diff := fun (t : Frame n) (a : Label c) => test (z a) t - test (y a) t
    have hd : (fun a => diff u (a+1)) = diff v := by
      apply frequency_injective (c := c)
      intro l
      rw [frequency_step l (diff u)]
      unfold diff
      rw [frequency_difference,frequency_difference]
      by_cases hl : l.val = 0
      · simp only [CP_A1.fourier,hl,pow_zero,one_smul,g.sum_eq,h.sum_eq,sub_self,mul_zero]
      · rw [show v = Function.update u i (σStar c n (u i)) from rfl,
          g.character_test l hl u i,h.character_test l hl u i,mul_sub]
    have he := congrFun hd j
    simp only [diff,hj,sub_self] at he
    exact sub_eq_zero.mp he
  have all (k : ℕ) (hk : k < m c) : z ⟨k,hk⟩ = y ⟨k,hk⟩ := by
    induction k with
    | zero => exact first
    | succ k ih =>
      let j : Label c := ⟨k,by omega⟩
      have he : j+1 = (⟨k+1,hk⟩ : Label c) := by
        apply Fin.ext
        rw [Fin.val_add,show (1 : Label c).val = 1 by cases c <;> rfl]
        exact Nat.mod_eq_of_lt hk
      rw [← he]
      exact step j (ih j.isLt)
  exact funext fun j => all j.val j.isLt

theorem sheet_parameters (hn : 0 < n) (g : CanonicalComparison c z) :
    ∃ s t, z = sheet c n s t := by
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp ((pushforward hn g).2 0)
  rw [Fin.sum_univ_two] at ha
  change a 0 • w c n + a 1 • wBar c n = z 0 - meanCoeff c n • A c n at ha
  refine ⟨a 0,a 1,lifts_unique hn (lift_tests hn g) (sheet_lift_tests c hn _ _) ?_⟩
  simp only [sheet,Fin.val_zero,pow_zero,one_mul,ha]
  abel

lemma root_add (j i : Label c) : ζ c ^ (j+i).val = ζ c ^ j.val * ζ c ^ i.val := by
  rw [← pow_add,Fin.val_add_eq_ite]
  split
  · rename_i h
    conv => rhs; rw [← Nat.sub_add_cancel h, pow_add, (ζ_primitive c).pow_eq_one, mul_one]
  · rfl

lemma shift_sheet (c : Cover) (n : ℕ) (s t : ℂ) (i j : Label c) :
    sheet c n (conj (ζ c)^i.val * s) (ζ c^i.val * t) j = sheet c n s t (j+i) := by
  simp only [sheet,← map_pow,root_add,map_mul,mul_assoc]

/-- With the positive Fourier weights in §3 and the convention in (4),
the only freedom left is the choice of origin. -/
theorem triple_deck_order (hn : 2 ≤ n) (g : MiddleCycles n Y) :
    ∃ i : Fin 3, ∀ j, g.cl (g.lift j) = Z n (i-j) ∧
      g.cl (g.lift j) = sheet triple n ((eps n : ℂ)/3) ((eps n : ℂ)/3) (j-i) := by
  have hp : 0 < n := by omega
  obtain ⟨e,he⟩ := identify_lifts hn (liftGeometry hp g)
  let s := (eps n : ℂ)/3
  let i := e 0
  have hz : g.cl ∘ g.lift = sheet triple n
      (conj (ζ triple)^(-i : Fin 3).val * s) (ζ triple^(-i : Fin 3).val * s) := by
    apply lifts_unique hp (lift_tests hp g.comparison) (sheet_lift_tests triple hp _ _)
    rw [shift_sheet,zero_add,he,Z_reversal hp]
  refine ⟨i, fun j => ?_⟩
  have h : g.cl (g.lift j) = sheet triple n s s (j-i) :=
    by rw [sub_eq_add_neg]; exact (congrFun hz j).trans (shift_sheet triple n s s (-i) j)
  exact ⟨by rw [Z_reversal hp,neg_sub]; exact h,h⟩

/-- Proposition 3.1 and the generator calculation. The first three parts
are identities in the marked model. The next parts apply them to any
curve comparison, with integrality needed only for descent to W over ℚ.
The last two parts do not use monodromy to compute a cycle class. -/
theorem prop_3_1_pushforward_and_generators (hn : 2 ≤ n) :
    (∀ (c : Cover) (j : Label c),
      Fintype.card (FixedLabel c (2*n) j) = m c ^ (2*n-1) ∧
      Nonempty ((Ordering n × FixedLabel c n j) ≃ Residual c n) ∧
      Fintype.card (Ordering n × (Fin n → Label c)) = n.factorial * m c ^ n) ∧
    (∀ (c : Cover) (T : CoordinateTraces c n) (u : Frame n),
      ∑ j, liftTrace (markedAbel c n) T j u =
        ((2*n).factorial / (n.factorial : ℂ)) * (n.factorial * (m c : ℂ)^n) *
          ((r c : ℂ)^n * pfaffian (dualE (nondegenerate c n)) n u)) ∧
    (∀ k (u : Fin (2*k) → Forms n), productTrace (markedAbel triple n) k u =
      (k.factorial : ℂ) * (3^k * pfaffian (dualE (nondegenerate triple n)) k u)) ∧
    (∀ (c : Cover) (z : Label c → Middle n) (g : CanonicalComparison c z),
      (∀ j u, liftTrace g.curve g.coordinates j u = ordered c (z j) u) ∧
      LiftTests c z ∧
      (∑ j, z j) = ((m c : ℂ)^n / (χ c n : ℂ)) • A c n ∧
      (∀ j, z j - ((m c : ℂ)^(n-1) / (χ c n : ℂ)) • A c n ∈ W c n) ∧
      (∃ s t, z = sheet c n s t) ∧
      ((∀ j, (z j : Coh n) ∈ HZ n (2*n)) →
        ∀ j, z j - rationalMean c n • A c n ∈ WQ c n ∧ z j ∈ L c n)) ∧
    (∀ (z : Fin 4 → Middle n), CanonicalComparison quadruple z →
      (∀ j, (z j : Coh n) ∈ HZ n (2*n)) → CP_A1.fourier quadruple z 2 = 0 ∧
      ∀ j, ∃ a b d : ℤ, z j = frame quadruple n a b d) ∧
    (∀ x : Middle n, x ∈ L triple n ↔ ∃! a : Fin 3 → ℤ, ∑ i, a i • Z n i = x) ∧
    (∀ (Y : Type) [AddCommMonoid Y] (g : MiddleCycles n Y),
      LiftGeometry (g.cl ∘ g.lift) ∧
      (∃ i : Fin 3, ∀ j, g.cl (g.lift j) = Z n (i-j) ∧
        g.cl (g.lift j) = sheet triple n ((eps n : ℂ)/3) ((eps n : ℂ)/3) (j-i)) ∧
      ∀ H : MiddleHodge g, ∀ x, x ∈ H.hodge ∧ (x : Coh n) ∈ HZ n (2*n) ↔
        ∃! a : Fin 3 → ℤ, ∑ i, a i • g.cl (g.lift i) = x) ∧
    (∀ p₀ (hp : p₀ ≤ 2*n), (products n p₀).gcd (fun i => (3 : ℕ)^i) = 3^(p₀-n) ∧
      (∀ y : CycleClass n p₀, SymmetricComparison triple hp y →
        y = ((3 : ℂ)^(2*n-p₀) / 3^n) • powerClass triple n p₀) ∧
      (p₀ ≠ n → ∀ g : OtherCycles n p₀ hp, generator n p₀ ∈ g.effective ∧
        ∀ H : OtherHodge g, ∀ x, x ∈ H.hodge ∧ x ∈ HZ n (2*p₀) ↔
          ∃ a : ℤ, x = a • generator n p₀)) := by
  have hp : 0 < n := by omega
  refine ⟨fun c j => ⟨fixed_label_degree c (by omega) j,projection_fibre c hp j⟩,
    fun c T => trace_sum hp (markedAbel c n) T, ?_, ?_,
    fun _ => quadruple_lifts hn, basis_lattice hn, ?_, ?_⟩
  · intro k u
    simpa [r,traceCoeff] using product_trace (markedAbel triple n) k u
  · intro c z g
    exact ⟨equation_two g,lift_tests hp g,(pushforward hp g).1,(pushforward hp g).2,
      sheet_parameters hp g,integral_lifts hn g⟩
  · intro Y _ g
    exact ⟨liftGeometry hp g,triple_deck_order hn g,fun H => (middle_classes hn g H).1⟩
  · intro p₀ h
    refine ⟨((theorem_1_1_gcd hn).1 p₀ h).1, ?_, fun he g =>
      ⟨constructed_generator he g,fun H => (other_classes he g H).2⟩⟩
    intro y g
    simpa [r,traceCoeff] using symmetric_pushforward g

end Proofs.CyclicPryms.CP_G1
