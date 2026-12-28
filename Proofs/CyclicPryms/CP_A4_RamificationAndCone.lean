import Proofs.CyclicPryms.CP_A2_IntegralBasisGCD
import Mathlib.GroupTheory.Index
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Cyclic Pryms — ramification, the integral index and the closed cone

The classes live in CP-A1's middle exterior power. CP-A2's integral
exterior lattice determines the ambient group for the index. The order
of sheets on the w-line is reversed when passing from CP-A1 to the
paper's convention. All uses of integration are on degree 4n.

* Theorem 7.1 computes the subgroup in the actual exterior power.
  OrderedData records the geometric intersection and character tests.
  NormalChern is the separate coefficient identity required from CP-G3.
  An algebraic realization verifies these tests simultaneously for every n ≥ 2.
* Corollary 8.1 computes the closure of the cone of integral endomorphism
  pullbacks without a geometric hypothesis. EffectiveGeometry connects
  this calculation to a very general member via its lifts, Hodge directions,
  coframe restrictions and pullbacks.
-/

noncomputable section
open Module HodgeLean.Foundations.Symplectic
open Proofs.CyclicPryms.CP_A1 Proofs.CyclicPryms.CP_A2 Proofs.Shared
open Proofs.CyclicPryms.CP_A1.Cover
open scoped ComplexConjugate Topology

namespace Proofs.CyclicPryms.CP_A4
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
variable {n : ℕ}

/-! ## Gaussian descent -/

open Complex (I)

/-- The prime above two and the unit in the factorization of two. -/
theorem two_ramifies :
    Prime (⟨1,1⟩ : GaussianInt) ∧
    (2 : GaussianInt) = (⟨0,-1⟩ : GaussianInt) * (⟨1,1⟩ : GaussianInt)^2 ∧
    IsUnit (⟨0,-1⟩ : GaussianInt) := by
  refine ⟨irreducible_iff_prime.mp ?_, by decide, ?_⟩
  · have hn : Zsqrtd.norm (⟨1,1⟩ : GaussianInt) = 2 := by decide
    have hp : Prime (2 : ℤ) := by norm_num
    constructor
    · rw [Zsqrtd.isUnit_iff_norm_isUnit,hn]
      exact hp.not_isUnit
    intro a b h
    rw [Zsqrtd.isUnit_iff_norm_isUnit, Zsqrtd.isUnit_iff_norm_isUnit]
    apply hp.irreducible.isUnit_or_isUnit
    rw [← Zsqrtd.norm_mul,← h,hn]
  · rw [Zsqrtd.norm_eq_one_iff.symm]
    decide

/-- Squares modulo four force both coordinates to be even. -/
lemma even_coordinates (x y z : ℤ) (h : x^2 + y^2 = 4*z) :
    ∃ u v : ℤ, x = 2*u ∧ y = 2*v := by
  rcases Int.even_or_odd x with ⟨u, hu⟩ | ⟨u, hu⟩ <;>
    rcases Int.even_or_odd y with ⟨v, hv⟩ | ⟨v, hv⟩ <;>
    rw [hu, hv] at h <;> ring_nf at h
  · exact ⟨u, v, by omega, by omega⟩
  all_goals omega

/-- Descent by the square of the ramified prime. In particular the surviving
unit is a *fourth* root, with no dependence on the parity of the exponent. -/
theorem gaussian_descent (k : ℕ) (x y : ℤ) (h : x^2 + y^2 = 4^k) :
    ∃ j : Fin 4, (x : ℂ) + y*I = I ^ j.val * 2^k := by
  induction k generalizing x y with
  | zero =>
    rw [pow_zero] at h
    have hx : -1 ≤ x ∧ x ≤ 1 := by constructor <;> nlinarith [sq_nonneg y]
    have hy : -1 ≤ y ∧ y ≤ 1 := by constructor <;> nlinarith [sq_nonneg x]
    obtain ⟨hx1,hx2⟩ := hx
    obtain ⟨hy1,hy2⟩ := hy
    interval_cases x <;> interval_cases y <;> norm_num at h
    · exact ⟨2, by change _ = I ^ 2 * _; norm_num⟩
    · exact ⟨3, by change _ = I ^ 3 * _; norm_num [pow_succ, Complex.I_mul_I]⟩
    · exact ⟨1, by change _ = I ^ 1 * _; norm_num⟩
    · exact ⟨0, by change _ = I ^ 0 * _; norm_num⟩
  | succ k ih =>
    rw [pow_succ' (4 : ℤ)] at h
    obtain ⟨u, v, rfl, rfl⟩ := even_coordinates _ _ _ h
    obtain ⟨j, hj⟩ := ih u v (by nlinarith)
    exact ⟨j, by push_cast; rw [pow_succ]; linear_combination 2*hj⟩

/-- A Gaussian period of absolute value 2^k. -/
lemma gaussian_phase {a : ℂ} (k : ℕ) (ha : ∃ x y : ℤ, a = (x : ℂ) + y*I)
    (hn : ‖a‖ = (2 : ℝ)^k) : ∃ j : Fin 4, a = I ^ j.val * 2^k := by
  obtain ⟨x, y, rfl⟩ := ha
  have e := congrArg (fun t : ℝ => t^2) hn
  rw [Complex.sq_norm, Complex.normSq_apply, pow_right_comm (2 : ℝ) k 2] at e
  norm_num [Complex.mul_re, Complex.mul_im, ← sq] at e
  apply gaussian_descent
  exact_mod_cast e

/-! ## The four representatives and their index -/

/-- The four integral representatives, given in the marked A,B,D frame.
The minus sign in the second entry comes from w = B + iD. -/
def Q (n : ℕ) (j : Fin 4) : Middle n :=
  (4 : ℂ)^(n-1) • A quadruple n + ((2 : ℂ)^(n-2)*2) •
    ![B quadruple n, -D quadruple n, -B quadruple n, D quadruple n] j

lemma Q_formula (n : ℕ) (j : Fin 4) :
    Q n j = (4 : ℂ)^(n-1) • A quadruple n + (2 : ℂ)^(n-2) •
      (I ^ j.val • w quadruple n + conj I ^ j.val • wBar quadruple n) := by
  simp only [Q,w_expand,wBar_expand,ζ,Complex.conj_I]
  fin_cases j <;> norm_num [pow_succ,Complex.I_mul_I,smul_add,smul_smul] <;> module

lemma I_add (a b : Fin 4) : I ^ (a+b).val = I ^ a.val * I ^ b.val := by
  rw [Fin.val_add, ← pow_add]
  have h : I ^ 4 = 1 := (ζ_primitive quadruple).pow_eq_one
  conv_rhs => rw [← Nat.mod_add_div (a.val+b.val) 4, pow_add, pow_mul, h, one_pow, mul_one]

lemma I_rev (j : Fin 4) : conj I ^ (-j : Fin 4).val = I ^ j.val := by
  rw [Complex.conj_I]
  fin_cases j <;> norm_num [Fin.val_neg, pow_succ, Complex.I_mul_I]

lemma Q_reversal (n : ℕ) (j : Fin 4) :
    Q n j = sheet quadruple n (2^(n-2)) (2^(n-2)) (-j) := by
  rw [Q_formula, sheet, (quadruple_coefficients n).2]
  change _ = _ + ((conj I ^ (-j : Fin 4).val * _) • _ + (I ^ (-j : Fin 4).val * _) • _)
  rw [I_rev, ← I_rev (-j), neg_neg]
  module

def step (n : ℕ) : ℕ := 2^(n-1)

lemma Q_values (hn : 2 ≤ n) :
    Q n 0 = frame quadruple n (4^(n-1)) (step n) 0 ∧
    Q n 1 = frame quadruple n (4^(n-1)) 0 (-(step n : ℂ)) ∧
    Q n 2 = frame quadruple n (4^(n-1)) (-(step n : ℂ)) 0 ∧
    Q n 3 = frame quadruple n (4^(n-1)) 0 (step n) := by
  have hs : (step n : ℂ) = 2^(n-2)*2 := by
    unfold step
    push_cast
    rw [← pow_succ, show n-2+1 = n-1 by omega]
  simp only [Q,frame,hs]
  norm_num
  all_goals repeat' constructor
  all_goals module

/-- Integral coordinates on the actual subgroup of the middle exterior power. -/
def coords (n : ℕ) : ℤ × ℤ × ℤ →+ Middle n where
  toFun u := frame quadruple n u.1 u.2.1 u.2.2
  map_zero' := by simp [frame]
  map_add' := by intros; simp only [Prod.fst_add, Prod.snd_add, Int.cast_add, frame]; module

lemma coords_injective (hn : 2 ≤ n) : Function.Injective (coords n) := by
  rintro ⟨x,y,z⟩ ⟨a,b,c⟩ h
  obtain ⟨h₁,h₂,h₃⟩ := frame_injective quadruple hn
    (show frame quadruple n x y z = frame quadruple n a b c from h)
  exact Prod.ext (Int.cast_injective h₁) (Prod.ext (Int.cast_injective h₂) (Int.cast_injective h₃))

lemma coords_range (hn : 2 ≤ n) : ((coords n).range : Set (Middle n)) = L quadruple n := by
  ext x
  rw [quadruple_lattice hn]
  constructor
  · rintro ⟨⟨a,b,d⟩,rfl⟩
    exact ⟨a,b,d,rfl⟩
  · rintro ⟨a,b,d,rfl⟩
    exact ⟨(a,b,d),rfl⟩

def generated (z : Fin 4 → Middle n) : AddSubgroup (Middle n) :=
  AddSubgroup.closure (insert (A quadruple n) (Set.range z))

def residues (N : ℕ) : ℤ × ℤ × ℤ →+ ZMod N × ZMod N where
  toFun u := (u.2.1, u.2.2)
  map_zero' := by simp
  map_add' := by intros; simp


lemma generated_eq (hn : 2 ≤ n) :
    generated (Q n) = (residues (step n)).ker.map (coords n) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := Q_values hn
  apply le_antisymm
  · apply (AddSubgroup.closure_le _).mpr
    rintro x (rfl | ⟨j,rfl⟩)
    · exact ⟨(1,0,0), by simp [residues], by simp [coords,frame]⟩
    have gen (b d : ℤ) (hb : (b : ZMod (step n)) = 0) (hd : (d : ZMod (step n)) = 0) :
        frame quadruple n (4^(n-1)) b d ∈ (residues (step n)).ker.map (coords n) :=
      ⟨(4^(n-1),b,d), by simp [residues,hb,hd], by simp [coords]⟩
    fin_cases j
    · change Q n 0 ∈ _; rw [h₀]
      simpa using gen (step n) 0 (by simp) (by simp)
    · change Q n 1 ∈ _; rw [h₁]
      simpa using gen 0 (-(step n : ℤ)) (by simp) (by simp)
    · change Q n 2 ∈ _; rw [h₂]
      simpa using gen (-(step n : ℤ)) 0 (by simp) (by simp)
    · change Q n 3 ∈ _; rw [h₃]
      simpa using gen 0 (step n) (by simp) (by simp)
  · rintro _ ⟨⟨a,b,d⟩,h,rfl⟩
    change ((b : ZMod (step n)), (d : ZMod (step n))) = (0,0) at h
    obtain ⟨u, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b (step n)).mp (congrArg Prod.fst h)
    obtain ⟨v, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd d (step n)).mp (congrArg Prod.snd h)
    let G := generated (Q n)
    have ha : A quadruple n ∈ G := AddSubgroup.subset_closure (Set.mem_insert _ _)
    have hq (j) : Q n j ∈ G := AddSubgroup.subset_closure (Set.mem_insert_of_mem _ ⟨j,rfl⟩)
    have he := G.add_mem (G.zsmul_mem ha (a - (u+v)*4^(n-1)))
      (G.add_mem (G.zsmul_mem (hq 0) u) (G.zsmul_mem (hq 3) v))
    rw [h₀,h₃] at he
    convert he using 1
    change frame quadruple n a ((↑(step n) * u : ℤ) : ℂ) ((↑(step n) * v : ℤ) : ℂ) = _
    simp only [frame, ← Int.cast_smul_eq_zsmul ℂ]
    push_cast
    module

theorem index_Q (hn : 2 ≤ n) :
    (generated (Q n)).relIndex (coords n).range = 2^(2*n-2) := by
  have sur : Function.Surjective (residues (step n)) := by
    rintro ⟨b,d⟩
    obtain ⟨u,rfl⟩ := ZMod.intCast_surjective b
    obtain ⟨v,rfl⟩ := ZMod.intCast_surjective d
    exact ⟨(0,u,v),rfl⟩
  have he : (generated (Q n)).comap (coords n) = (residues (step n)).ker := by
    rw [generated_eq hn]
    ext x
    constructor
    · rintro ⟨y, hy, h⟩
      exact coords_injective hn h ▸ hy
    · exact fun h => ⟨x,h,rfl⟩
  rw [← AddSubgroup.index_comap, he, AddSubgroup.index_ker,
    AddMonoidHom.range_eq_top.mpr sur, AddSubgroup.card_top,
    Nat.card_prod, Nat.card_zmod, step, ← pow_add, show n-1+(n-1) = 2*n-2 by omega]

/-! ## Primitive Fourier coefficients -/

lemma primitive_lines {z : Fin 4 → Middle n} (h : LiftTests quadruple z) :
    (∃ s : ℂ, CP_A1.fourier quadruple z 1 = s • w quadruple n) ∧
    (∃ t : ℂ, CP_A1.fourier quadruple z 3 = t • wBar quadruple n) := by
  constructor
  · refine single_character_line _ _ (ζ_diff quadruple) _ ?_
    intro u i j hij
    refine character_zero (h.character_test 1 (by decide)) ?_ u i
      (by rw [hij]; exact factor_eigen quadruple _ (ζ_poly _) j)
    change I ≠ (I ^ 1)⁻¹
    rw [pow_one, Complex.inv_I]
    intro e; have := congrArg Complex.im e; norm_num at this
  · refine single_character_line _ _ (ζ_diff quadruple).symm _ ?_
    intro u i j hij
    refine character_zero (h.character_test 3 (by decide)) ?_ u i
      (by rw [hij]; exact factor_eigen quadruple _ (ζ_bar_poly _) j)
    change conj I ≠ (I ^ 3)⁻¹
    rw [Complex.conj_I, pow_succ, Complex.I_sq, neg_one_mul, inv_neg, Complex.inv_I, neg_neg]
    intro e; have := congrArg Complex.im e; norm_num at this

lemma inverse_quad (hn : 0 < n) {z : Fin 4 → Middle n} (h : LiftTests quadruple z)
    {s t : ℂ} (hs : CP_A1.fourier quadruple z 1 = s • w quadruple n)
    (ht : CP_A1.fourier quadruple z 3 = t • wBar quadruple n) :
    z = sheet quadruple n (s/4) (t/4) := by
  have h₀ : CP_A1.fourier quadruple z 0 = (4 : ℂ)^n • A quadruple n := by
    simpa [CP_A1.fourier,m,χ_quadruple] using h.sum_eq
  have h₂ := order_two_vanishes hn z h
  funext j
  have hi := fourier_inversion quadruple z j
  rw [Fin.sum_univ_four,h₀,hs,h₂,ht] at hi
  have e : (I ^ j.val)⁻¹ = conj I ^ j.val := by rw [← inv_pow,Complex.inv_I,Complex.conj_I]
  have e' : (conj I ^ j.val)^3 = I ^ j.val := by
    rw [pow_right_comm, show conj I ^ 3 = I by norm_num [pow_succ,Complex.I_mul_I]]
  have hh : (4 : ℂ)^n = 4 * 4^(n-1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  norm_num only [ζ, m, Fin.val_zero, Fin.val_one, show (3 : Fin (m quadruple)).val = 3 by rfl, pow_zero, pow_one,
    one_smul, smul_zero, add_zero, e, e', hh, Nat.cast_ofNat] at hi
  rw [sheet,(quadruple_coefficients n).2]
  calc
    _ = (4 : ℂ)⁻¹ • ((4 : ℂ) • z j) := (inv_smul_smul₀ (by norm_num : (4 : ℂ) ≠ 0) _).symm
    _ = _ := by rw [← hi]; simp only [ζ]; module


/-- The two unit rows of CP-A2 recover the coordinates on B,D.
In particular reality follows from integrality on just sheet zero. -/
lemma integral_phase (hn : 2 ≤ n) {s t : ℂ}
    (hz : (sheet quadruple n s t 0 : Coh n) ∈ HZ n (2*n)) :
    t = conj s ∧ ∃ u v : ℤ, 2*s = (u : ℂ) + v*I := by
  have eq : sheet quadruple n s t 0 =
      frame quadruple n (4^(n-1)) (s+t) (I*(s-t)) := by
    rw [sheet,(quadruple_coefficients n).2,w_expand,wBar_expand]
    simp only [frame, ζ, Fin.val_zero, pow_zero, one_mul, Complex.conj_I]
    module
  rw [eq] at hz
  have h := row_values quadruple hn hz
  norm_num [p,q,traceCoeff,matrices.2.2.2] at h
  obtain ⟨⟨b,hb⟩,⟨d,hd⟩,_⟩ := h
  have e : 2*s = ((b - 4^(n-1) : ℤ) : ℂ) + ((-d : ℤ) : ℂ)*I := by
    push_cast
    rw [← hb,← hd]
    linear_combination (s-t)*Complex.I_sq
  refine ⟨?_,_,_,e⟩
  have hb' := congrArg (conj : ℂ →+* ℂ) hb
  have hd' := congrArg (conj : ℂ →+* ℂ) hd
  simp only [map_add,map_mul,map_sub,map_pow,map_ofNat,map_intCast,Complex.conj_I] at hb' hd'
  apply mul_left_cancel₀ (show (2 : ℂ)*I ≠ 0 by simp)
  linear_combination I*(hb-hb') - (hd-hd')


/-- Moving the two d-tuples past each other to interleave them gives
the same sign as the ordered-volume computation. -/
lemma shuffle_parity (hn : 0 < n) :
    (-1 : ℂ)^(2*n*(2*n-1)/2) = (-1)^n := by
  have he : 2*n*(2*n-1)/2 = (2*n-1)*n := by
    rw [mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2), mul_comm]
  rw [he,pow_mul,show 2*n-1 = 2*(n-1)+1 by omega,pow_succ,pow_mul]
  norm_num

/-! ### Ordered volume in the principal marking

Expand on the interleaved volume instead of changing the order of w and
its conjugate. Each of the two isotropic halves must use every curve
coordinate once. The two assignments need not agree a priori. -/

def sympBasis (n : ℕ) : Basis (Fin (2*n) ⊕ Fin (2*n)) ℂ (Forms n) :=
  (basis n).reindex (Equiv.sumCongr (reindexHalf n) (reindexHalf n)).symm

lemma symp_frames (n : ℕ) :
    sympBasis n ∘ Sum.inl = interleave xa ya ∧
    sympBasis n ∘ Sum.inr = interleave xb yb := by
  constructor <;> funext i <;>
    simp only [sympBasis, Basis.reindex_apply, Function.comp_apply, Equiv.symm_symm,
      Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, reindexHalf,
      Equiv.ofBijective_apply, interleave] <;>
    cases interleaveIdx n i <;> rfl

lemma principal_frame (n : ℕ) :
    θ quadruple n = sympVec (sympBasis n ∘ Sum.inl) (sympBasis n ∘ Sum.inr) := by
  rw [(symp_frames n).1,(symp_frames n).2]
  norm_num [θ,p,q,traceCoeff]

lemma dual_frame (i : Fin (2*n)) :
    (LinearEquiv.ofBijective (contract (θ quadruple n)) (nondegenerate quadruple n)).symm
        (sympBasis n (.inl i)) = -(sympBasis n).coord (.inr i) ∧
    (LinearEquiv.ofBijective (contract (θ quadruple n)) (nondegenerate quadruple n)).symm
        (sympBasis n (.inr i)) = (sympBasis n).coord (.inl i) := by
  constructor <;> apply (LinearEquiv.symm_apply_eq _).mpr
  · change _ = contract (θ quadruple n) _
    rw [principal_frame,map_neg,contract_sympVec_coord_inr,neg_neg]
  · change _ = contract (θ quadruple n) _
    rw [principal_frame,contract_sympVec_coord_inl]

lemma dual_pairs (i j : Fin (2*n)) :
    dualE (nondegenerate quadruple n) (sympBasis n (.inl i)) (sympBasis n (.inl j)) = 0 ∧
    dualE (nondegenerate quadruple n) (sympBasis n (.inr i)) (sympBasis n (.inr j)) = 0 ∧
    dualE (nondegenerate quadruple n) (sympBasis n (.inl i)) (sympBasis n (.inr j)) =
      if i = j then 1 else 0 := by
  simp [dualE,(dual_frame i).1,(dual_frame i).2,Finsupp.single_apply,eq_comm]

def volumeTerm (n : ℕ) (σ τ : Equiv.Perm (Fin (2*n))) : ℂ :=
  ((Equiv.Perm.sign (σ⁻¹ * τ) : ℤ) : ℂ) *
    ∏ i, ((r quadruple : ℂ) * dualE (nondegenerate quadruple n)
      (sympBasis n (.inl (σ i))) (sympBasis n (.inr (τ i))))

lemma volumeTerm_eq (n : ℕ) (σ τ : Equiv.Perm (Fin (2*n))) :
    volumeTerm n σ τ = if σ = τ then 2^(2*n) else 0 := by
  by_cases h : σ = τ
  · subst τ
    simp [volumeTerm,(dual_pairs _ _).2.2,r,traceCoeff]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp (show (⇑σ) ≠ (⇑τ) from fun e => h (Equiv.ext (congrFun e)))
    rw [volumeTerm,ite_eq_right h,Finset.prod_eq_zero (Finset.mem_univ i) (by
      rw [(dual_pairs _ _).2.2,ite_eq_right hi,mul_zero]),mul_zero]

theorem volume_sum (n : ℕ) :
    ∑ σ, ∑ τ, volumeTerm n σ τ = ((2*n).factorial : ℂ) * 2^(2*n) := by
  simp [volumeTerm_eq,Fintype.card_perm,← Nat.cast_smul_eq_nsmul ℂ]

/-! ## Intersection comparison on the ordered product

The coefficients below are those of the total normal Chern class in
ℂ[H]/(H^(n+1)). CP-G3 supplies the identity (1+H)c(N)=1, separately
from the ordered product data. -/

def NormalChern (n : ℕ) (c : ℕ → ℂ) : Prop :=
  c 0 = 1 ∧ ∀ k < n, c (k+1) + c k = 0

lemma top_chern {c : ℕ → ℂ} (h : NormalChern n c) : c n = (-1)^n := by
  suffices ∀ k ≤ n, c k = (-1)^k from this n le_rfl
  intro k hk
  induction k with
  | zero => simpa using h.1
  | succ k ih =>
    rw [pow_succ,← ih (by omega)]
    linear_combination h.2 k hk

abbrev CharacterDet (n : ℕ) := ⋀[ℂ]^(2*n) (Fin (2*n) → ℂ)

lemma det_dimension (n : ℕ) : finrank ℂ (CharacterDet n) = 1 := by
  rw [exteriorPower.finrank_eq,finrank_pi, Fintype.card_fin,Nat.choose_self]

section Product
variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Intersection with the conjugate on C^d, linear in the first slot.
The two alternating tensors come from the top exterior power of the
curve character space. The product formula is only required on the
ordered volume monomial, before either of its two sums is evaluated.
The projection formula
is tested on individual sheets, before taking character sums. -/
structure OrderedData (V : Type) [AddCommGroup V] [Module ℂ V]
    (z : Fin 4 → Middle n) (c : ℕ → ℂ) where
  tests : LiftTests quadruple z
  integral : ∀ j, (z j : Coh n) ∈ HZ n (2*n)
  B : Fin 4 → V
  fw : V
  pair : V →ₗ[ℂ] V →ₛₗ[starRingEnd ℂ] ℂ
  alt : CharacterDet n →ₗ[ℂ] V
  alternating_z : CP_A1.fourier quadruple B 1 ∈ alt.range
  alternating_w : fw ∈ alt.range
  disjoint : ∀ i j, pair (B i) (B j) =
    if i = j then (4 : ℂ)^(2*n-1) * (2*n).factorial * c n else 0
  top : Dual ℂ (Coh n)
  product : top (volume n) =
    ∑ σ, ∑ τ, volumeTerm n σ τ
  cup : pair fw fw = top ((w quadruple n : Coh n) * wBar quadruple n)
  projection : ∀ j, pair (B j) fw =
    ordered quadruple (z j) (factors (conj I) n)

variable {z : Fin 4 → Middle n} {c : ℕ → ℂ}

def signedMass (n : ℕ) : ℂ := (-1)^n * 4^(2*n) * (2*n).factorial

lemma signedMass_ne (n : ℕ) : signedMass n ≠ 0 := by
  have hf : ((2*n).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  unfold signedMass
  exact mul_ne_zero (mul_ne_zero (by simp) (by norm_num)) hf

theorem ordered_self (hn : 0 < n) (g : OrderedData V z c) (hc : NormalChern n c) :
    g.pair (CP_A1.fourier quadruple g.B 1) (CP_A1.fourier quadruple g.B 1) = signedMass n := by
  let v := (4 : ℂ)^(2*n-1) * (2*n).factorial * c n
  have diag (i : Fin 4) : I ^ i.val * (g.pair (g.B i) (CP_A1.fourier quadruple g.B 1)) = v := by
    simp only [CP_A1.fourier,ζ,Fin.val_one,pow_one,map_sum,map_smulₛₗ,smul_eq_mul,g.disjoint,
      mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    rw [← mul_assoc,Complex.mul_conj',norm_pow,Complex.norm_I,one_pow]
    simp [v]
  rw [CP_A1.fourier, map_sum g.pair, LinearMap.sum_apply]
  simp only [ζ,Fin.val_one,pow_one,map_smul,LinearMap.smul_apply,smul_eq_mul]
  simp only [CP_A1.fourier,ζ,Fin.val_one,pow_one] at diag
  simp only [diag,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ,smul_eq_mul, v, top_chern hc,signedMass]
  have e : (4 : ℂ)^(2*n) = 4 * 4^(2*n-1) := by
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ 2*n)]
  rw [e]; push_cast; ring

theorem ordered_pull (g : OrderedData V z c) :
    g.pair g.fw g.fw = signedMass n := by
  have hv : g.top (volume n) = ((2*n).factorial : ℂ) * 2^(2*n) := by
    rw [g.product, volume_sum]
  rw [g.cup,w,wBar,detLine_mul,ζ_delta,map_smul,hv,smul_eq_mul]
  change (-(↑(m quadruple) : ℂ))^n * _ = _
  rw [neg_pow]
  norm_num only [m,Nat.cast_ofNat,signedMass]
  rw [pow_mul (2 : ℂ) 2 n, show (2 : ℂ)^2 = 4 by norm_num,
    two_mul n, pow_add]
  ring


theorem compare_intersections (hn : 0 < n) (g : OrderedData V z c) (hc : NormalChern n c) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ CP_A1.fourier quadruple g.B 1 = u • g.fw := by
  obtain ⟨x,hx⟩ := g.alternating_z
  obtain ⟨y,hy⟩ := g.alternating_w
  obtain ⟨v,hv⟩ := (finrank_le_one_iff (K := ℂ) (V := CharacterDet n)).mp (det_dimension n).le
  obtain ⟨a,ha⟩ := hv x
  obtain ⟨b,hb⟩ := hv y
  have hb0 : b ≠ 0 := by
    intro he
    have h := ordered_pull g
    rw [← hy, ← hb, he, zero_smul,map_zero,map_zero] at h
    exact signedMass_ne n (by simpa using h.symm)
  have eq : CP_A1.fourier quadruple g.B 1 = (a/b) • g.fw := by
    rw [← hx, ← hy, ← ha, ← hb, map_smul,map_smul,smul_smul,div_mul_cancel₀ _ hb0]
  refine ⟨a/b,?_,eq⟩
  have h := ordered_self hn g hc
  rw [eq,map_smul g.pair,LinearMap.smul_apply,map_smulₛₗ,ordered_pull,
    smul_eq_mul, smul_eq_mul, ← mul_assoc,Complex.mul_conj'] at h
  have e : (↑‖a/b‖ : ℂ)^2 = 1 := mul_right_cancel₀ (signedMass_ne n) (h.trans (one_mul _).symm)
  have e' : ‖a/b‖^2 = 1 := by exact_mod_cast e
  nlinarith [norm_nonneg (a/b)]

lemma ordered_projection (g : OrderedData V z c) :
    g.pair (CP_A1.fourier quadruple g.B 1) g.fw =
      ordered quadruple (CP_A1.fourier quadruple z 1) (factors (conj I) n) := by
  have hsum (x : Fin 4 → Middle n) (u : Fin (2*n) → Forms n) :
      test (∑ j, x j) u = ∑ j, test (x j) u := by
    simp [test_apply,Finset.sum_mul]
  rw [CP_A1.fourier,map_sum,LinearMap.sum_apply,ordered,CP_A1.fourier,hsum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul,g.projection,ordered,test_smul,mul_left_comm]

lemma lambda_factors (n : ℕ) : pull quadruple n ∘ factors (conj I) n =
    fun j => (1+I) • factors (conj I) n j := by
  funext j
  have h := factor_eigen quadruple _ (ζ_bar_poly quadruple) (n := n) j
  rw [eig,LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero,LinearMap.smul_apply,
    LinearMap.id_apply] at h
  change σStar quadruple n (factors (conj I) n j) = conj I • factors (conj I) n j at h
  rw [Function.comp_apply,pull,LinearMap.sub_apply,LinearMap.id_apply,h,
    Complex.conj_I,neg_smul,sub_neg_eq_add,add_smul,one_smul]


/-- Pullback by λ on the conjugate test determinant contributes (1+i)^d. -/
lemma lambda_test (n : ℕ) :
    ordered quadruple (w quadruple n) (factors (conj I) n) =
      (2*n).factorial * ((1+I)^(2*n) * ((-1)^n * 4^n)) := by
  have he := lambda_factors n
  rw [ordered,he,AlternatingMap.map_smul_univ,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  have hw : test (w quadruple n) (factors (conj I) n) = (-1)^n * 4^n := by
    have hi := integral_weil quadruple n
    norm_num only [m,Nat.cast_ofNat] at hi
    exact hi
  rw [hw]

/-- The unnormalised first Fourier coefficient. The projection formula
has a factorial on both sides. The λ pushforward has modulus 2^n on w. -/
theorem first_length (hn : 0 < n) (g : OrderedData V z c) (hc : NormalChern n c)
    {s : ℂ} (hs : CP_A1.fourier quadruple z 1 = s • w quadruple n) :
    ‖s‖ = 2^n := by
  obtain ⟨u,hu,he⟩ := compare_intersections hn g hc
  have h := ordered_projection g
  have ho : ordered quadruple (s • w quadruple n) (factors (conj I) n) =
      s * ordered quadruple (w quadruple n) (factors (conj I) n) := by
    rw [ordered,ordered,test_smul,mul_left_comm]
  rw [he,map_smul,LinearMap.smul_apply,smul_eq_mul,ordered_pull,hs,ho,lambda_test,
    signedMass,two_mul n, pow_add] at h
  have eq : u * 4^n = s * (1+I)^(2*n) := by
    apply mul_right_cancel₀ (show (-1 : ℂ)^n * 4^n * (2*n).factorial ≠ 0 from
      mul_ne_zero (mul_ne_zero (by simp) (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
    rw [two_mul n]
    linear_combination h
  have hI : ‖1+I‖ ^ 2 = 2 := by norm_num [Complex.sq_norm,Complex.normSq_apply]
  have hl := congrArg norm eq
  rw [norm_mul,hu,one_mul,norm_pow,norm_mul,norm_pow,pow_mul,hI,
    Complex.norm_ofNat,show (4 : ℝ) = 2*2 by norm_num,mul_pow] at hl
  exact mul_right_cancel₀ (by positivity : (2 : ℝ)^n ≠ 0) hl.symm

end Product

lemma quarter_length (hn : 2 ≤ n) {s : ℂ} (hs : ‖s‖ = 2^n) :
    ‖s/4‖ = 2^(n-2) := by
  rw [norm_div,hs,Complex.norm_ofNat,div_eq_iff (by norm_num : (4 : ℝ) ≠ 0),
    show (4 : ℝ) = 2^2 by norm_num, ← pow_add, Nat.sub_add_cancel hn]

/-! ## Integral period and determination of the shift -/

local notation "ι" => ExteriorAlgebra.ι ℂ

lemma theta_quad (z : ℂ) (hz : z^2 = -1) (n : ℕ) :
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
    simp only [a,b,map_add,map_smul,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,
      smul_add,smul_smul,← sq,hz]
    module
  norm_num only [p,q,traceCoeff,Int.cast_add,Int.cast_one,Int.cast_zero,Int.cast_neg,
    neg_zero,add_zero,zero_add,zero_smul,one_smul]
  rw [he,sub_mul,ι_mul_ι_swap (xb i) a,neg_mul,mul_assoc,ha,smul_mul_assoc,mul_assoc,hb]
  simp

lemma period_formula (hn : 0 < n) (s t : ℂ) :
    meet (sheet quadruple n s t 0) (wBar quadruple n) = s * ((-1)^n * 4^n) := by
  have ha : meet (A quadruple n) (wBar quadruple n) = 0 := by
    change integrate n (divided _ _ * (detLine (conj I) n : Coh n)) = _
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [divided,smul_mul_assoc,pow_succ,mul_assoc,theta_quad _ (by simp),mul_zero,smul_zero,map_zero]
  have hz : meet (wBar quadruple n) (wBar quadruple n) = 0 := by
    simp [meet,wBar,detLine_mul,zero_pow hn.ne']
  have hw : meet (w quadruple n) (wBar quadruple n) = (-1)^n * 4^n := by
    simpa [meet,m] using integral_weil quadruple n
  have add (x y u : Middle n) : meet (x+y) u = meet x u + meet y u := by
    simp [meet,add_mul]
  have mul (a : ℂ) (x y : Middle n) : meet (a • x) y = a * meet x y := by simp [meet]
  simp only [sheet,Fin.val_zero,pow_zero,one_mul,add,mul,ha,hz,hw,mul_zero,zero_add,add_zero]

theorem period_phase (hn : 2 ≤ n) {s t : ℂ}
    (hz : (sheet quadruple n s t 0 : Coh n) ∈ HZ n (2*n))
    (hs : ‖s‖ = 2^(n-2)) :
    (∃ a : GaussianInt, (a : ℂ) = meet (sheet quadruple n s t 0) (wBar quadruple n) ∧
      ‖(a : ℂ)‖ = 2^(n-2)*4^n) ∧
    t = conj s ∧ ∃ j : Fin 4, s = I ^ j.val * 2^(n-2) := by
  obtain ⟨ht,u,v,he⟩ := integral_phase hn hz
  have h4 : (4 : ℂ)^n = 2 * 2^(2*n-1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2*n),pow_mul]
    norm_num
  have e : s * 4^n = (((2 : ℤ)^(2*n-1)*u : ℤ) : ℂ) + (((2 : ℤ)^(2*n-1)*v : ℤ) : ℂ)*I := by
    push_cast
    rw [h4]
    linear_combination (2 : ℂ)^(2*n-1)*he
  have hm : ‖s * 4^n‖ = 2^(n-2)*4^n := by simp [norm_pow,hs]
  refine ⟨?_,ht,?_⟩
  · let a : GaussianInt := ⟨(2 : ℤ)^(2*n-1)*u, (2 : ℤ)^(2*n-1)*v⟩
    have ha : (a : ℂ) = s * 4^n := by rw [GaussianInt.toComplex_def]; exact e.symm
    refine ⟨(-1)^n*a,?_,?_⟩
    · rw [map_mul,map_pow,map_neg,map_one,ha,period_formula (by omega)]
      ring
    · rw [map_mul,map_pow,map_neg,map_one,ha,norm_mul,norm_pow,norm_neg,norm_one,one_pow,
        one_mul,hm]
  · have hp : ‖s * 4^n‖ = 2^(n-2+2*n) := by rw [hm,pow_add,pow_mul]; norm_num
    obtain ⟨j,hj⟩ := gaussian_phase _ ⟨_,_,e⟩ hp
    rw [pow_add,pow_mul,show (2 : ℂ)^2 = 4 by norm_num, ← mul_assoc] at hj
    exact ⟨j,mul_right_cancel₀ (by norm_num : (4 : ℂ)^n ≠ 0) hj⟩

/-! ## A realization of the ordered intersection data

This is a consistency check over the marked lattices, independent of any
curve. It also fixes the phase i^n in the ordered projection on the chosen
sheet at the origin. The polynomial model does not construct a geometric
normal bundle. -/

def canonicalSheets (n : ℕ) : Fin 4 → Middle n :=
  sheet quadruple n (2^(n-2)) (2^(n-2))

lemma canonical_integral (hn : 2 ≤ n) (j : Fin 4) :
    (canonicalSheets n j : Coh n) ∈ HZ n (2*n) := by
  have h : Q n (-j) ∈ generated (Q n) := AddSubgroup.subset_closure
    (Set.mem_insert_of_mem _ ⟨-j,rfl⟩)
  rw [generated_eq hn] at h
  have hx : Q n (-j) ∈ L quadruple n := by
    rw [← coords_range hn]
    obtain ⟨x,_,he⟩ := h
    exact ⟨x,he⟩
  rw [Q_reversal,neg_neg] at hx
  exact hx.2

def sheetMass (n : ℕ) : ℂ := 4^(2*n-1) * (2*n).factorial * (-1)^n

lemma canonical_projection (hn : 2 ≤ n) (j : Fin 4) :
    ordered quadruple (canonicalSheets n j) (factors (conj I) n) =
      sheetMass n * (I ^ n * conj I ^ j.val) := by
  have he : pull quadruple n ∘ factors (conj I) n =
      fun i => (1+I) • factors (conj I) n i := lambda_factors n
  let s := conj I ^ j.val * 2^(n-2)
  let t := I ^ j.val * 2^(n-2)
  have eq : canonicalSheets n j = sheet quadruple n s t 0 := by
    simp only [canonicalSheets,sheet,Fin.val_zero,pow_zero,one_mul,ζ,s,t]
  have e : test (canonicalSheets n j) (factors (conj I) n) = s * ((-1)^n * 4^n) := by
    rw [eq]; exact period_formula (by omega) s t
  have hI : (1+I)^(2*n) = (2 : ℂ)^n * I ^ n := by
    rw [pow_mul,show (1+I)^2 = 2*I by linear_combination Complex.I_sq,mul_pow]
  have hp : (2 : ℂ)^n * 2^(n-2) * 4^n = 4^(2*n-1) := by
    rw [← pow_add,show n+(n-2) = 2*(n-1) by omega,pow_mul,show (2 : ℂ)^2 = 4 by norm_num,
      ← pow_add,show n-1+n = 2*n-1 by omega]
  rw [ordered,he,AlternatingMap.map_smul_univ,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul,e,hI,sheetMass,← hp]
  unfold s
  ring

abbrev Plane4 := Fin 4 → ℂ

def orthogonal (n : ℕ) : Plane4 →ₗ[ℂ] Plane4 →ₛₗ[starRingEnd ℂ] ℂ where
  toFun v :=
    { toFun := fun u => ∑ j, v j * (sheetMass n * conj (u j))
      map_add' := by intros; simp [mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro a u
        simp only [Pi.smul_apply,smul_eq_mul,map_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intros; ring }
  map_add' := by
    intro x y
    ext u
    simp [add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro a x
    ext u
    simp [Finset.mul_sum,mul_assoc]

def unitSheet (i : Fin 4) : Plane4 := Pi.single i 1

lemma orthogonal_unit (n : ℕ) (i : Fin 4) (u : Plane4) :
    orthogonal n (unitSheet i) u = sheetMass n * conj (u i) := by
  change (∑ j, (Pi.single i 1 : Plane4) j * (sheetMass n * conj (u j))) = _
  simp [Pi.single_apply,ite_mul]

def orderedW (n : ℕ) : Plane4 := conj I ^ n • CP_A1.fourier quadruple unitSheet 1

lemma orderedW_apply (n : ℕ) (j : Fin 4) :
    orderedW n j = conj I ^ n * I ^ j.val := by
  simp [orderedW,CP_A1.fourier,ζ,Finset.sum_apply,unitSheet,Pi.single_apply,mul_ite]


lemma orderedW_self (hn : 0 < n) :
    orthogonal n (orderedW n) (orderedW n) = signedMass n := by
  have h (j : Fin 4) : orderedW n j * (sheetMass n * conj (orderedW n j)) = sheetMass n := by
    rw [mul_left_comm,Complex.mul_conj',orderedW_apply]
    simp [norm_pow]
  change (∑ j, orderedW n j * (sheetMass n * conj (orderedW n j))) = _
  simp only [h]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ,smul_eq_mul,sheetMass,signedMass]
  have e : (4 : ℂ)^(2*n) = 4 * 4^(2*n-1) := by
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ 2*n)]
  rw [e]; push_cast; ring

/-- Every n ≥ 2 admits ordered *algebraic* data. No hypotheses on a
geometric normal bundle or on the existence of cycles enter this witness. -/
theorem ordered_model (hn : 2 ≤ n) :
    NormalChern n (fun k => (-1)^k) ∧
      Nonempty (OrderedData Plane4 (canonicalSheets n) (fun k => (-1)^k)) := by
  let e := exteriorPower.ιMulti ℂ (2*n) (Pi.basisFun ℂ (Fin (2*n)))
  have he : e ≠ 0 := ιMulti_basis_ne_zero (Pi.basisFun ℂ _)
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℂ he
  let alt := f.smulRight (CP_A1.fourier quadruple unitSheet 1)
  have ha : alt e = CP_A1.fourier quadruple unitSheet 1 := by simp [alt,hf]
  let top : Dual ℂ (Coh n) := (((2*n).factorial : ℂ)*2^(2*n)) • integrate n
  refine ⟨⟨pow_zero _,fun k _ => by change (-1 : ℂ)^(k+1) + (-1)^k = 0; rw [pow_succ]; ring⟩, ⟨{
    tests := sheet_lift_tests quadruple (by omega) _ _
    integral := canonical_integral hn
    B := unitSheet
    fw := orderedW n
    pair := orthogonal n
    alt := alt
    alternating_z := ⟨e,ha⟩
    alternating_w := ⟨conj I ^ n • e,by rw [map_smul,ha]; rfl⟩
    disjoint := ?_
    top := top
    product := ?_
    cup := ?_
    projection := ?_ }⟩⟩
  · intro i j
    rw [orthogonal_unit]
    by_cases h : i = j <;> simp [unitSheet,h,sheetMass]
  · rw [volume_sum]
    simp [top]
  · unfold top
    rw [orderedW_self (by omega),LinearMap.smul_apply,
      integral_weil,smul_eq_mul]
    norm_num only [m,Nat.cast_ofNat,signedMass]
    rw [pow_mul (2 : ℂ) 2 n,show (2 : ℂ)^2 = 4 by norm_num,two_mul n,pow_add]
    ring
  · intro j
    rw [canonical_projection hn,orthogonal_unit,orderedW_apply,map_mul,map_pow,map_pow,
      starRingEnd_self_apply]


lemma shift_sheet (n : ℕ) (k j : Fin 4) :
    sheet quadruple n (I ^ k.val * 2^(n-2)) (conj (I ^ k.val * 2^(n-2))) (k-j) =
      Q n j := by
  have e : conj I ^ (k-j).val * I ^ k.val = I ^ j.val := by
    have h (l : Fin 4) : conj I ^ l.val = I ^ (-l : Fin 4).val := by
      rw [← I_rev (-l),neg_neg]
    rw [h, ← I_add, show -(k-j)+k = j by abel]
  have e' := congrArg (conj : ℂ →+* ℂ) e
  simp only [map_mul,map_pow,starRingEnd_self_apply] at e'
  rw [sheet, Q_formula,(quadruple_coefficients n).2]
  simp only [ζ,map_mul,map_pow,map_ofNat,← mul_assoc,e,e']
  module

/-- In the CP-A1 indexing one reverses the order and translates the origin.
The phase is deduced from the period, never prescribed by the input. -/
theorem identify_quadruple {V : Type} [AddCommGroup V] [Module ℂ V]
    (hn : 2 ≤ n) {z : Fin 4 → Middle n} {c : ℕ → ℂ}
    (g : OrderedData V z c) (hc : NormalChern n c) :
    ∃ k : Fin 4, ∀ j : Fin 4, z (k-j) = Q n j := by
  have hn' : 0 < n := by omega
  obtain ⟨⟨s,hs⟩,⟨t,ht⟩⟩ := primitive_lines g.tests
  have hz := inverse_quad hn' g.tests hs ht
  have h₀ := g.integral 0
  rw [hz] at h₀
  obtain ⟨_,he,k,hk⟩ := period_phase hn h₀ (quarter_length hn (first_length hn' g hc hs))
  exact ⟨k,fun j => by rw [hz,he,hk,shift_sheet]⟩

lemma generated_shift {z : Fin 4 → Middle n} {k : Fin 4} (h : ∀ j, z (k-j) = Q n j) :
    generated z = generated (Q n) := by
  have e : Set.range z = Set.range (Q n) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨k-i,by rw [← h,sub_sub_cancel]⟩
    · rintro ⟨j,rfl⟩
      exact ⟨k-j,h j⟩
  rw [generated,generated,e]

/-- Theorem 7.1 in the marked exterior lattice. The first clauses are
unconditional, including the index of the concrete representatives.
The last clause applies the same result to ordered geometric inputs. -/
theorem theorem_7_1_ramification_and_index (hn : 2 ≤ n) :
    (Prime (⟨1,1⟩ : GaussianInt) ∧
      (2 : GaussianInt) = (⟨0,-1⟩ : GaussianInt) * (⟨1,1⟩ : GaussianInt)^2 ∧
      IsUnit (⟨0,-1⟩ : GaussianInt)) ∧
    (∀ k x y, (x : ℤ)^2 + (y : ℤ)^2 = 4^(k : ℕ) →
      ∃ j : Fin 4, (x : ℂ) + y*I = I ^ j.val * 2^k) ∧
    (NormalChern n (fun k => (-1)^k) ∧
      Nonempty (OrderedData Plane4 (canonicalSheets n) (fun k => (-1)^k))) ∧
    (∀ j : Fin 4, Q n j = (4 : ℂ)^(n-1) • A quadruple n + (2 : ℂ)^(n-2) •
      (I ^ j.val • w quadruple n + conj I ^ j.val • wBar quadruple n)) ∧
    (∀ j : Fin 4, Q n j = sheet quadruple n (2^(n-2)) (2^(n-2)) (-j)) ∧
    ((coords n).range : Set (Middle n)) = L quadruple n ∧
    generated (Q n) = (residues (2^(n-1))).ker.map (coords n) ∧
    (generated (Q n)).relIndex (coords n).range = 2^(2*n-2) ∧
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (z : Fin 4 → Middle n) (c : ℕ → ℂ),
      OrderedData V z c → NormalChern n c →
        (∃ k : Fin 4, ∀ j : Fin 4, z (k-j) = Q n j) ∧
        (generated z).relIndex (coords n).range = 2^(2*n-2) := by
  refine ⟨two_ramifies,gaussian_descent,ordered_model hn,Q_formula n,Q_reversal n,coords_range hn,
    generated_eq hn,index_Q hn,?_⟩
  intro V _ _ z c g hc
  obtain ⟨k,h⟩ := identify_quadruple hn g hc
  exact ⟨⟨k,h⟩,by rw [generated_shift h,index_Q hn]⟩

-- Fix the real scalar action throughout, including the topology and hulls.
local instance realModule (n : ℕ) : Module ℝ (Middle n) :=
  Module.restrictScalars ℝ ℂ (Middle n)
local instance realAct (n : ℕ) : SMul ℝ (Middle n) :=
  (realModule n).toSMul

/-! ## Real cohomology coordinates and the cyclotomic action -/

def realize (c : Cover) (n : ℕ) : ℝ × ℂ →ₗ[ℝ] Middle n where
  toFun p := (p.1 : ℂ) • A c n + p.2 • w c n + conj p.2 • wBar c n
  map_add' := by
    intros
    simp only [Prod.fst_add,Prod.snd_add,Complex.ofReal_add,map_add]
    module
  map_smul' := by
    intro u x
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Complex.ofReal_mul,RingHom.id_apply,
      map_mul,Complex.conj_ofReal,← Complex.coe_smul]
    module

lemma realize_apply (c : Cover) (n : ℕ) (t : ℝ) (u : ℂ) :
    realize c n (t,u) = (t : ℂ) • A c n + u • w c n + conj u • wBar c n := rfl

lemma realize_injective (c : Cover) (hn : 2 ≤ n) : Function.Injective (realize c n) := by
  have e (t : ℝ) (u : ℂ) : realize c n (t,u) =
      frame c n t (u+conj u) (ζ c*u+conj (ζ c)*conj u) := by
    rw [realize_apply,w_expand,wBar_expand,frame]
    module
  rintro ⟨t,u⟩ ⟨s,v⟩ h
  rw [e,e] at h
  obtain ⟨h₁,h₂,h₃⟩ := frame_injective c hn h
  refine Prod.ext (Complex.ofReal_injective h₁) ?_
  change u = v
  apply mul_left_cancel₀ (sub_ne_zero.mpr (ζ_diff c))
  linear_combination conj (ζ c)*h₂ - h₃

/-- The order ℤ[ζ] as a subring of ℂ. -/
def order (c : Cover) := Subring.closure ({ζ c} : Set ℂ)

lemma zeta_mem (c : Cover) : ζ c ∈ order c := Subring.subset_closure (Set.mem_singleton _)

lemma zeta_im (c : Cover) : (ζ c).im ≠ 0 :=
  fun h => ζ_diff c (Complex.conj_eq_iff_im.mpr h)

def scalar (c : Cover) (x y : ℤ) : ℂ := x + (y : ℂ)*ζ c

lemma order_pair (c : Cover) (a : ℂ) (ha : a ∈ order c) :
    ∃ x y : ℤ, a = scalar c x y := by
  unfold order at ha
  induction ha using Subring.closure_induction with
  | mem a h =>
    obtain rfl : a = ζ c := h
    exact ⟨0,1,by simp [scalar]⟩
  | zero => exact ⟨0,0,by simp [scalar]⟩
  | one => exact ⟨1,0,by simp [scalar]⟩
  | add a b _ _ ha hb =>
    obtain ⟨x,y,rfl⟩ := ha
    obtain ⟨u,v,rfl⟩ := hb
    exact ⟨x+u,y+v,by unfold scalar; push_cast; ring⟩
  | neg a _ ha =>
    obtain ⟨x,y,rfl⟩ := ha
    exact ⟨-x,-y,by unfold scalar; push_cast; ring⟩
  | mul a b _ _ ha hb =>
    obtain ⟨x,y,rfl⟩ := ha
    obtain ⟨u,v,rfl⟩ := hb
    refine ⟨x*u-y*v,x*v+y*u-traceCoeff c*y*v,?_⟩
    unfold scalar
    push_cast
    linear_combination (y : ℂ)*v * ζ_poly c

def action (c : Cover) (n : ℕ) (x y : ℤ) : Module.End ℂ (Forms n) :=
  (x : ℂ) • LinearMap.id + (y : ℂ) • σStar c n

lemma scalar_norm (c : Cover) (x y : ℤ) :
    (↑‖scalar c x y‖ : ℂ)^2 = (x : ℂ)^2 - traceCoeff c*x*y + (y : ℂ)^2 := by
  rw [← Complex.mul_conj',scalar,map_add,map_mul,map_intCast,map_intCast,ζ_conj]
  linear_combination -(y : ℂ)^2 * ζ_poly c

lemma action_theta (c : Cover) (n : ℕ) (x y : ℤ) :
    ExteriorAlgebra.map (action c n x y) (θ c n : Coh n) =
      (↑‖scalar c x y‖ : ℂ)^2 • (θ c n : Coh n) := by
  have hi (u : Forms n) :
      ExteriorAlgebra.map (action c n x y) (ι u) = ι (action c n x y u) := by
    simp [ExteriorAlgebra.map]; rfl
  rw [theta_blocks,map_sum,Finset.smul_sum,scalar_norm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_add,map_mul,hi,map_smul]
  cases c <;>
    norm_num [action,xa,xb,ya,yb,σStar,p,q,traceCoeff,add_mul,mul_add,sub_mul,mul_sub,
      smul_mul_assoc,mul_smul_comm] <;> module


lemma action_A (c : Cover) (n : ℕ) (x y : ℤ) :
    exteriorPower.map (2*n) (action c n x y) (A c n) =
      (↑‖scalar c x y‖ : ℂ)^(2*n) • A c n := by
  let F := action c n x y
  have he : (Middle n).subtype.comp (exteriorPower.map (2*n) F) =
      (ExteriorAlgebra.map F).toLinearMap.comp (Middle n).subtype := by
    apply LinearMap.ext_on (exteriorPower.ιMulti_span ℂ _ _)
    rintro _ ⟨v,rfl⟩
    rw [LinearMap.comp_apply,exteriorPower.map_apply_ιMulti]
    exact (ExteriorAlgebra.map_apply_ιMulti F v).symm
  apply Subtype.ext
  refine (LinearMap.congr_fun he (A c n)).trans ?_
  change ExteriorAlgebra.map (action c n x y) (divided (θ c n) n) =
    (↑‖scalar c x y‖ : ℂ)^(2*n) • divided (θ c n) n
  rw [divided,map_smul,map_pow,action_theta,smul_pow,pow_mul,smul_comm]

lemma action_det (c : Cover) (n : ℕ) (x y : ℤ) (u : ℂ)
    (hu : u^2 + (traceCoeff c : ℂ)*u + 1 = 0) :
    exteriorPower.map (2*n) (action c n x y) (detLine u n) =
      ((x : ℂ) + (y : ℂ)*u)^(2*n) • detLine u n := by
  have he : action c n x y ∘ factors u n =
      fun i => ((x : ℂ) + (y : ℂ)*u) • factors u n i := by
    funext i
    have h := factor_eigen c u hu (n := n) i
    rw [eig,LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero,LinearMap.smul_apply,
      LinearMap.id_apply] at h
    rw [Function.comp_apply,action,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.smul_apply,LinearMap.id_apply,h,smul_smul,add_smul]
  rw [detLine,exteriorPower.map_apply_ιMulti,he,AlternatingMap.map_smul_univ,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]

lemma phase_scale (a : ℂ) (ha : a ≠ 0) (n : ℕ) :
    (↑‖a‖ : ℂ)^(2*n) * (a / conj a)^n = a^(2*n) := by
  have hb : conj a ≠ 0 := by simpa using ha
  rw [pow_mul,pow_mul,← mul_pow,← Complex.mul_conj',sq]
  congr 1
  field_simp

theorem pullback_formula (c : Cover) (n : ℕ) (x y : ℤ) (ha : scalar c x y ≠ 0)
    (t : ℝ) (u : ℂ) :
    exteriorPower.map (2*n) (action c n x y) (realize c n (t,u)) =
      ‖scalar c x y‖^(2*n) •
        realize c n (t, (scalar c x y / conj (scalar c x y))^n * u) := by
  let a := scalar c x y
  have hw : exteriorPower.map (2*n) (action c n x y) (w c n) =
      a^(2*n) • w c n := action_det c n x y _ (ζ_poly c)
  have hb : exteriorPower.map (2*n) (action c n x y) (wBar c n) =
      conj a ^(2*n) • wBar c n := by
    simpa only [wBar,a,scalar,map_add,map_mul,map_intCast] using
      action_det c n x y _ (ζ_bar_poly c)
  have h := phase_scale a ha n
  have h' := congrArg (conj : ℂ →+* ℂ) h
  have cast_smul (r : ℝ) (v : Middle n) : r • v = (r : ℂ) • v := by
    exact (Complex.coe_smul r v).symm
  rw [realize_apply,realize_apply,map_add,map_add,map_smul,map_smul,map_smul,
    action_A,hw,hb,cast_smul,Complex.ofReal_pow]
  change (t : ℂ) • (↑‖a‖ : ℂ)^(2*n) • A c n + u • a^(2*n) • w c n +
    conj u • conj a ^(2*n) • wBar c n = (↑‖a‖ : ℂ)^(2*n) •
      ((t : ℂ) • A c n + ((a / conj a)^n * u) • w c n +
        conj ((a / conj a)^n * u) • wBar c n)
  rw [map_mul,smul_add,smul_add,smul_comm (t : ℂ)]
  simp only [map_mul,map_pow,Complex.conj_ofReal] at h'
  rw [smul_smul _ _ (w c n),smul_smul _ _ (wBar c n)]
  simp only [map_pow,smul_smul,← mul_assoc,h,h']
  module


/-- The pullback, its degree on top cohomology and the modulus on
the w-line. This independently checks the factor removed by the
projection formula in the ordered computation. -/
theorem lambda_normalization (n : ℕ) :
    ExteriorAlgebra.map (pull quadruple n) (volume n) =
      (2 : ℂ)^(2*n) • volume n ∧
    exteriorPower.map (2*n) (pull quadruple n) (w quadruple n) =
      (1-I)^(2*n) • w quadruple n ∧
    ‖(1-I)^(2*n)‖ = (2 : ℝ)^n ∧
    (2 : ℝ)^(2*n) / ‖(1-I)^(2*n)‖ = (2 : ℝ)^n := by
  have hl : pull quadruple n = action quadruple n 1 (-1) := by
    ext u
    simp [pull,action,sub_eq_add_neg,neg_smul]
  have he : (↑‖scalar quadruple 1 (-1)‖ : ℂ)^2 = 2 := by
    rw [scalar_norm]; norm_num [traceCoeff]
  have hv : divided (θ quadruple n) (2*n) = volume n := by
    simpa using top_power quadruple n
  have hl' : ‖(1-I)^(2*n)‖ = (2 : ℝ)^n := by
    have hi : ‖1-I‖^2 = 2 := by norm_num [Complex.sq_norm,Complex.normSq_apply]
    rw [norm_pow,pow_mul,hi]
  rw [hl]
  refine ⟨?_,?_,hl',?_⟩
  · rw [← hv,divided,map_smul,map_pow,action_theta,he,smul_pow,smul_comm]
  · simpa [w,ζ,sub_eq_add_neg] using action_det quadruple n 1 (-1) _ (ζ_poly quadruple)
  · rw [hl',two_mul,pow_add,mul_div_cancel_right₀ _ (by positivity)]

/-! ## Section 8. Calibration and positivity -/

def scale (c : Cover) (n : ℕ) : ℝ := Real.sqrt ((m c : ℝ)^n / (χ c n : ℝ))

lemma scale_triple (n : ℕ) : scale triple n = 1 := by
  simp [scale,m]

lemma scale_quad (n : ℕ) : scale quadruple n = 2^n := by
  have e : (4 : ℝ)^n = ((2 : ℝ)^n)^2 := by rw [pow_right_comm]; norm_num
  simp [scale,m,e,Real.sqrt_sq (by positivity : 0 ≤ (2 : ℝ)^n)]

lemma scale_pos (c : Cover) (n : ℕ) : 0 < scale c n := by
  cases c
  · rw [scale_triple]; exact one_pos
  · rw [scale_quad]; positivity

def height : Cover → ℕ → ℝ
  | triple, _ => 1/3
  | quadruple, n => 4^(n-1)

def seed : Cover → ℕ → ℂ
  | triple, n => coeff n 0
  | quadruple, n => 2^(n-2)

def representative : (c : Cover) → (n : ℕ) → Middle n
  | triple, n => Z n 0
  | quadruple, n => Q n 0

lemma representative_eq (c : Cover) (n : ℕ) :
    representative c n = realize c n (height c n,seed c n) := by
  cases c
  · rfl
  · rw [representative,Q_formula,realize_apply,height,seed]
    simp only [Fin.val_zero,pow_zero,one_smul,map_pow,map_ofNat,
      Complex.ofReal_pow,Complex.ofReal_ofNat]
    module

lemma on_boundary (c : Cover) (hn : 2 ≤ n) :
    height c n = scale c n * ‖seed c n‖ ∧ 0 < height c n := by
  cases c
  · rw [height,scale_triple,seed,coeff_norm]; norm_num
  · rw [height,scale_quad,seed,norm_pow,Complex.norm_ofNat]
    refine ⟨?_,by positivity⟩
    rw [← pow_add,show n+(n-2) = 2*(n-1) by omega,pow_mul]
    norm_num

/-- Coordinate form of the Gram computation on resolutions, with common
normalization cancelled in the off-diagonal. The norm of the coframe
factor b is fixed by comparing the *squared* absolute pairings. -/
def HasRestriction (c : Cover) (n : ℕ) (t : ℝ) (u : ℂ) : Prop :=
  ∃ (r : ℕ) (x y : Fin r → ℂ) (b : ℂ),
    ‖b‖^2 * (4^n * (χ c n : ℝ)) = (m c : ℝ)^n ∧
    SH_G1.gram x y = SH_G1.block t (b * conj u * 2^n)

lemma restriction_bound (c : Cover) {t : ℝ} {u : ℂ} (h : HasRestriction c n t u) :
    scale c n * ‖u‖ ≤ t := by
  obtain ⟨r,x,y,b,hb,hg⟩ := h
  have hχ : (χ c n : ℝ) ≠ 0 := by cases c <;> simp
  have hs : scale c n = ‖b‖ * 2^n := by
    rw [scale,← hb,← mul_assoc,mul_div_cancel_right₀ _ hχ]
    have he : (4 : ℝ)^n = ((2 : ℝ)^n)^2 := by rw [pow_right_comm]; norm_num
    rw [he,← mul_pow,Real.sqrt_sq (by positivity)]
  have hp := SH_G1.gram_psd x y
  rw [hg] at hp
  have hh := (SH_G1.hermitian_form_psd_of_effective hp).1
  rw [norm_mul,norm_mul,Complex.norm_conj,norm_pow,Complex.norm_ofNat,mul_right_comm] at hh
  rwa [hs]

/-- Integral, unnormalised pullbacks. No positive scalar multiples or
limits are included at this stage. -/
def pullbacks (c : Cover) (n : ℕ) : Set (Middle n) :=
  {v | ∃ x y : ℤ, scalar c x y ≠ 0 ∧
    v = exteriorPower.map (2*n) (action c n x y) (representative c n)}

def sector (c : Cover) (n : ℕ) : Set (Middle n) :=
  {v | ∃ (t : ℝ) (u : ℂ), v = (t : ℂ) • A c n + u • w c n + conj u • wBar c n ∧
    scale c n * ‖u‖ ≤ t}

def coframeClasses (c : Cover) (n : ℕ) : Set (Middle n) :=
  {v | ∃ (t : ℝ) (u : ℂ), v = realize c n (t,u) ∧ HasRestriction c n t u}

lemma coframe_le (c : Cover) (n : ℕ) : coframeClasses c n ⊆ sector c n := by
  rintro _ ⟨t,u,rfl,h⟩
  exact ⟨t,u,rfl,restriction_bound c h⟩


/-- Passing between the cohomology space and the three real coordinates.
There is no assumption that the ambient space has only three dimensions. -/
lemma sector_image (c : Cover) (hn : 2 ≤ n) :
    sector c n = realize c n '' (SH_G1.orbitCone (order c) n (height c n) (seed c n) :
      Set (ℝ × ℂ)) := by
  rw [SH_G1.effective_cone_eq _ _ (zeta_mem c) (zeta_im c) (by omega)
    (scale_pos c n) (on_boundary c hn).1 (on_boundary c hn).2]
  ext v
  constructor
  · rintro ⟨t,u,rfl,h⟩
    exact ⟨(t,u),h,rfl⟩
  · rintro ⟨⟨t,u⟩,h,rfl⟩
    exact ⟨t,u,rfl,h⟩

lemma pullbacks_le (c : Cover) (hn : 2 ≤ n) : pullbacks c n ⊆ sector c n := by
  rw [sector_image c hn, ← PointedCone.coe_map]
  rintro _ ⟨x,y,ha,rfl⟩
  rw [representative_eq, pullback_formula _ _ _ _ ha]
  apply PointedCone.smul_mem _ (by positivity)
  rw [← SetLike.mem_coe,PointedCone.coe_map]
  refine ⟨_,?_,rfl⟩
  apply subset_closure
  apply PointedCone.subset_hull
  have hm : scalar c x y ∈ order c := (order c).add_mem (intCast_mem _ x)
    ((order c).mul_mem (intCast_mem _ y) (zeta_mem c))
  exact ⟨_,⟨_,hm,ha,rfl⟩,rfl⟩

section Closure
variable [TopologicalSpace (Middle n)] [IsTopologicalAddGroup (Middle n)]
  [ContinuousSMul ℝ (Middle n)] [T2Space (Middle n)]

def closedCone (S : Set (Middle n)) : Set (Middle n) :=
  closure (PointedCone.hull ℝ S : Set (Middle n))

lemma upper_inclusion (c : Cover) (hn : 2 ≤ n) {S : Set (Middle n)}
    (hS : S ⊆ sector c n) : closedCone S ⊆ sector c n := by
  rw [sector_image c hn] at hS ⊢
  have he := LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.mpr (realize_injective c hn))
  refine closure_minimal ?_ (he.isClosedMap _ ?_)
  · rw [← PointedCone.coe_map] at hS ⊢
    exact Submodule.span_le.mpr hS
  · rw [SH_G1.orbitCone,PointedCone.coe_closure]
    exact isClosed_closure

lemma lower_inclusion (c : Cover) (hn : 2 ≤ n) {S : Set (Middle n)}
    (hS : pullbacks c n ⊆ S) : sector c n ⊆ closedCone S := by
  rw [sector_image c hn,SH_G1.orbitCone,PointedCone.coe_closure]
  have he := LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.mpr (realize_injective c hn))
  rw [← he.closure_image_eq]
  apply closure_mono
  apply Set.image_subset_iff.mpr
  change PointedCone.hull ℝ _ ≤ PointedCone.comap (realize c n) (PointedCone.hull ℝ S)
  apply Submodule.span_le.mpr
  rintro _ ⟨p,⟨a,ha,ha0,rfl⟩,rfl⟩
  obtain ⟨x,y,rfl⟩ := order_pair c a ha
  have h : exteriorPower.map (2*n) (action c n x y) (representative c n) ∈
      PointedCone.hull ℝ S := PointedCone.subset_hull (hS ⟨x,y,ha0,rfl⟩)
  rw [representative_eq,pullback_formula _ _ _ _ ha0] at h
  have hp : 0 < ‖scalar c x y‖^(2*n) := pow_pos (norm_pos_iff.mpr ha0) _
  have hh := PointedCone.smul_mem _ (inv_pos.mpr hp).le h
  rw [inv_smul_smul₀ hp.ne'] at hh
  exact hh

/-- The closed convex cone of the raw pullbacks alone already fills
the entire sector. This statement needs no geometric hypotheses. -/
theorem pullback_cone (c : Cover) (hn : 2 ≤ n) :
    closedCone (pullbacks c n) = sector c n :=
  Set.Subset.antisymm (upper_inclusion c hn (pullbacks_le c hn))
    (lower_inclusion c hn (Set.Subset.refl _))

end Closure


/-- Passing from the rational description of Lemma 6.1 to real classes
in the marked cohomology. -/
lemma rational_real (c : Cover) {v : Middle n}
    (h : v ∈ ℚ ∙ A c n ⊔ WQ c n) :
    ∃ (t : ℝ) (u : ℂ), v = realize c n (t,u) := by
  obtain ⟨t,b,d,rfl⟩ := (frame_rational c v).mp h
  let u := ((b : ℂ)*conj (ζ c) - d) / (conj (ζ c) - ζ c)
  have hu : (conj (ζ c) - ζ c)*u = (b : ℂ)*conj (ζ c) - d :=
    mul_div_cancel₀ _ (sub_ne_zero.mpr (ζ_diff c))
  have hv := congrArg (conj : ℂ →+* ℂ) hu
  simp only [map_sub,map_mul,map_ratCast,starRingEnd_self_apply] at hv
  have eb : u+conj u = b := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (ζ_diff c))
    linear_combination hu - hv
  have ed : ζ c*u + conj (ζ c)*conj u = d := by
    linear_combination conj (ζ c)*eb - hu
  refine ⟨t,u,?_⟩
  rw [realize_apply,w_expand,wBar_expand,Complex.ofReal_ratCast,frame,← eb,← ed]
  module

/-- A family of effective classes includes the geometric sheets before
their origin has been chosen. -/
inductive EffectiveLifts (n : ℕ) (S : Set (Middle n)) : Cover → Prop
  | three (z : Fin 3 → Middle n) (hz : ∀ j, z j ∈ S) (h : LiftGeometry z) :
      EffectiveLifts n S triple
  | four {V : Type} [AddCommGroup V] [Module ℂ V] (z : Fin 4 → Middle n)
      (hz : ∀ j, z j ∈ S) (cN : ℕ → ℂ) (g : OrderedData V z cN)
      (hc : NormalChern n cN) : EffectiveLifts n S quadruple

lemma effective_seed (c : Cover) (hn : 2 ≤ n) {S : Set (Middle n)}
    (h : EffectiveLifts n S c) : representative c n ∈ S := by
  cases h with
  | three z hz h =>
    obtain ⟨e,he⟩ := identify_lifts hn h
    simpa [representative,he] using hz (e.symm 0)
  | four z hz cN g hc =>
    obtain ⟨k,hk⟩ := identify_quadruple hn g hc
    rw [representative,← hk]
    exact hz _

/-- Geometric inputs for a very general member, expressed on the set
of actual cycle classes. No bound, boundary phase, density or closure
property of this set is assumed. -/
structure EffectiveGeometry (c : Cover) (n : ℕ) (S : Set (Middle n)) : Prop where
  hodge : ∀ v ∈ S, v ∈ ℚ ∙ A c n ⊔ WQ c n
  restriction : ∀ t u, realize c n (t,u) ∈ S → HasRestriction c n t u
  lifts : EffectiveLifts n S c
  pull : ∀ v ∈ S, ∀ x y : ℤ, scalar c x y ≠ 0 →
    exteriorPower.map (2*n) (action c n x y) v ∈ S

lemma effective_bounds (c : Cover) (hn : 2 ≤ n) {S : Set (Middle n)}
    (g : EffectiveGeometry c n S) :
    pullbacks c n ⊆ S ∧ S ⊆ coframeClasses c n := by
  constructor
  · rintro _ ⟨x,y,ha,rfl⟩
    exact g.pull _ (effective_seed c hn g.lifts) x y ha
  · intro v hv
    obtain ⟨t,u,rfl⟩ := rational_real c (g.hodge v hv)
    exact ⟨t,u,rfl,g.restriction t u hv⟩

section Corollary
variable [TopologicalSpace (Middle n)] [IsTopologicalAddGroup (Middle n)]
  [ContinuousSMul ℝ (Middle n)] [T2Space (Middle n)]

/-- Corollary 8.1. The first equality is for the orbit of a single
explicit class, with no geometric input. The second is for all effective
classes. The ambient space may carry any Hausdorff real vector topology. -/
theorem corollary_8_1_closed_effective_cone (c : Cover) (hn : 2 ≤ n) :
    closedCone (pullbacks c n) = sector c n ∧
    ∀ S : Set (Middle n), EffectiveGeometry c n S →
      closedCone S =
        {v | ∃ (t : ℝ) (u : ℂ), v = (t : ℂ) • A c n + u • w c n + conj u • wBar c n ∧
          Real.sqrt ((m c : ℝ)^n / (χ c n : ℝ)) * ‖u‖ ≤ t} := by
  refine ⟨pullback_cone c hn,?_⟩
  intro S g
  obtain ⟨hl,hu⟩ := effective_bounds c hn g
  exact Set.Subset.antisymm (upper_inclusion c hn (hu.trans (coframe_le c n)))
    (lower_inclusion c hn hl)

end Corollary

end Proofs.CyclicPryms.CP_A4
