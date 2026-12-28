import Proofs.CyclicPryms.CP_A1_SymplecticPfaffian
import Proofs.Shared.SH_G1_WirtingerWeil
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Cyclic Pryms — the middle lattice and the minimum degree

All exterior products use the integral marking of CP-A1. We work in the
complex exterior algebra, recording the integral subgroup in each degree
separately. Integration is only applied to products of classes of
complementary degrees, hence to degree 4n. Geometric inputs are separated
from the lattice computation.
-/

noncomputable section
open Module HodgeLean.Foundations.Symplectic
open Proofs.CyclicPryms.CP_A1 Proofs.Shared
open Proofs.CyclicPryms.CP_A1.Cover
open scoped ComplexConjugate ComplexOrder

namespace Proofs.CyclicPryms.CP_A2
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

variable {n k l : ℕ}


/-- The image of the integral exterior power. Generators are all ordered
wedges of the marked dual basis, repetitions allowed. -/
def HZ (n k : ℕ) : Submodule ℤ (Coh n) :=
  Submodule.span ℤ (Set.range (fun s : Fin k → Idx n =>
    ExteriorAlgebra.ιMulti ℂ k (basis n ∘ s)))

local notation "ι" => ExteriorAlgebra.ι ℂ

lemma hz_one (n : ℕ) : (1 : Coh n) ∈ HZ n 0 := by
  exact Submodule.subset_span ⟨Fin.elim0, by simp⟩

lemma hz_basis (i : Idx n) : ι (basis n i) ∈ HZ n 1 := by
  exact Submodule.subset_span ⟨fun _ => i, by simp [ExteriorAlgebra.ιMulti_succ_apply]⟩

lemma hz_mul {x y : Coh n} (hx : x ∈ HZ n k) (hy : y ∈ HZ n l) :
    x * y ∈ HZ n (k+l) := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h g => rw [add_mul]; exact (HZ _ _).add_mem h g
  | smul a _ _ h => rw [smul_mul_assoc]; exact (HZ _ _).smul_mem a h
  | mem _ h =>
    obtain ⟨s,rfl⟩ := h
    induction hy using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h g => rw [mul_add]; exact (HZ _ _).add_mem h g
    | smul a _ _ h => rw [mul_smul_comm]; exact (HZ _ _).smul_mem a h
    | mem _ g =>
      obtain ⟨t,rfl⟩ := g
      rw [ExteriorAlgebra.ιMulti_mul_ιMulti]
      apply Submodule.subset_span
      refine ⟨Fin.append s t, ?_⟩
      apply congrArg (ExteriorAlgebra.ιMulti ℂ (k+l))
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

lemma hz_smul {x : Coh n} (a : ℤ) (h : x ∈ HZ n k) : (a : ℂ) • x ∈ HZ n k := by
  rw [Int.cast_smul_eq_zsmul]
  exact (HZ _ _).smul_mem a h

lemma hz_three {x : Coh n} (h : x ∈ HZ n k) : (3 : ℂ) • x ∈ HZ n k := by
  simpa using hz_smul 3 h

/-- Reducing a product of linear factors at the two conjugate roots.
The third equation specializes at 1 modulo the value of the cyclotomic
polynomial there. It keeps track of the ramification at 3. -/
lemma descend {d : ℕ} (c : Cover) (x y : Fin d → Forms n)
    (hx : ∀ i, ι (x i) ∈ HZ n 1) (hy : ∀ i, ι (y i) ∈ HZ n 1) :
    let P := fun z : ℂ => ExteriorAlgebra.ιMulti ℂ d (fun i => x i + z • y i)
    ∃ b u r : Coh n, b ∈ HZ n d ∧ u ∈ HZ n d ∧ r ∈ HZ n d ∧
      P (ζ c) = b + ζ c • u ∧ P (conj (ζ c)) = b + conj (ζ c) • u ∧
      P 1 = b + u + (2 + (traceCoeff c : ℂ)) • r := by
  induction d with
  | zero => exact ⟨1,0,0,hz_one _,zero_mem _,zero_mem _,by simp,by simp,by simp⟩
  | succ d ih =>
    obtain ⟨b,u,r,hb,hu,hr,hz,hc,h1⟩ :=
      ih (x ∘ Fin.succ) (y ∘ Fin.succ) (fun i => hx _) (fun i => hy _)
    let X := ι (x 0)
    let Y := ι (y 0)
    let a : ℂ := traceCoeff c
    let b' := X*b - Y*u
    let u' := X*u + Y*b - a • (Y*u)
    let r' := (X+Y)*r + Y*u
    have hm {v w : Coh n} (hv : v ∈ HZ n 1) (hw : w ∈ HZ n d) :
        v*w ∈ HZ n (d+1) := by rw [add_comm]; exact hz_mul hv hw
    refine ⟨b',u',r', (HZ _ _).sub_mem (hm (hx _) hb) (hm (hy _) hu),
      (HZ _ _).sub_mem ((HZ _ _).add_mem (hm (hx _) hu) (hm (hy _) hb))
        (hz_smul _ (hm (hy _) hu)), (HZ _ _).add_mem
          (hm ((HZ _ _).add_mem (hx _) (hy _)) hr) (hm (hy _) hu), ?_⟩
    have step (z : ℂ) (hp : z^2 + a*z + 1 = 0)
        (he : ExteriorAlgebra.ιMulti ℂ d (fun i => x i.succ + z • y i.succ) =
          b + z • u) :
        ExteriorAlgebra.ιMulti ℂ (d+1) (fun i => x i + z • y i) = b' + z • u' := by
      rw [ExteriorAlgebra.ιMulti_succ_apply, map_add, map_smul]
      change (X + z • Y) * ExteriorAlgebra.ιMulti ℂ d
        (fun i => x i.succ + z • y i.succ) = _
      rw [he, add_mul, mul_add, smul_mul_assoc, mul_add, mul_smul_comm, mul_smul_comm,
        smul_add, smul_smul, ← sq, show z^2 = -a*z-1 by linear_combination hp]
      unfold b' u'
      module
    refine ⟨step _ (ζ_poly c) hz, step _ (ζ_bar_poly c) hc, ?_⟩
    dsimp only at h1 ⊢
    rw [ExteriorAlgebra.ιMulti_succ_apply, map_add, one_smul]
    change (X+Y) * ExteriorAlgebra.ιMulti ℂ d
      (fun i => x i.succ + (1 : ℂ) • y i.succ) = _
    simp only [Function.comp_apply] at h1
    rw [h1]
    unfold b' u' r' a
    simp only [mul_add, add_mul, mul_smul_comm]
    module



def D (c : Cover) (n : ℕ) : Middle n :=
  (conj (ζ c) - ζ c)⁻¹ • (wBar c n - w c n)

def B (c : Cover) (n : ℕ) : Middle n := w c n - ζ c • D c n

def WQ (c : Cover) (n : ℕ) : Submodule ℚ (Middle n) :=
  Submodule.span ℚ {B c n, D c n}

def L (c : Cover) (n : ℕ) : Set (Middle n) :=
  {x | x ∈ ℚ ∙ A c n ⊔ WQ c n ∧ (x : Coh n) ∈ HZ n (2*n)}

lemma w_expand (c : Cover) (n : ℕ) : w c n = B c n + ζ c • D c n :=
  (sub_add_cancel _ _).symm

lemma wBar_expand (c : Cover) (n : ℕ) :
    wBar c n = B c n + conj (ζ c) • D c n := by
  have h : (conj (ζ c) - ζ c) • D c n = wBar c n - w c n :=
    smul_inv_smul₀ (sub_ne_zero.mpr (ζ_diff c)) _
  unfold B
  calc
    _ = (conj (ζ c) - ζ c) • D c n + w c n := by rw [h,sub_add_cancel]
    _ = _ := by module

lemma BD_integral (c : Cover) (n : ℕ) :
    (B c n : Coh n) ∈ HZ n (2*n) ∧ (D c n : Coh n) ∈ HZ n (2*n) ∧
    ∃ r ∈ HZ n (2*n), (detLine 1 n : Coh n) =
      B c n + (D c n : Coh n) + (2 + (traceCoeff c : ℂ)) • r := by
  let x := interleave (xa (n := n)) xb
  let y := interleave (ya (n := n)) yb
  have hx (i) : ι (x i) ∈ HZ n 1 := by
    simp only [x, interleave, Function.comp_apply]
    cases interleaveIdx n i <;> exact hz_basis _
  have hy (i) : ι (y i) ∈ HZ n 1 := by
    simp only [y, interleave, Function.comp_apply]
    cases interleaveIdx n i <;> exact hz_basis _
  have H (z : ℂ) : (detLine z n : Coh n) =
      ExteriorAlgebra.ιMulti ℂ (2*n) (fun i => x i + z • y i) := by
    rw [detLine, exteriorPower.ιMulti_apply_coe]
    congr 1
    funext i
    simp only [x,y,factors,interleave,Function.comp_apply]
    cases interleaveIdx n i <;> rfl
  obtain ⟨b,u,r,hb,hu,hr,hz,hc,h1⟩ := descend c x y hx hy
  dsimp only at hz hc h1
  rw [← H] at hz hc h1
  have hd : (D c n : Coh n) = u := by
    rw [D, Submodule.coe_smul, Submodule.coe_sub, wBar, w, hz, hc, add_sub_add_left_eq_sub,
      show conj (ζ c) • u - ζ c • u = (conj (ζ c) - ζ c) • u by module, inv_smul_smul₀ (sub_ne_zero.mpr (ζ_diff c))]
  have he : (B c n : Coh n) = b := by
    rw [B, Submodule.coe_sub, Submodule.coe_smul, hd, w, hz, add_sub_cancel_right]
  rw [he, hd]
  exact ⟨hb,hu,r,hr,h1⟩


/-! ## Divided powers over the integers -/

lemma divided_step (t : ⋀[ℂ]^2 (Forms n)) (x y : Forms n) (s : ℂ) (k : ℕ) :
    divided (t + s • exteriorPower.ιMulti ℂ 2 ![x,y]) (k+1) =
    divided t (k+1) + s • (divided t k * (ι x * ι y)) := by
  let u := exteriorPower.ιMulti ℂ 2 ![x,y]
  have h : (↑(s • u) : Coh n) * ↑(s • u) = 0 := by
    rw [Submodule.coe_smul, smul_mul_assoc, mul_smul_comm, ιMulti_two_mul_self, smul_zero,
      smul_zero]
  have hk : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [divided, Submodule.coe_add, add_pow_of_sq_eq_zero (commute_two t _) h, smul_add]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul ℂ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hk, mul_one,
    Submodule.coe_smul, coe_ιMulti_two, mul_smul_comm, divided, smul_mul_assoc, smul_comm]

lemma divided_Z {d : ℕ} (e f : Fin d → Forms n)
    (he : ∀ i, ι (e i) ∈ HZ n 1) (hf : ∀ i, ι (f i) ∈ HZ n 1) (k : ℕ) :
    divided (sympVec e f) k ∈ HZ n (2*k) := by
  induction d generalizing k with
  | zero =>
    cases k with
    | zero => simpa [divided] using hz_one n
    | succ k => simp [divided, sympVec_zero]
  | succ d ih =>
    have step := ih (e ∘ Fin.castSucc) (f ∘ Fin.castSucc) (fun i => he i.castSucc) (fun i => hf i.castSucc)
    cases k with
    | zero => simpa [divided] using hz_one n
    | succ k =>
      have et : sympVec (K := ℂ) e f = sympVec (e ∘ Fin.castSucc) (f ∘ Fin.castSucc) +
          (1 : ℂ) • exteriorPower.ιMulti ℂ 2 ![e (Fin.last d), f (Fin.last d)] := by
        rw [sympVec, Fin.sum_univ_castSucc, one_smul]; rfl
      rw [et, divided_step, one_smul]
      have hxy := hz_mul (he (Fin.last d)) (hf (Fin.last d))
      have hm := hz_mul (step k) hxy
      exact (HZ n (2*(k+1))).add_mem (step (k+1)) hm

/-- Adding integral decomposable multiples of 3 to a form of rank at most
2n. The recursion avoids division by any factorial in the integer lattice. -/
def Good (n : ℕ) (t : ⋀[ℂ]^2 (Forms n)) (v : Coh n) : Prop :=
  (∀ k, ∃ y ∈ HZ n (2*k), divided t k = ((3 : ℂ)^(k-n)) • y) ∧
  ∃ y ∈ HZ n (2*n), divided t n = v + (3 : ℂ) • y

lemma good_add {d : ℕ} {t : ⋀[ℂ]^2 (Forms n)} {v : Coh n} (ht : Good n t v)
    (e f : Fin d → Forms n) (he : ∀ i, ι (e i) ∈ HZ n 1)
    (hf : ∀ i, ι (f i) ∈ HZ n 1) :
    Good n (t + (3 : ℂ) • sympVec e f) v := by
  induction d with
  | zero => simpa [sympVec_zero] using ht
  | succ d ih =>
    let u := t + (3 : ℂ) • sympVec (e ∘ Fin.castSucc) (f ∘ Fin.castSucc)
    have hu : Good n u v := ih (e ∘ Fin.castSucc) (f ∘ Fin.castSucc) (fun i => he i.castSucc) (fun i => hf i.castSucc)
    let x := e (Fin.last d)
    let y := f (Fin.last d)
    have hxy := hz_mul (he (Fin.last d)) (hf (Fin.last d))
    rw [sympVec, Fin.sum_univ_castSucc, smul_add, ← add_assoc]
    change Good n (u + (3 : ℂ) • exteriorPower.ιMulti ℂ 2 ![x,y]) v
    constructor
    · rintro (_|k)
      · exact ⟨1,hz_one _,by simp [divided]⟩
      obtain ⟨a,ha,ea⟩ := hu.1 (k+1)
      obtain ⟨b,hb,eb⟩ := hu.1 k
      rw [divided_step, ea, eb, smul_mul_assoc]
      by_cases h : k < n
      · rw [Nat.sub_eq_zero_of_le (by omega : k+1 ≤ n), Nat.sub_eq_zero_of_le h.le,
          pow_zero, one_smul, one_smul]
        exact ⟨_,(HZ _ _).add_mem ha (hz_three (hz_mul hb hxy)),(one_smul _ _).symm⟩
      · refine ⟨_, (HZ _ _).add_mem ha (hz_mul hb hxy), ?_⟩
        rw [smul_add, smul_smul, show k+1-n = k-n+1 by omega, pow_succ']
    · obtain ⟨a,ha,ea⟩ := hu.2
      cases n with
      | zero => exact ⟨a,ha,by simpa [divided] using ea⟩
      | succ n =>
        obtain ⟨b,hb,eb⟩ := hu.1 n
        refine ⟨_,(HZ _ _).add_mem ha (hz_mul hb hxy),?_⟩
        rw [divided_step, ea, eb, Nat.sub_eq_zero_of_le (Nat.le_succ _), pow_zero,
          one_smul, smul_add, add_assoc]


lemma theta_blocks (c : Cover) (n : ℕ) :
    (θ c n : Coh n) = ∑ i : Fin n,
      (ι (xa i) * ι ((p c : ℂ) • xb i + (q c : ℂ) • yb i) +
       ι (ya i) * ι ((q c : ℂ) • xb i + (p c : ℂ) • yb i)) := by
  rw [θ, sympVec, Submodule.coe_sum]
  let e := Sum.elim (xa (n := n)) ya
  let f := Sum.elim (fun i : Fin n => (p c : ℂ) • xb i + (q c : ℂ) • yb i)
    (fun i => (q c : ℂ) • xb i + (p c : ℂ) • yb i)
  let g := fun j => ι (e j) * ι (f j)
  simp only [coe_ιMulti_two]
  change ∑ i, g (reindexHalf n i) = _
  rw [Equiv.sum_comp, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  rfl

/-- Modulo 3 the block is -(xa+ya)∧(xb+yb). Its rank-one part on
each handle gives the determinant at 1, with sign (-1)^n. -/
lemma theta_good (n : ℕ) :
    Good n (θ triple n) (((-1 : ℂ)^n) • (detLine 1 n : Coh n)) := by
  let x := fun i : Fin n => xa i + ya i
  let y := fun i : Fin n => -(xb i + yb i)
  have hx (i) : ι (x i) ∈ HZ n 1 := by
    simp only [x,map_add]
    exact (HZ _ _).add_mem (hz_basis _) (hz_basis _)
  have hy (i) : ι (y i) ∈ HZ n 1 := by
    simp only [y,map_neg,map_add]
    exact (HZ _ _).neg_mem ((HZ _ _).add_mem (hz_basis _) (hz_basis _))
  have hd : divided (sympVec x y) n = ((-1 : ℂ)^n) • (detLine 1 n : Coh n) := by
    let z := fun i : Fin n => xb i + yb i
    have eq : sympVec (K := ℂ) x y = (-1 : ℂ) • sympVec x z := by
      apply Subtype.ext
      simp only [sympVec,Submodule.coe_sum,Submodule.coe_smul,coe_ιMulti_two,y,z,map_neg,
        mul_neg,Finset.sum_neg_distrib,neg_one_smul]
    rw [eq, divided, Submodule.coe_smul, smul_pow, smul_comm, ← divided,
      divided_top, detLine, exteriorPower.ιMulti_apply_coe]
    simp [factors, x, z]
  have h : Good n (sympVec x y) (((-1 : ℂ)^n) • (detLine 1 n : Coh n)) := by
    refine ⟨fun k => ?_, 0, zero_mem _, by simpa using hd⟩
    by_cases hk : k ≤ n
    · exact ⟨_,divided_Z x y hx hy k,by rw [Nat.sub_eq_zero_of_le hk, pow_zero, one_smul]⟩
    · refine ⟨0,zero_mem _,?_⟩
      rw [divided, ← coe_wedgePow, wedgePow_sympVec_eq_zero (by omega),
        ZeroMemClass.coe_zero, smul_zero, smul_zero]
  have ht : θ triple n = sympVec x y + (3 : ℂ) • sympVec xa xb +
      (3 : ℂ) • sympVec ya yb := by
    apply Subtype.ext
    rw [theta_blocks]
    simp only [Submodule.coe_add, Submodule.coe_smul, sympVec, Submodule.coe_sum,
      Finset.smul_sum, ← Finset.sum_add_distrib, coe_ιMulti_two]
    refine Finset.sum_congr rfl fun i _ => ?_
    norm_num [x,y,p,q,traceCoeff,map_add,map_smul,add_mul,mul_add,mul_smul_comm]
    module
  rw [ht]
  exact good_add (good_add h xa xb (fun _ => hz_basis _) (fun _ => hz_basis _))
    ya yb (fun _ => hz_basis _) (fun _ => hz_basis _)

lemma A_quad_integral (n : ℕ) : (A quadruple n : Coh n) ∈ HZ n (2*n) := by
  have ht : θ quadruple n = sympVec (interleave xa ya) (interleave xb yb) := by
    simp [θ, p, q, traceCoeff]
  change divided _ n ∈ _
  rw [ht]
  apply divided_Z <;> intro i <;> simp only [interleave,Function.comp_apply] <;>
    cases interleaveIdx n i <;> exact hz_basis _



/-! ## Integer minors of an exterior class -/

abbrev Target (k : ℕ) := Fin (2*k) → ℂ
abbrev AlgebraT (k : ℕ) := ExteriorAlgebra ℂ (Target k)
abbrev Pr (n k : ℕ) := Forms n →ₗ[ℂ] Target k

def whole (k : ℕ) : AlgebraT k :=
  ExteriorAlgebra.ιMulti ℂ (2*k) (Pi.basisFun ℂ (Fin (2*k)))

def X (i : Fin k) : Target k := Pi.basisFun ℂ _ ((reindexHalf k).symm (.inl i))
def Y (i : Fin k) : Target k := Pi.basisFun ℂ _ ((reindexHalf k).symm (.inr i))

lemma XY (k : ℕ) : interleave (X (k := k)) Y = ⇑(Pi.basisFun ℂ (Fin (2*k))) := by
  funext i
  have he : Sum.elim (X (k := k)) Y =
      (Pi.basisFun ℂ (Fin (2*k))) ∘ (reindexHalf k).symm := by
    funext j; cases j <;> rfl
  change Sum.elim X Y (reindexHalf k i) = _
  rw [he, Function.comp_apply, Equiv.symm_apply_apply]

lemma proj_ι (F : Pr n k) (x : Forms n) :
    ExteriorAlgebra.map F (ι x) = ι (F x) := by simp [ExteriorAlgebra.map]; rfl

lemma proj_multi (F : Pr n k) {d : ℕ} (x : Fin d → Forms n) :
    ExteriorAlgebra.map F (ExteriorAlgebra.ιMulti ℂ d x) =
      ExteriorAlgebra.ιMulti ℂ d (F ∘ x) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, map_mul, proj_ι, ih,
      ExteriorAlgebra.ιMulti_succ_apply]; rfl

def IsInt (s : ℂ) : Prop := ∃ z : ℤ, s = z

def IntegralPr (F : Pr n k) : Prop := ∀ i j, IsInt (F (basis n i) j)

def testRow (F : Pr n k) : Dual ℂ (⋀[ℂ]^(2*k) (Forms n)) :=
  (exteriorPower.alternatingMapToDual ℂ (Target k) (2*k) (fun j => LinearMap.proj j)).comp
    (exteriorPower.map (2*k) F)

lemma row_image (F : Pr n k) (x : ⋀[ℂ]^(2*k) (Forms n)) {s : ℂ}
    (h : ExteriorAlgebra.map F (x : Coh n) = s • whole k) : testRow F x = s := by
  have hh : (⋀[ℂ]^(2*k) (Target k)).subtype.comp (exteriorPower.map (2*k) F) =
      (ExteriorAlgebra.map F).toLinearMap.comp (⋀[ℂ]^(2*k) (Forms n)).subtype := by
    apply LinearMap.ext_on (exteriorPower.ιMulti_span ℂ _ _)
    rintro _ ⟨v,rfl⟩
    rw [LinearMap.comp_apply, exteriorPower.map_apply_ιMulti]
    exact (proj_multi F v).symm
  have e : exteriorPower.map (2*k) F x = s • exteriorPower.ιMulti ℂ (2*k)
      (Pi.basisFun ℂ (Fin (2*k))) := by
    apply Subtype.ext
    exact (LinearMap.congr_fun hh x).trans h
  rw [testRow, LinearMap.comp_apply, e, map_smul, exteriorPower.alternatingMapToDual_apply_ιMulti]
  have hI : Matrix.of (fun i j : Fin (2*k) =>
      (LinearMap.proj j : Dual ℂ (Target k)) (Pi.basisFun ℂ _ i)) = 1 := by
    ext i j
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [hI, Matrix.det_one, smul_eq_mul, mul_one]

lemma row_int {F : Pr n k} (hF : IntegralPr F) {x : ⋀[ℂ]^(2*k) (Forms n)}
    (hx : (x : Coh n) ∈ HZ n (2*k)) : IsInt (testRow F x) := by
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx
  have e : ∑ s, a s • exteriorPower.ιMulti ℂ (2*k) (basis n ∘ s) = x := by
    apply Subtype.ext
    simpa only [Submodule.coe_sum, ← Int.cast_smul_eq_zsmul ℂ, Submodule.coe_smul,
      exteriorPower.ιMulti_apply_coe] using ha
  choose b hb using hF
  let M := fun s : Fin (2*k) → Idx n => Matrix.of (fun i j => b (s i) j)
  refine ⟨∑ s, a s * (M s).det, ?_⟩
  rw [← e, map_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul, Int.cast_mul, testRow,
    LinearMap.comp_apply, exteriorPower.map_apply_ιMulti,
    exteriorPower.alternatingMapToDual_apply_ιMulti]
  congr 1
  change _ = Int.castRingHom ℂ (M s).det
  rw [RingHom.map_det]
  congr 1
  ext i j
  exact hb _ _


def zv (x : Target k) : Prop := ∀ i, IsInt (x i)

lemma zv.zero : zv (0 : Target k) := fun _ => ⟨0,by simp⟩
lemma zv.X (i : Fin k) : zv (X i) := by
  intro j
  simp only [CP_A2.X,Pi.basisFun_apply,Pi.single_apply]
  split <;> [exact ⟨1,by simp⟩; exact ⟨0,by simp⟩]
lemma zv.Y (i : Fin k) : zv (Y i) := by
  intro j
  simp only [CP_A2.Y,Pi.basisFun_apply,Pi.single_apply]
  split <;> [exact ⟨1,by simp⟩; exact ⟨0,by simp⟩]
lemma zv.add {x y : Target k} (h : zv x) (g : zv y) : zv (x+y) := by
  intro i
  obtain ⟨a,ha⟩ := h i
  obtain ⟨b,hb⟩ := g i
  exact ⟨a+b,by simp [ha,hb]⟩
lemma zv.sub {x y : Target k} (h : zv x) (g : zv y) : zv (x-y) := by
  intro i
  obtain ⟨a,ha⟩ := h i
  obtain ⟨b,hb⟩ := g i
  exact ⟨a-b,by simp [ha,hb]⟩

def project (a b u v : Fin n → Target k) : Pr n k :=
  (basis n).constr ℂ (Sum.elim (Sum.elim a u) (Sum.elim b v))

lemma project_int {a b u v : Fin n → Target k}
    (ha : ∀ i, zv (a i)) (hb : ∀ i, zv (b i)) (hu : ∀ i, zv (u i)) (hv : ∀ i, zv (v i)) :
    IntegralPr (project a b u v) := by
  rintro ((i|i)|(i|i)) <;> simp only [project,Basis.constr_basis,Sum.elim_inl,Sum.elim_inr]
  · exact ha i
  · exact hu i
  · exact hb i
  · exact hv i

lemma pair_scale {V : Type} [AddCommGroup V] [Module ℂ V]
    (x y : Fin k → V) (s : Fin k → ℂ) :
    pairs (fun i => s i • x i) y = (∏ i, s i) • pairs x y := by
  induction k with
  | zero => simp [pairs]
  | succ k ih =>
    unfold pairs at *
    rw [ιMulti_interleave_succ, ιMulti_interleave_succ x y, Fin.prod_univ_castSucc,
      map_smul, smul_mul_assoc]
    change ExteriorAlgebra.ιMulti ℂ (2*k)
      (interleave (fun i => (s ∘ Fin.castSucc) i • (x ∘ Fin.castSucc) i)
        (y ∘ Fin.castSucc)) * _ = _
    rw [ih, smul_mul_assoc, mul_smul_comm, smul_smul]; rfl

lemma top_row (F : Pr n k) (c : Cover) (s : Fin k → ℂ)
    (he : ExteriorAlgebra.map F (θ c n : Coh n) =
      ∑ i, ι (s i • X i) * ι (Y i)) :
    testRow F (⟨_,divided_mem (θ c n) k⟩) = ∏ i, s i := by
  apply row_image
  change ExteriorAlgebra.map F (divided _ _) = _
  have hs : (∑ i, ι (s i • X i) * ι (Y i)) =
      (sympVec (K := ℂ) (fun i => s i • X i) Y : ExteriorAlgebra ℂ (Target k)) := by
    simp only [sympVec,Submodule.coe_sum,coe_ιMulti_two]
  rw [divided, map_smul, map_pow, he, hs, ← divided, divided_top]
  change pairs _ _ = _
  rw [pair_scale, pairs, XY]; rfl

lemma det_row (F : Pr n n) (z : ℂ) (s : Fin n → ℂ)
    (ha : ∀ i, F (xa i + z • ya i) = s i • X i)
    (hb : ∀ i, F (xb i + z • yb i) = Y i) :
    testRow F (detLine z n) = ∏ i, s i := by
  apply row_image
  rw [detLine, exteriorPower.ιMulti_apply_coe, proj_multi]
  have he : F ∘ factors z n = interleave (fun i => s i • X i) Y := by
    funext i
    simp only [factors, interleave, Function.comp_apply]
    cases interleaveIdx n i <;> [exact ha _; exact hb _]
  rw [he]
  change pairs _ _ = _
  rw [pair_scale, pairs, XY]; rfl


/-- First and second rows in Theorem 4.2. -/
lemma first_rows (c : Cover) (hn : 0 < n) :
    ∃ F G : Pr n n, IntegralPr F ∧ IntegralPr G ∧
      testRow F (A c n) = (p c : ℂ)^n ∧ testRow G (A c n) = (q c : ℂ) * (p c : ℂ)^(n-1) ∧
      (∀ z, testRow F (detLine z n) = 1) ∧ (∀ z, testRow G (detLine z n) = z) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let a := fun i : Fin (d+1) => if i = 0 then (0 : Target (d+1)) else X i
  let b := fun i : Fin (d+1) => if i = 0 then X i else (0 : Target (d+1))
  let F : Pr (d+1) (d+1) := project X Y 0 0
  let G := project a Y b 0
  refine ⟨F,G,project_int zv.X zv.Y (fun _ => zv.zero) (fun _ => zv.zero),
    project_int (fun i => by unfold a; split <;> [exact zv.zero; exact zv.X _]) zv.Y
      (fun i => by unfold b; split <;> [exact zv.X _; exact zv.zero]) (fun _ => zv.zero),
    ?_,?_,?_,?_⟩
  · have h := top_row F c (fun _ => (p c : ℂ)) (by
      rw [theta_blocks,map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [map_mul,F,project,xa,ya,xb,yb])
    simpa [A] using h
  · have h := top_row G c (fun i => if i = 0 then (q c : ℂ) else (p c : ℂ)) (by
      rw [theta_blocks,map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i = 0 <;>
        simp [map_mul,G,project,a,b,hi,xa,ya,xb,yb])
    simpa [A,Fin.prod_univ_succ] using h
  · intro z
    simpa using det_row F z (fun _ => 1) (by intro i; rw [map_add,map_smul]; simp [F,project,xa,ya])
      (by intro i; rw [map_add,map_smul]; simp [F,project,xb,yb])
  · intro z
    simpa [Fin.prod_univ_succ] using det_row G z (fun i => if i = 0 then z else 1)
      (by intro i; rw [map_add,map_smul]; by_cases hi : i = 0 <;> simp [G,project,xa,ya,a,b,hi])
      (by intro i; rw [map_add,map_smul]; simp [G,project,xb,yb])

/-- A selection of k elementary divisors equal to 1 and l equal to det M.
The same selection supplies the third minor when k=n-1 and l=1. -/
def cut {d : ℕ} (f : Fin d → Target k) (i : Fin n) : Target k :=
  if h : i.val < d then f ⟨i.val,h⟩ else 0

lemma cut_sum {d : ℕ} (h : d ≤ n) (e f : Fin d → Target k) :
    ∑ i : Fin n, ι (cut e i) * ι (cut f i) = ∑ j, ι (e j) * ι (f j) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Fin.sum_univ_add]
  simp [cut,Fin.val_castAdd,Fin.val_natAdd]

/-- In a triple block use U=xa+ya, V=2xb-yb, W=ya, T=yb-xb.
Then θ = U∧V + 3 W∧T. Project the first k pairs of the first kind
and the first l of the second kind onto disjoint coordinate pairs.
For a quadruple block use the two original unit pairs. -/
def select (c : Cover) (n k l : ℕ) : Pr n (k+l) :=
  let a : Fin n → Target (k+l) := cut (fun i : Fin k => X (i.castAdd l))
  let b : Fin n → Target (k+l) := cut (fun i : Fin k => Y (i.castAdd l))
  let u : Fin n → Target (k+l) := cut (fun i : Fin l => X (i.natAdd k))
  let v : Fin n → Target (k+l) := cut (fun i : Fin l => Y (i.natAdd k))
  match c with
  | triple => project (a-u) (b+v) u (b+v+v)
  | quadruple => project a b u v

lemma select_int (c : Cover) (n k l : ℕ) : IntegralPr (select c n k l) := by
  have h {d} {f : Fin d → Target (k+l)} (hf : ∀ i, zv (f i)) (i : Fin n) : zv (cut f i) := by
    unfold cut; split <;> [exact hf _; exact zv.zero]
  cases c <;> simp only [select] <;> apply project_int <;> intro i <;>
    (try simp only [Pi.add_apply, Pi.sub_apply]) <;>
    (repeat' first | apply zv.add | apply zv.sub | apply h)
  all_goals intro j; first | exact zv.X _ | exact zv.Y _


lemma select_A (c : Cover) (hk : k ≤ n) (hl : l ≤ n) :
    testRow (select c n k l) (⟨_,divided_mem (θ c n) (k+l)⟩) = ((M c).det : ℂ)^l := by
  let a := fun i : Fin k => X (i.castAdd l)
  let b := fun i : Fin k => Y (i.castAdd l)
  let u := fun i : Fin l => X (i.natAdd k)
  let v := fun i : Fin l => Y (i.natAdd k)
  let s := Fin.append (fun _ : Fin k => (1 : ℂ)) (fun _ : Fin l => ((M c).det : ℂ))
  have h : ExteriorAlgebra.map (select c n k l) (θ c n : Coh n) =
      (∑ i : Fin n, ι (cut a i) * ι (cut b i)) +
      ((M c).det : ℂ) • (∑ i : Fin n, ι (cut u i) * ι (cut v i)) := by
    rw [theta_blocks,map_sum,Finset.smul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases c <;>
      norm_num [map_mul,proj_ι,select,project,xa,ya,xb,yb,a,b,u,v,p,q,traceCoeff,
        matrices.2.2.1,matrices.2.2.2,add_mul,mul_add,sub_mul,mul_sub,mul_smul_comm]
    module
  have he := top_row (select c n k l) c s (by
    rw [h,cut_sum hk,cut_sum hl,Fin.sum_univ_add]
    simp [s,a,b,u,v,Finset.smul_sum])
  simpa [s,Fin.prod_univ_add] using he

lemma select_det_zero (c : Cover) (hk : k < k+l) (hl : l < k+l) (z : ℂ) :
    testRow (select c (k+l) k l) (detLine z (k+l)) = 0 := by
  let i : Fin (k+l) := ⟨k+l-1,by omega⟩
  apply row_image
  rw [detLine,exteriorPower.ιMulti_apply_coe,proj_multi,zero_smul]
  apply (ExteriorAlgebra.ιMulti ℂ _).map_coord_zero ((reindexHalf _).symm (.inl i))
  have hi : interleaveIdx (k+l) ((reindexHalf (k+l)).symm (.inl i)) = .inl i :=
    (reindexHalf _).apply_symm_apply _
  have h1 : ¬ i.val < k := by unfold i; simp; omega
  have h2 : ¬ i.val < l := by unfold i; simp; omega
  simp only [factors,interleave,Function.comp_apply,hi,Sum.elim_inl,map_add,map_smul]
  cases c <;> simp [select,project,xa,ya,cut,h1,h2]


/-- The three integral tests work even on the complex span. -/
def frame (c : Cover) (n : ℕ) (t b d : ℂ) : Middle n :=
  t • A c n + b • B c n + d • D c n

lemma rows (c : Cover) (hn : 2 ≤ n) :
    ∃ F G H : Pr n n, IntegralPr F ∧ IntegralPr G ∧ IntegralPr H ∧
      ∀ t b d : ℂ,
        testRow F (frame c n t b d) = t*(p c : ℂ)^n + b ∧
        testRow G (frame c n t b d) = t*((q c : ℂ)*(p c : ℂ)^(n-1)) + d ∧
        testRow H (frame c n t b d) = t*((M c).det : ℂ) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨F,G,hF,hG,fa,ga,fd,gd⟩ := first_rows c (by omega : 0 < k+1)
  let H := select c (k+1) k 1
  have ha : testRow H (A c (k+1)) = ((M c).det : ℂ) := by
    simpa [H,A] using select_A c (Nat.le_succ k) (show 1 ≤ k+1 by omega)
  have hd (z) : testRow H (detLine z (k+1)) = 0 :=
    select_det_zero c (by omega) (by omega) z
  refine ⟨F,G,H,hF,hG,select_int _ _ _ _,fun t b d => ?_⟩
  simp [frame,B,D,w,wBar,fa,ga,ha,fd,gd,hd,inv_mul_cancel₀ (sub_ne_zero.mpr (ζ_diff c))]

theorem frame_injective (c : Cover) (hn : 2 ≤ n) {t b d t' b' d' : ℂ}
    (he : frame c n t b d = frame c n t' b' d') :
    t = t' ∧ b = b' ∧ d = d' := by
  obtain ⟨F,G,H,_,_,_,h⟩ := rows c hn
  have h₁ := congrArg (testRow F) he
  have h₂ := congrArg (testRow G) he
  have h₃ := congrArg (testRow H) he
  rw [(h ..).2.2,(h ..).2.2] at h₃
  have hnz : ((M c).det : ℂ) ≠ 0 := by
    cases c <;> norm_num [matrices.2.2.1,matrices.2.2.2]
  have ht := mul_right_cancel₀ hnz h₃
  rw [(h ..).1,(h ..).1,ht] at h₁
  rw [(h ..).2.1,(h ..).2.1,ht] at h₂
  exact ⟨ht,add_left_cancel h₁,add_left_cancel h₂⟩

/-- Scalar extension of the marked rational plane gives exactly the
determinant lines in CP-A1. The two rational generators are independent. -/
theorem rational_plane (c : Cover) (hn : 2 ≤ n) :
    finrank ℚ (WQ c n) = 2 ∧
    Submodule.span ℂ (WQ c n : Set (Middle n)) = W c n := by
  have hB : B c n ∈ WQ c n := Submodule.subset_span (by simp)
  have hD : D c n ∈ WQ c n := Submodule.subset_span (by simp)
  constructor
  · have hli : LinearIndependent ℚ ![B c n,D c n] := by
      rw [linearIndependent_fin2]
      constructor
      · change D c n ≠ 0
        intro hd
        have h := frame_injective c hn (t := 0) (b := 0) (d := 1)
          (t' := 0) (b' := 0) (d' := 0) (by simp [frame,hd])
        exact one_ne_zero h.2.2
      · intro q hq
        change q • D c n = B c n at hq
        have h := frame_injective c hn (t := 0) (b := 0) (d := q)
          (t' := 0) (b' := 1) (d' := 0) (by simp [frame,Rat.cast_smul_eq_qsmul,hq])
        exact zero_ne_one h.2.1
    have he : Set.range ![B c n,D c n] = {B c n,D c n} := by
      ext x
      constructor
      · rintro ⟨i,rfl⟩
        fin_cases i <;> simp
      · rintro (rfl | h)
        · exact ⟨0,rfl⟩
        · exact ⟨1,(show x = D c n from h).symm⟩
    rw [WQ,← he,finrank_span_eq_card hli,Fintype.card_fin]
  · apply le_antisymm
    · apply Submodule.span_le.mpr
      have hw : w c n ∈ W c n := Submodule.subset_span ⟨0,rfl⟩
      have hv : wBar c n ∈ W c n := Submodule.subset_span ⟨1,rfl⟩
      have hd : D c n ∈ W c n := (W c n).smul_mem _ ((W c n).sub_mem hv hw)
      have hb : B c n ∈ W c n := (W c n).sub_mem hw ((W c n).smul_mem _ hd)
      intro x hx
      obtain ⟨u,v,rfl⟩ := Submodule.mem_span_pair.mp hx
      rw [← Rat.cast_smul_eq_qsmul ℂ,← Rat.cast_smul_eq_qsmul ℂ]
      exact (W c n).add_mem ((W c n).smul_mem _ hb) ((W c n).smul_mem _ hd)
    · let S := Submodule.span ℂ (WQ c n : Set (Middle n))
      have h (z : ℂ) : B c n + z • D c n ∈ S :=
        S.add_mem (Submodule.subset_span hB) (S.smul_mem _ (Submodule.subset_span hD))
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      fin_cases i
      · change w c n ∈ S
        rw [w_expand]; exact h _
      · change wBar c n ∈ S
        rw [wBar_expand]; exact h _

lemma frame_rational (c : Cover) (x : Middle n) :
    x ∈ ℚ ∙ A c n ⊔ WQ c n ↔ ∃ t b d : ℚ, x = frame c n t b d := by
  rw [Submodule.mem_sup]
  simp only [Submodule.mem_span_singleton, WQ, Submodule.mem_span_pair]
  constructor
  · rintro ⟨_,⟨t,rfl⟩,_,⟨b,d,rfl⟩,rfl⟩
    exact ⟨t,b,d,by simp [frame, Rat.cast_smul_eq_qsmul,add_assoc]⟩
  · rintro ⟨t,b,d,rfl⟩
    exact ⟨_,⟨t,rfl⟩,_,⟨b,d,rfl⟩,by simp [frame, Rat.cast_smul_eq_qsmul,add_assoc]⟩


lemma row_values (c : Cover) (hn : 2 ≤ n) {t b d : ℂ}
    (hx : (frame c n t b d : Coh n) ∈ HZ n (2*n)) :
    IsInt (t*(p c : ℂ)^n + b) ∧ IsInt (t*((q c : ℂ)*(p c : ℂ)^(n-1)) + d) ∧
    IsInt (t*((M c).det : ℂ)) := by
  obtain ⟨F,G,H,hF,hG,hH,h⟩ := rows c hn
  rw [← (h t b d).1, ← (h t b d).2.1, ← (h t b d).2.2]
  exact ⟨row_int hF hx,row_int hG hx,row_int hH hx⟩

theorem quadruple_lattice (hn : 2 ≤ n) (x : Middle n) :
    x ∈ L quadruple n ↔ ∃ a b d : ℤ, x = frame quadruple n a b d := by
  constructor
  · rintro ⟨hr,hz⟩
    obtain ⟨a,b,d,rfl⟩ := (frame_rational _ _).mp hr
    have h := row_values _ hn hz
    norm_num [p,q,traceCoeff,matrices.2.2.2] at h
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩,w,hw⟩ := h
    exact ⟨w,u-w,v,by push_cast; rw [← hw, ← hu, ← hv, add_sub_cancel_left]⟩
  · rintro ⟨a,b,d,rfl⟩
    refine ⟨(frame_rational _ _).mpr ⟨a,b,d,by push_cast; rfl⟩,?_⟩
    obtain ⟨hb,hd,_⟩ := BD_integral quadruple n
    simp only [frame,Submodule.coe_add,Submodule.coe_smul]
    exact (HZ _ _).add_mem ((HZ _ _).add_mem (hz_smul a (A_quad_integral _))
      (hz_smul b hb)) (hz_smul d hd)

def eps (n : ℕ) : ℤ := (-1)^n

lemma eps_sq (n : ℕ) : (eps n : ℂ)^2 = 1 := by
  simp [eps,pow_right_comm (-1 : ℂ) n 2]

lemma eps_mul (n : ℕ) : (eps n : ℂ)*(eps n : ℂ) = 1 := by rw [← sq,eps_sq]

lemma eps_integral {x : Coh n} (h : x ∈ HZ n k) : (eps n : ℂ) • x ∈ HZ n k :=
  hz_smul _ h

lemma eps_mod (hn : 0 < n) :
    ∃ i j : ℤ, (2 : ℂ)^n = eps n + 3*(i : ℂ) ∧
      -(2 : ℂ)^(n-1) = eps n + 3*(j : ℂ) := by
  have H (k : ℕ) : ∃ i : ℤ, (2 : ℂ)^k = eps k + 3*(i : ℂ) := by
    induction k with
    | zero => exact ⟨0,by simp [eps]⟩
    | succ k ih =>
      obtain ⟨i,hi⟩ := ih
      refine ⟨eps k+2*i,?_⟩
      rw [pow_succ,hi]
      simp only [eps,pow_succ]
      push_cast
      ring
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨i,hi⟩ := H (k+1)
  obtain ⟨j,hj⟩ := H k
  refine ⟨i,-j,hi,?_⟩
  rw [Nat.succ_sub_one,hj]
  simp [eps,pow_succ]
  ring


/-- The central generator is the sheet with paper label 1. -/
def center (n : ℕ) := frame triple n (1/3) (-(eps n : ℂ)/3) (-(eps n : ℂ)/3)

lemma center_integral (n : ℕ) : (center n : Coh n) ∈ HZ n (2*n) := by
  obtain ⟨r,hr,er⟩ := (theta_good n).2
  obtain ⟨u,hu,eu⟩ := (BD_integral triple n).2.2
  norm_num [traceCoeff] at eu
  have he : (center n : Coh n) = (eps n : ℂ) • u + r := by
    simp only [center,frame,Submodule.coe_add,Submodule.coe_smul,A,er,eu,eps,Int.cast_pow,
      Int.cast_neg,Int.cast_one]
    module
  rw [he]
  exact (HZ _ _).add_mem (eps_integral hu) hr

/-- An exact criterion, including arbitrary complex coefficients. -/
theorem triple_lattice (hn : 2 ≤ n) (t b d : ℂ) :
    (frame triple n t b d : Coh n) ∈ HZ n (2*n) ↔
      IsInt (3*t) ∧ IsInt (b + eps n*t) ∧ IsInt (d + eps n*t) := by
  constructor
  · intro hx
    obtain ⟨i,j,hi,hj⟩ := eps_mod (by omega : 0 < n)
    have h := row_values _ hn hx
    norm_num [p,q,traceCoeff,matrices.2.2.1] at h
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩,w,hw⟩ := h
    refine ⟨⟨w, by rw [mul_comm]; exact hw⟩,⟨u-i*w,?_⟩,⟨v-j*w,?_⟩⟩
    · push_cast
      rw [← hu, ← hw, hi]
      ring
    · push_cast
      rw [← hv, ← hw]
      linear_combination -t * hj
  · rintro ⟨⟨r,hr⟩,⟨u,hu⟩,v,hv⟩
    have he : frame triple n t b d = (r : ℂ) • center n + (u : ℂ) • B triple n +
        (v : ℂ) • D triple n := by
      rw [← hr,← hu,← hv]
      unfold center frame
      module
    obtain ⟨hb,hd,_⟩ := BD_integral triple n
    rw [he]
    exact (HZ _ _).add_mem ((HZ _ _).add_mem (hz_smul r (center_integral _))
      (hz_smul u hb)) (hz_smul v hd)


lemma mod_three_iff (a : ℤ) : IsInt ((a : ℂ)/3) ↔ a ≡ 0 [ZMOD 3] := by
  rw [Int.modEq_iff_dvd,zero_sub,dvd_neg]
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b,?_⟩
    have he : (a : ℂ) = 3 * (b : ℂ) := by linear_combination 3*hb
    exact_mod_cast he
  · rintro ⟨b,rfl⟩
    exact ⟨b,by push_cast; ring⟩

theorem mod_three (hn : 2 ≤ n) (u v : ℤ) :
    (frame triple n (1/3) ((u : ℂ)/3) ((v : ℂ)/3) : Coh n) ∈ HZ n (2*n) ↔
      u ≡ -eps n [ZMOD 3] ∧ v ≡ -eps n [ZMOD 3] := by
  rw [triple_lattice hn, and_iff_right (show IsInt ((3 : ℂ)*(1/3)) from ⟨1, by norm_num⟩)]
  have h (a : ℤ) : IsInt ((a : ℂ)/3 + eps n*(1/3)) ↔ a ≡ -eps n [ZMOD 3] := by
    rw [show (a : ℂ)/3 + eps n*(1/3) = ((↑(a+eps n) : ℂ)/3) by push_cast; ring,
      mod_three_iff, Int.modEq_iff_dvd,Int.modEq_iff_dvd]
    ring_nf
  rw [h,h]


/-! ## Top-degree pairings and calibrated degree -/

lemma annihilate (z : ℂ) (i : Fin (2*n)) :
    ι (factors z n i) * (detLine z n : Coh n) = 0 := by
  have h := (ExteriorAlgebra.ιMulti ℂ (2*n+1)).map_eq_zero_of_eq
    (Fin.cons (factors z n i) (factors z n)) (i := 0) (j := i.succ) (by simp) (Fin.succ_ne_zero i).symm
  rw [ExteriorAlgebra.ιMulti_succ_apply] at h
  simpa only [Fin.cons_zero,Matrix.vecTail,Function.comp_def,Fin.cons_succ,detLine,
    exteriorPower.ιMulti_apply_coe] using h

lemma theta_det (z : ℂ) (hz : z^2 + z + 1 = 0) (n : ℕ) :
    (θ triple n : Coh n) * (detLine z n : Coh n) = 0 := by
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
  let v := (p triple : ℂ) • xb i + (q triple : ℂ) • yb i
  have he : ι (xa i) * ι v + ι (ya i) * ι ((q triple : ℂ) • xb i + (p triple : ℂ) • yb i) =
      ι a * ι v + (-1-2*z) • (ι (ya i) * ι b) := by
    norm_num [a,b,v,p,q,traceCoeff,add_mul,mul_add,mul_smul_comm,smul_mul_assoc]
    have e : (-1-2*z)*z = 2+z := by linear_combination -2*hz
    simp only [smul_smul,e]
    module
  rw [he,add_mul,ι_mul_ι_swap v a,neg_mul,mul_assoc,ha,smul_mul_assoc,mul_assoc,hb]
  simp

def meet (x y : Middle n) : ℂ := integrate n ((x : Coh n) * (y : Coh n))

lemma meet_comm (x y : Middle n) : meet x y = meet y x := by
  rw [meet,meet,(commute_of_even x y).eq]

lemma meet_A_det (hn : 0 < n) (z : ℂ) (hz : z^2+z+1=0) :
    meet (A triple n) (detLine z n) = 0 := by
  change integrate n (divided _ _ * _) = _
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [divided,smul_mul_assoc,pow_succ,mul_assoc,theta_det z hz,mul_zero,smul_zero,map_zero]

lemma meet_A_A (n : ℕ) :
    meet (A triple n) (A triple n) = ((2*n).choose n : ℂ) * 3^n := by
  have h : ((2*n).choose n : ℂ) * n.factorial * n.factorial = (2*n).factorial := by
    rw [two_mul]; exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial n n
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have he : divided (θ triple n) n * divided (θ triple n) n =
      ((2*n).choose n : ℂ) • divided (θ triple n) (2*n) := by
    rw [divided,smul_mul_assoc,mul_smul_comm,← pow_add,← two_mul,divided,smul_smul,smul_smul]
    congr 1
    rw [← h]
    have hc : ((2*n).choose n : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : n ≤ 2*n)).ne'
    field_simp
  change integrate n (divided _ _ * divided _ _) = _
  rw [he,map_smul,integral_top,χ_triple,smul_eq_mul]
  push_cast
  rfl


def realClass (n : ℕ) (t : ℝ) (c : ℂ) : Middle n :=
  (t : ℂ) • A triple n + c • w triple n + conj c • wBar triple n

lemma triple_root : ζ triple ^ 2 + ζ triple + 1 = 0 := by
  simpa [traceCoeff] using ζ_poly triple

lemma bar_root : conj (ζ triple) ^ 2 + conj (ζ triple) + 1 = 0 := by
  simpa [traceCoeff] using ζ_bar_poly triple

lemma meet_real (hn : 0 < n) (t u : ℝ) (c d : ℂ) :
    meet (realClass n t c) (realClass n u d) =
      (t : ℂ)*u*((2*n).choose n * (3 : ℂ)^n) +
      (c*conj d + conj c*d) * ((eps n : ℂ)*3^n) := by
  have hw : meet (A triple n) (w triple n) = 0 := meet_A_det hn _ triple_root
  have hb : meet (A triple n) (wBar triple n) = 0 := meet_A_det hn _ bar_root
  have hz (z : ℂ) : meet (detLine z n) (detLine z n) = 0 := by
    simp [meet,detLine_mul,zero_pow hn.ne']
  have h : meet (w triple n) (wBar triple n) = (eps n : ℂ)*3^n := by
    simpa [meet,eps,m] using integral_weil triple n
  have add (x y z : Middle n) : meet (x+y) z = meet x z + meet y z := by
    simp [meet,add_mul]
  have add' (x y z : Middle n) : meet x (y+z) = meet x y + meet x z := by
    simp [meet,mul_add]
  have mul (a : ℂ) (x y : Middle n) : meet (a • x) y = a * meet x y := by
    simp [meet]
  have mul' (a : ℂ) (x y : Middle n) : meet x (a • y) = a * meet x y := by
    simp [meet]
  simp only [realClass,add,add',mul,mul',meet_A_A,hw,hb,h,
    meet_comm (w triple n) (A triple n), meet_comm (wBar triple n) (A triple n),
    meet_comm (wBar triple n) (w triple n),
    show meet (w triple n) (w triple n) = 0 from hz _,
    show meet (wBar triple n) (wBar triple n) = 0 from hz _]
  ring

def degree (x : Middle n) : ℝ :=
  (integrate n ((x : Coh n) * (θ triple n : Coh n)^n)).re

lemma degree_formula (hn : 0 < n) (t : ℝ) (c : ℂ) :
    degree (realClass n t c) = t * 3^n * (2*n).factorial / n.factorial := by
  have hA : (θ triple n : Coh n)^n = (n.factorial : ℂ) • (A triple n : Coh n) :=
    (smul_inv_smul₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) _).symm
  have h := meet_real hn t 1 c 0
  rw [show realClass n 1 0 = A triple n by simp [realClass]] at h
  rw [degree,hA,mul_smul_comm,map_smul,smul_eq_mul,← meet,h]
  have he : ((2*n).choose n : ℝ) * n.factorial * n.factorial = (2*n).factorial := by
    rw [two_mul]; exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial n n
  rw [eq_div_iff (by positivity : (n.factorial : ℝ) ≠ 0),← he]
  simp only [map_zero, zero_mul, mul_zero, add_zero,Complex.ofReal_one,mul_one]
  norm_cast
  push_cast
  ring


/-- The off-diagonal entry before cancellation of the volume factors.
Here s is the coframe proportionality constant (up to a unit phase). -/
def off (n : ℕ) (s c : ℂ) :=
  s * conj c * (4^n * 3^n) / (2^n * 3^n)

/-- Geometric input on resolutions. The two columns give coordinates of
the restricted forms in an orthonormal basis of their span, with the
component multiplicities and the common normalization absorbed in the
columns. The calibration of s is from the absolute top pairing of w.
Neither a determinant sign nor an inequality on c is stipulated. -/
structure Restriction (n : ℕ) (t : ℝ) (c : ℂ) : Prop where
  coframe : ∃ (r : ℕ) (a b : Fin r → ℂ) (s : ℂ), ‖s‖ * 2^n = 1 ∧
    SH_G1.gram a b = SH_G1.block t (off n s c)

lemma off_norm {s : ℂ} (hs : ‖s‖ * 2^n = 1) (c : ℂ) : ‖off n s c‖ = ‖c‖ := by
  have h4 : (4 : ℝ)^n = 2^n * 2^n := by rw [← mul_pow]; norm_num
  simp only [off,norm_div,norm_mul,norm_pow,Complex.norm_conj]
  norm_num
  rw [h4,div_eq_iff (by positivity)]
  linear_combination (‖c‖*2^n*3^n)*hs

lemma Restriction.gram {t : ℝ} {c : ℂ} (h : Restriction n t c) :
    ∃ H : SH_G1.Form₂, H.PosSemidef ∧ SH_G1.mass H = t ∧ ‖H 0 1‖ = ‖c‖ := by
  obtain ⟨r,a,b,s,hs,he⟩ := h.coframe
  refine ⟨_,SH_G1.gram_psd a b,by rw [he,SH_G1.mass_block],?_⟩
  rw [he]
  exact off_norm hs c

/-- Equality on the actual restricted columns, including the zero case. -/
theorem restriction_equality {r : ℕ} {a b : Fin r → ℂ} {s c : ℂ} {t : ℝ}
    (hs : ‖s‖ * 2^n = 1) (he : SH_G1.gram a b = SH_G1.block t (off n s c)) :
    t = ‖c‖ ↔ ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ i, a i + u*b i = 0 := by
  have hh := SH_G1.gram_psd a b
  have hm : SH_G1.mass (SH_G1.gram a b) = t := by rw [he,SH_G1.mass_block]
  have hc : ‖SH_G1.gram a b 0 1‖ = ‖c‖ := by rw [he]; exact off_norm hs c
  rw [← hm,← hc]
  constructor
  · intro h
    by_cases hz : SH_G1.gram a b 0 1 = 0
    · exact ⟨1,norm_one,(SH_G1.gram_null_iff _ _ _).mp
        ((SH_G1.unit_null_iff hh (norm_one (α := ℂ))).mpr ⟨h,Or.inl hz⟩)⟩
    · exact ⟨_,SH_G1.norm_phase hz,(SH_G1.gram_null_iff _ _ _).mp
        ((SH_G1.unit_null_iff hh (SH_G1.norm_phase hz)).mpr ⟨h,Or.inr rfl⟩)⟩
  · rintro ⟨u,hu,h⟩
    exact ((SH_G1.unit_null_iff hh hu).mp ((SH_G1.gram_null_iff _ _ _).mpr h)).1

theorem lemma_4_1_effective_bound (hn : 2 ≤ n) (t : ℝ) (c : ℂ) (h : Restriction n t c) :
    ‖c‖ ≤ t ∧ 0 ≤ t ∧ (t = 0 → c = 0) ∧
    degree (realClass n t c) = t * 3^n * (2*n).factorial / n.factorial ∧
    (0 < degree (realClass n t c) ↔ 0 < t) ∧
    (degree (realClass n t c) = ‖c‖ * 3^n * (2*n).factorial / n.factorial ↔ t = ‖c‖) ∧
    (t = ‖c‖ ↔ ∃ H : SH_G1.Form₂, H.PosSemidef ∧ SH_G1.mass H = t ∧
      ‖H 0 1‖ = ‖c‖ ∧ ∃ u : ℂ, ‖u‖ = 1 ∧ SH_G1.val H (1,u) (1,u) = 0) := by
  obtain ⟨H,hH,ht,hu⟩ := h.gram
  have hb : ‖c‖ ≤ t := hu ▸ ht ▸ SH_G1.offdiag_le_mass hH
  have hp : 0 ≤ t := (norm_nonneg _).trans hb
  have hs : 0 < (3 : ℝ)^n * (2*n).factorial / n.factorial := by positivity
  rw [degree_formula (by omega)]
  refine ⟨hb,hp,fun hz => norm_eq_zero.mp (by linarith [norm_nonneg c]),rfl,?_,?_,?_⟩
  · rw [mul_assoc, mul_div_assoc]
    exact mul_pos_iff_of_pos_right hs
  · rw [mul_assoc, mul_div_assoc, mul_assoc ‖c‖, mul_div_assoc ‖c‖]
    exact mul_left_inj' hs.ne'
  constructor
  · intro he
    refine ⟨H,hH,ht,hu,?_⟩
    by_cases hz : H 0 1 = 0
    · exact ⟨1,norm_one,(SH_G1.unit_null_iff hH (norm_one (α := ℂ))).mpr
        ⟨by rw [ht,hu,he],Or.inl hz⟩⟩
    · exact ⟨_,SH_G1.norm_phase hz,(SH_G1.unit_null_iff hH (SH_G1.norm_phase hz)).mpr
        ⟨by rw [ht,hu,he],Or.inr rfl⟩⟩
  · rintro ⟨G,hG,hm,hc,u,hu,hv⟩
    exact hm.symm.trans (((SH_G1.unit_null_iff hG hu).mp hv).1.trans hc)


/-! ## The three classes in the paper's indexing -/

def coeff (n : ℕ) (j : Fin 3) : ℂ := (eps n : ℂ) * ζ triple ^ j.val / 3
def Z (n : ℕ) (j : Fin 3) := realClass n (1/3) (coeff n j)

lemma coeff_norm (n : ℕ) (j : Fin 3) : ‖coeff n j‖ = 1/3 := by
  simp [coeff,eps,norm_pow,
    (ζ_primitive triple).norm'_eq_one (by decide)]

lemma Z_formula (n : ℕ) (j : Fin 3) :
    Z n j = (3 : ℂ)⁻¹ • (A triple n + (eps n : ℂ) •
      (ζ triple ^ j.val • w triple n + conj (ζ triple) ^ j.val • wBar triple n)) := by
  simp [Z,realClass,coeff,map_ofNat]
  module

/-- CP-A1 takes the inverse character on w. Reversing the sheet
index recovers equation (4) in the paper's convention. -/
lemma Z_reversal (hn : 0 < n) (j : Fin 3) :
    Z n j = sheet triple n ((eps n : ℂ)/3) ((eps n : ℂ)/3) (-j) := by
  have h : ζ triple ^ 2 = conj (ζ triple) := by
    rw [ζ_conj]; norm_num [traceCoeff]; linear_combination triple_root
  have hb : conj (ζ triple) ^ 2 = ζ triple := by rw [← map_pow,h,starRingEnd_self_apply]
  rw [Z_formula,sheet,(triple_coefficients hn).2]
  have rev (i : Fin 3) : conj (ζ triple) ^ (-i : Fin 3).val = ζ triple ^ i.val ∧
      ζ triple ^ (-i : Fin 3).val = conj (ζ triple) ^ i.val := by
    fin_cases i
    · change _ ^ 0 = _ ^ 0 ∧ _ ^ 0 = _ ^ 0; simp
    · change _ ^ 2 = _ ^ 1 ∧ _ ^ 2 = _ ^ 1; rw [h,hb,pow_one,pow_one]; exact ⟨rfl,rfl⟩
    · change _ ^ 1 = _ ^ 2 ∧ _ ^ 1 = _ ^ 2; rw [h,hb,pow_one,pow_one]; exact ⟨rfl,rfl⟩
  rw [(rev j).1,(rev j).2]
  module

lemma Z_values (n : ℕ) :
    Z n 0 = center n + (eps n : ℂ) • B triple n ∧ Z n 1 = center n ∧
    Z n 2 = center n + (eps n : ℂ) • D triple n := by
  let z := ζ triple
  let u := conj (ζ triple)
  have h1 : z+u = -1 := by simp [z,u,ζ_conj,traceCoeff]
  have h2 : z^2 = u := by unfold z u; rw [ζ_conj]; norm_num [traceCoeff]; linear_combination triple_root
  have h3 : u^2 = z := by unfold u; rw [← map_pow,h2]; exact starRingEnd_self_apply _
  have h4 : z*u = 1 := ζ_unit _
  have p0 : w triple n + wBar triple n = (2 : ℂ) • B triple n - D triple n := by
    rw [w_expand,wBar_expand,add_add_add_comm,← add_smul,show ζ triple + conj (ζ triple) = -1 from h1]
    module
  have p1 : z • w triple n + u • wBar triple n = -(B triple n) - D triple n := by
    rw [w_expand,wBar_expand,smul_add,smul_add,add_add_add_comm,← add_smul,h1,smul_smul,smul_smul]
    change _ + ((z*z) • _ + (u*u) • _) = _
    rw [← sq,← sq,h2,h3,← add_smul,add_comm u z,h1]
    module
  have p2 : u • w triple n + z • wBar triple n = -(B triple n) + (2 : ℂ) • D triple n := by
    rw [w_expand,wBar_expand,smul_add,smul_add,add_add_add_comm,← add_smul,add_comm u z,h1,
      smul_smul,smul_smul]
    change _ + ((u*z) • _ + (z*u) • _) = _
    rw [mul_comm u z,h4]
    module
  constructor
  · rw [Z_formula]
    norm_num [p0,center,frame]
    module
  constructor
  · rw [Z_formula]
    change (3 : ℂ)⁻¹ • (_ + _ • (z^1 • _ + u^1 • _)) = _
    rw [pow_one,pow_one,p1]
    unfold center frame
    module
  · rw [Z_formula]
    change (3 : ℂ)⁻¹ • (_ + _ • (z^2 • _ + u^2 • _)) = _
    rw [h2,h3,p2]
    unfold center frame
    module


lemma Z_meet (hn : 2 ≤ n) (j k : Fin 3) :
    meet (Z n j) (Z n k) = (3 : ℂ)^(n-2) *
      (((2*n).choose n : ℂ) + (eps n : ℂ)*(3*(if j = k then (1 : ℂ) else 0) - 1)) := by
  have h : ζ triple ^ 2 = conj (ζ triple) := by
    rw [ζ_conj]; norm_num [traceCoeff]; linear_combination triple_root
  have hb : conj (ζ triple) ^ 2 = ζ triple := by rw [← map_pow,h,starRingEnd_self_apply]
  have hu := ζ_unit triple
  have ht : ζ triple + conj (ζ triple) = -1 := by simp [ζ_conj,traceCoeff]
  have he : ζ triple ^ j.val * conj (ζ triple) ^ k.val +
      conj (ζ triple) ^ j.val * ζ triple ^ k.val = 3*(if j = k then (1 : ℂ) else 0)-1 := by
    fin_cases j <;> fin_cases k <;>
      norm_num [h,hb,hu,show conj (ζ triple)*ζ triple = 1 by rw [mul_comm,hu]] <;>
      first | exact ht | (rw [add_comm]; exact ht) | linear_combination triple_root + bar_root - ht
  have hc : coeff n j * conj (coeff n k) + conj (coeff n j) * coeff n k =
      (3*(if j = k then (1 : ℂ) else 0) - 1)/9 := by
    rw [← he]
    simp only [coeff,map_div₀,map_mul,map_intCast,map_pow,map_ofNat]
    linear_combination (ζ triple ^ j.val * conj (ζ triple) ^ k.val +
      conj (ζ triple) ^ j.val * ζ triple ^ k.val)/9 * eps_sq n
  rw [Z,Z,meet_real (by omega),hc,show (3 : ℂ)^n = 3^(n-2)*9 by
    conv => lhs; rw [← Nat.sub_add_cancel hn,pow_add]
    norm_num]
  push_cast
  ring

def coord (a : Fin 3 → ℤ) : ℂ := ((a 0 : ℂ) + a 1 + a 2)/3

lemma expansion (n : ℕ) (a : Fin 3 → ℤ) :
    ∑ i, a i • Z n i =
      frame triple n (coord a) ((eps n : ℂ)*(a 0-coord a)) ((eps n : ℂ)*(a 2-coord a)) := by
  rw [Fin.sum_univ_three,(Z_values n).1,(Z_values n).2.1,(Z_values n).2.2]
  simp only [← Int.cast_smul_eq_zsmul ℂ,center,frame,coord]
  module

lemma expansion_inj (hn : 2 ≤ n) :
    Function.Injective (fun a : Fin 3 → ℤ => ∑ i, a i • Z n i) := by
  intro a b h
  dsimp only at h
  rw [expansion,expansion] at h
  obtain ⟨ht,hb,hd⟩ := frame_injective _ hn h
  have hne : (eps n : ℂ) ≠ 0 := left_ne_zero_of_mul_eq_one (eps_mul n)
  rw [ht] at hb hd
  have h0 : (a 0 : ℂ) = b 0 := sub_left_inj.mp (mul_left_cancel₀ hne hb)
  have h2 : (a 2 : ℂ) = b 2 := sub_left_inj.mp (mul_left_cancel₀ hne hd)
  have h1 : (a 1 : ℂ) = b 1 := by
    unfold coord at ht
    linear_combination 3*ht-h0-h2
  funext i
  fin_cases i <;> [exact_mod_cast h0; exact_mod_cast h1; exact_mod_cast h2]

lemma basis_lattice (hn : 2 ≤ n) (x : Middle n) :
    x ∈ L triple n ↔ ∃! a : Fin 3 → ℤ, ∑ i, a i • Z n i = x := by
  constructor
  · rintro ⟨hr,hz⟩
    obtain ⟨t,b,d,rfl⟩ := (frame_rational _ _).mp hr
    obtain ⟨⟨r,hr⟩,⟨u,hu⟩,v,hv⟩ := (triple_lattice hn ..).mp hz
    let a : Fin 3 → ℤ := ![eps n*u,r-eps n*u-eps n*v,eps n*v]
    have ht : coord a = (t : ℂ) := by
      simp [coord,a]
      linear_combination -hr/3
    have eq : ∑ i, a i • Z n i = frame triple n t b d := by
      rw [expansion,ht]
      congr 1
      · simp only [a,Matrix.cons_val_zero,Int.cast_mul,← hu]
        linear_combination ((b : ℂ)+eps n*t)*eps_sq n
      · norm_num [a,← hv]
        linear_combination ((d : ℂ)+eps n*t)*eps_sq n
    exact ⟨a,eq,fun y hy => expansion_inj hn (hy.trans eq.symm)⟩
  · rintro ⟨a,rfl,_⟩
    rw [expansion]
    refine ⟨(frame_rational _ _).mpr ?_,(triple_lattice hn ..).mpr ?_⟩
    · let t : ℚ := ((a 0 : ℚ) + a 1 + a 2)/3
      exact ⟨t,(eps n : ℚ)*(a 0-t),(eps n : ℚ)*(a 2-t),by simp [t,coord]⟩
    · refine ⟨⟨a 0+a 1+a 2,?_⟩,⟨eps n*a 0,?_⟩,⟨eps n*a 2,?_⟩⟩ <;>
        unfold coord <;> push_cast <;> ring


/-- The old lattice ℤA+ℤB+ℤD is the kernel of summation modulo
three in the sheet basis. All three residues occur. -/
theorem old_lattice (hn : 2 ≤ n) :
    (∀ a : Fin 3 → ℤ, (∃ t b d : ℤ, ∑ i, a i • Z n i = frame triple n t b d) ↔
      (∑ i, a i) ≡ 0 [ZMOD 3]) ∧
    Function.Surjective (fun a : Fin 3 → ℤ => ((∑ i, a i : ℤ) : ZMod 3)) := by
  constructor
  · intro a
    rw [expansion,Fin.sum_univ_three,← mod_three_iff]
    push_cast
    change _ ↔ IsInt (coord a)
    constructor
    · rintro ⟨t,b,d,h⟩
      exact ⟨t,(frame_injective _ hn h).1⟩
    · rintro ⟨t,h⟩
      exact ⟨t,eps n*(a 0-t),eps n*(a 2-t),by rw [h]; push_cast; rfl⟩
  · intro r
    refine ⟨![r.val,0,0],?_⟩
    simp [Fin.sum_univ_three]

/-! ## Integral points at the first positive degree -/

lemma real_frame (n : ℕ) (t : ℝ) (c : ℂ) :
    realClass n t c = frame triple n t (c+conj c) (ζ triple*c+conj (ζ triple)*conj c) := by
  rw [realClass,frame,w_expand,wBar_expand]
  module

lemma norm_quad (c : ℂ) :
    3*(‖c‖ : ℂ)^2 = (c+conj c)^2 +
      (c+conj c)*(ζ triple*c+conj (ζ triple)*conj c) +
      (ζ triple*c+conj (ζ triple)*conj c)^2 := by
  rw [← Complex.mul_conj']
  have ht : ζ triple + conj (ζ triple) = -1 := by
    rw [ζ_conj]; norm_num [traceCoeff]
  linear_combination -c^2 * triple_root - (conj c)^2 * bar_root -
    (c*conj c)*ht - 2*(c*conj c)*ζ_unit triple

lemma coeff_bound {u v : ℤ} (h : u^2+u*v+v^2 ≤ 3) :
    -2 ≤ u ∧ u ≤ 2 ∧ -2 ≤ v ∧ v ≤ 2 := by
  have hu : u^2 ≤ 4 := by nlinarith [sq_nonneg (u+2*v)]
  have hv : v^2 ≤ 4 := by nlinarith [sq_nonneg (v+2*u)]
  exact ⟨by nlinarith,by nlinarith,by nlinarith,by nlinarith⟩

lemma short_pairs {u v : ℤ} (h : u^2+u*v+v^2 ≤ 3) (hu : u ≡ -1 [ZMOD 3])
    (hv : v ≡ -1 [ZMOD 3]) : (u=2 ∧ v= -1) ∨ (u= -1 ∧ v= -1) ∨ (u= -1 ∧ v=2) := by
  obtain ⟨a,b,c,d⟩ := coeff_bound h
  change u % 3 = (-1 : ℤ) % 3 at hu
  change v % 3 = (-1 : ℤ) % 3 at hv
  have hne : ¬(u=2 ∧ v=2) := by rintro ⟨rfl,rfl⟩; norm_num at h
  omega

lemma minimal_trichotomy (hn : 2 ≤ n) (c : ℂ)
    (hz : (realClass n (1/3) c : Coh n) ∈ HZ n (2*n)) (hc : ‖c‖ ≤ 1/3) :
    ∃ j, realClass n (1/3) c = Z n j := by
  rw [real_frame] at hz ⊢
  push_cast at hz ⊢
  obtain ⟨_,⟨x,hx⟩,y,hy⟩ := (triple_lattice hn ..).mp hz
  let u := 3*eps n*x-1
  let v := 3*eps n*y-1
  have hu : c + conj c = (eps n : ℂ)*u/3 := by
    unfold u; push_cast
    rw [← hx]
    linear_combination -(c+conj c+eps n/3)*eps_sq n
  have hv : ζ triple*c + conj (ζ triple)*conj c = (eps n : ℂ)*v/3 := by
    unfold v; push_cast
    rw [← hy]
    linear_combination -(ζ triple*c+conj (ζ triple)*conj c+eps n/3)*eps_sq n
  have hq : (u : ℝ)^2 + u*v + (v : ℝ)^2 = 27*‖c‖^2 := by
    apply Complex.ofReal_injective
    push_cast
    have h := norm_quad c
    rw [hu,hv] at h
    linear_combination -9*h - ((u : ℂ)^2+u*v+(v : ℂ)^2)*eps_sq n
  have hi : u^2+u*v+v^2 ≤ 3 := by
    have h : (u : ℝ)^2+u*v+(v : ℝ)^2 ≤ 3 := by nlinarith [norm_nonneg c]
    exact_mod_cast h
  have mod (a : ℤ) : 3*eps n*a-1 ≡ -1 [ZMOD 3] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-eps n*a,by ring⟩
  rw [hu,hv]
  rcases short_pairs hi (mod x) (mod y) with H|H|H
  · refine ⟨0,?_⟩
    rw [H.1,H.2,(Z_values n).1]
    unfold center frame
    push_cast
    module
  · refine ⟨1,?_⟩
    rw [H.1,H.2,(Z_values n).2.1]
    unfold center frame
    push_cast
    module
  · refine ⟨2,?_⟩
    rw [H.1,H.2,(Z_values n).2.2]
    unfold center frame
    push_cast
    module


lemma sum_Z (n : ℕ) : ∑ j, Z n j = A triple n := by
  have h := expansion n (fun _ => 1)
  norm_num [coord,frame] at h
  exact h

lemma Z_integral (n : ℕ) (j : Fin 3) : (Z n j : Coh n) ∈ HZ n (2*n) := by
  obtain ⟨hb,hd,_⟩ := BD_integral triple n
  fin_cases j
  · change (Z n 0 : Coh n) ∈ _
    rw [(Z_values n).1]
    exact (HZ _ _).add_mem (center_integral _) (eps_integral hb)
  · change (Z n 1 : Coh n) ∈ _
    rw [(Z_values n).2.1]; exact center_integral _
  · change (Z n 2 : Coh n) ∈ _
    rw [(Z_values n).2.2]
    exact (HZ _ _).add_mem (center_integral _) (eps_integral hd)

/-- If an integral class is in the complex coset from Proposition 3.1,
the two conjugate coefficients really are conjugate. -/
lemma real_of_coset (hn : 2 ≤ n) {x : Middle n}
    (hz : (x : Coh n) ∈ HZ n (2*n)) (hw : x - (1/3 : ℂ) • A triple n ∈ W triple n) :
    ∃ c : ℂ, x = realClass n (1/3) c := by
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hw
  rw [Fin.sum_univ_two] at ha
  change a 0 • w triple n + a 1 • wBar triple n = _ at ha
  have hx : x = (1/3 : ℂ) • A triple n + a 0 • w triple n + a 1 • wBar triple n := by
    rw [add_assoc,ha]; abel
  obtain ⟨F,G,_,hf,hg,_,h⟩ := rows triple hn
  have e : x = frame triple n (1/3) (a 0+a 1)
      (ζ triple*a 0+conj (ζ triple)*a 1) := by
    rw [hx,w_expand,wBar_expand,frame]
    module
  obtain ⟨u,hu⟩ := row_int hf hz
  obtain ⟨v,hv⟩ := row_int hg hz
  rw [e,(h ..).1] at hu
  rw [e,(h ..).2.1] at hv
  have H₁ := congrArg (conj : ℂ →+* ℂ) hu
  have H₂ := congrArg (conj : ℂ →+* ℂ) hv
  simp only [map_add,map_mul,map_pow,map_div₀,map_one,map_ofNat,map_intCast,
    starRingEnd_self_apply] at H₁ H₂
  have he : a 1 = conj (a 0) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (ζ_diff triple))
    linear_combination hv - H₂ - ζ triple*(hu-H₁)
  exact ⟨a 0,by rw [hx,he,realClass]; push_cast; rfl⟩

/-- The unformalized inputs are the ordered intersection and character
tests on the lift, integer multiplicities and the Hermitian restriction
on resolutions. There is no indexing or length assumption. -/
structure LiftGeometry (z : Fin 3 → Middle n) : Prop where
  tests : LiftTests triple z
  integral : ∀ i, (z i : Coh n) ∈ HZ n (2*n)
  restriction : ∀ i t c, z i = realClass n t c → Restriction n t c

theorem identify_lifts (hn : 2 ≤ n) {z : Fin 3 → Middle n} (h : LiftGeometry z) :
    ∃ e : Equiv.Perm (Fin 3), ∀ i, z i = Z n (e i) := by
  have hn' : 0 < n := by omega
  obtain ⟨hs,hw⟩ := prop_3_1_lift (c := triple) hn' z h.tests
  rw [(triple_coefficients hn').1,one_smul] at hs
  rw [(triple_coefficients hn').2] at hw
  have ex (i : Fin 3) : ∃ j, z i = Z n j := by
    obtain ⟨c,hc⟩ := real_of_coset hn (h.integral i) (hw i)
    rw [hc]
    exact minimal_trichotomy hn c (hc ▸ h.integral i)
      (lemma_4_1_effective_bound hn _ _ (h.restriction i _ _ hc)).1
  choose f hf using ex
  let count := fun j => ∑ i, if f i = j then (1 : ℤ) else 0
  have hm : count = fun _ => 1 := by
    apply expansion_inj hn
    dsimp only [count]
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm]
    simp [ite_smul,← hf,hs,sum_Z]
  have surj : Function.Surjective f := by
    intro i
    by_contra hne
    have he := congrFun hm i
    simp [count,show ∀ j, f j ≠ i from fun j hj => hne ⟨j,hj⟩] at he
  exact ⟨Equiv.ofBijective f (Finite.surjective_iff_bijective.mp surj),hf⟩


theorem theorem_4_2_integral_basis (hn : 2 ≤ n) :
    (∀ j, Z n j = (3 : ℂ)⁻¹ • (A triple n + (eps n : ℂ) •
      (ζ triple ^ j.val • w triple n + conj (ζ triple) ^ j.val • wBar triple n))) ∧
    (∀ j : Fin 3, Z n j = sheet triple n ((eps n : ℂ)/3) ((eps n : ℂ)/3) (-j)) ∧
    (∀ c, finrank ℚ (WQ c n) = 2 ∧ Submodule.span ℂ (WQ c n : Set (Middle n)) = W c n) ∧
    (∀ x : Middle n, x ∈ L triple n ↔ ∃! a : Fin 3 → ℤ, ∑ i, a i • Z n i = x) ∧
    (∀ t b d, (frame triple n t b d : Coh n) ∈ HZ n (2*n) ↔
      IsInt (3*t) ∧ IsInt (b + eps n*t) ∧ IsInt (d + eps n*t)) ∧
    (∀ u v : ℤ, (frame triple n (1/3) ((u : ℂ)/3) ((v : ℂ)/3) : Coh n) ∈ HZ n (2*n) ↔
      u ≡ -eps n [ZMOD 3] ∧ v ≡ -eps n [ZMOD 3]) ∧
    ((∀ a : Fin 3 → ℤ, (∃ t b d : ℤ, ∑ i, a i • Z n i = frame triple n t b d) ↔
      (∑ i, a i) ≡ 0 [ZMOD 3]) ∧
      Function.Surjective (fun a : Fin 3 → ℤ => ((∑ i, a i : ℤ) : ZMod 3))) ∧
    (∀ x : Middle n, x ∈ L quadruple n ↔ ∃ a b d : ℤ, x = frame quadruple n a b d) ∧
    (∀ j k, meet (Z n j) (Z n k) = (3 : ℂ)^(n-2) *
      (((2*n).choose n : ℂ) + (eps n : ℂ)*(3*(if j = k then (1 : ℂ) else 0) - 1))) ∧
    (∀ z : Fin 3 → Middle n, LiftGeometry z → ∃ e : Equiv.Perm (Fin 3), ∀ i, z i = Z n (e i)) :=
  ⟨Z_formula n,Z_reversal (by omega),fun c => rational_plane c hn,basis_lattice hn,triple_lattice hn,mod_three hn,old_lattice hn,
    quadruple_lattice hn,
    Z_meet hn,fun _ => identify_lifts hn⟩

/-! ## Theorem 1.1 -/

/-- Possible products of p distinct elementary divisors. The number
of threes is r, the number of ones is p-r, both at most n. -/
def products (n p : ℕ) := Finset.Icc (p-n) (min p n)

theorem elementary_gcd (hp : k ≤ 2*n) :
    (products n k).gcd (fun i => (3 : ℕ)^i) = 3^(k-n) := by
  apply Nat.dvd_antisymm
  · exact Finset.gcd_dvd (b := k-n) (by simp [products]; omega)
  · refine Finset.dvd_gcd fun i hi => pow_dvd_pow _ ?_
    exact (Finset.mem_Icc.mp hi).1

/-- Content of the actual exterior class. All integer multiples of the
displayed primitive generator, and no other points on its complex line. -/
def generator (n k : ℕ) : Coh n :=
  ((3 : ℂ)^(k-n))⁻¹ • divided (θ triple n) k

theorem primitive_line (hp : k ≤ 2*n) (s : ℂ) :
    s • divided (θ triple n) k ∈ HZ n (2*k) ↔
      ∃ a : ℤ, s = (a : ℂ) / 3^(k-n) := by
  constructor
  · let i := min k n
    let j := k-n
    have e : k = i+j := by unfold i j; omega
    have h (a b : ℕ) (ha : a ≤ n) (hb : b ≤ n) :
        s • divided (θ triple n) (a+b) ∈ HZ n (2*(a+b)) → IsInt (s*3^b) := by
      intro hz
      have hm := row_int (select_int triple n a b)
        (x := s • ⟨_,divided_mem (θ triple n) (a+b)⟩) hz
      rw [map_smul,smul_eq_mul,select_A _ ha hb,matrices.2.2.1] at hm
      norm_num at hm
      exact hm
    intro hz
    rw [e] at hz
    obtain ⟨a,he⟩ := h i j (min_le_right _ _) (by unfold j; omega) hz
    exact ⟨a,(eq_div_iff (by positivity)).mpr he⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨x,hx,e⟩ := (theta_good n).1 k
    rw [e,smul_smul,div_mul_cancel₀ _ (by positivity)]
    exact hz_smul a hx


def leastDegree (n : ℕ) : ℝ := 3^(n-1) * ((2*n).factorial : ℝ) / n.factorial

lemma least_pos (n : ℕ) : 0 < leastDegree n := by unfold leastDegree; positivity

lemma degree_scale (hn : 0 < n) (t : ℝ) (c : ℂ) :
    degree (realClass n t c) = 3*t*leastDegree n := by
  rw [degree_formula hn, leastDegree, show (3 : ℝ)^n = 3^(n-1)*3 by
    rw [← pow_succ,Nat.sub_add_cancel hn]]
  ring

lemma degree_Z (hn : 0 < n) (j : Fin 3) : degree (Z n j) = leastDegree n := by
  rw [Z,degree_scale hn]
  ring

def Candidates (n : ℕ) : Set (Middle n) := {x | (x : Coh n) ∈ HZ n (2*n) ∧
    ∃ t c, x = realClass n t c ∧ 0 < t ∧ ‖c‖ ≤ t}

lemma Z_candidate (j : Fin 3) : Z n j ∈ Candidates n :=
  ⟨Z_integral n j,1/3,coeff n j,rfl,by norm_num,(coeff_norm _ _).le⟩

lemma minimum_bound (hn : 2 ≤ n) {x : Middle n} (hx : x ∈ Candidates n) :
    leastDegree n ≤ degree x ∧ (degree x = leastDegree n ↔ ∃ j, x = Z n j) := by
  obtain ⟨hz,t,c,rfl,ht,hc⟩ := hx
  have hn' : 0 < n := by omega
  have hz' := hz
  rw [real_frame] at hz'
  obtain ⟨k,hk⟩ := ((triple_lattice hn ..).mp hz').1
  have hk' : 3*t = (k : ℝ) := by exact_mod_cast hk
  have hpos : 0 < (k : ℝ) := by linarith
  have hk1 : 1 ≤ k := by
    have : 0 < k := by exact_mod_cast hpos
    omega
  have ht1 : 1 ≤ 3*t := hk'.symm ▸ (show 1 ≤ (k : ℝ) by exact_mod_cast hk1)
  constructor
  · rw [degree_scale hn']
    exact le_mul_of_one_le_left (least_pos n).le ht1
  constructor
  · intro h
    rw [degree_scale hn'] at h
    have ht3 := mul_right_cancel₀ (least_pos n).ne' (h.trans (one_mul _).symm)
    have hte : t = 1/3 := by linarith
    subst t
    exact minimal_trichotomy hn _ hz hc
  · rintro ⟨j,hj⟩
    rw [hj,degree_Z hn']


/-- The very general member contributes the exclusion of additional
rational Hodge directions. Nonzero effective cycles have positive degree.
The type E is the additive monoid of effective cycles, before taking their
cohomology classes. -/
structure MiddleGeometry (n : ℕ) (E : Type*) [AddCommMonoid E] where
  cl : E →+ Middle n
  lift : Fin 3 → E
  data : LiftGeometry (cl ∘ lift)
  hodge : Set (Middle n)
  generic : ∀ x, x ∈ hodge ↔ x ∈ ℚ ∙ A triple n ⊔ WQ triple n
  cycle : ∀ y, cl y ∈ hodge ∧ (cl y : Coh n) ∈ HZ n (2*n)
  ample : ∀ y, y ≠ 0 → 0 < degree (cl y)
  gram : ∀ y t c, cl y = realClass n t c → Restriction n t c

variable {E : Type*} [AddCommMonoid E]

lemma middle_candidate (hn : 2 ≤ n) (g : MiddleGeometry n E) (y : E) (hy : y ≠ 0) :
    g.cl y ∈ Candidates n := by
  obtain ⟨hc,hz⟩ := g.cycle y
  have hl : g.cl y ∈ L triple n := ⟨(g.generic _).mp hc,hz⟩
  obtain ⟨a,ha,_⟩ := (basis_lattice hn _).mp hl
  let t : ℝ := ∑ i, (a i : ℝ)*(1/3)
  let c := ∑ i, (a i : ℂ)*coeff n i
  have he : g.cl y = realClass n t c := by
    rw [← ha]
    simp only [Z,realClass,t,c,← Int.cast_smul_eq_zsmul ℂ,smul_add,smul_smul,
      Finset.sum_add_distrib,← Finset.sum_smul,Complex.ofReal_sum,map_mul,map_sum,
      map_intCast,Complex.ofReal_mul,Complex.ofReal_intCast]
  have hp := g.ample y hy
  rw [he] at hp
  have h := lemma_4_1_effective_bound hn t c (g.gram y t c he)
  exact ⟨hz,t,c,he,h.2.2.2.2.1.mp hp,h.1⟩

lemma degree_add (x y : Middle n) : degree (x+y) = degree x + degree y := by
  simp [degree,add_mul]

/-- An atom of the effective cycle monoid is one irreducible component
with multiplicity one. This follows from the minimum, without assumptions
on the degree or birationality of each Abel map. -/
theorem geometric_minimum (hn : 2 ≤ n) (g : MiddleGeometry n E) :
    (∀ x, x ∈ g.hodge ∧ (x : Coh n) ∈ HZ n (2*n) ↔
      ∃! a : Fin 3 → ℤ, ∑ i, a i • g.cl (g.lift i) = x) ∧
    (∀ y, y ≠ 0 → leastDegree n ≤ degree (g.cl y) ∧
      (degree (g.cl y) = leastDegree n ↔ ∃ i, g.cl y = g.cl (g.lift i))) ∧
    (∀ i, degree (g.cl (g.lift i)) = leastDegree n ∧ g.lift i ≠ 0 ∧
      ∀ a b, g.lift i = a+b → a = 0 ∨ b = 0) := by
  obtain ⟨e,he⟩ := identify_lifts hn g.data
  have he' (i) : g.cl (g.lift i) = Z n (e i) := he i
  have hdeg (i) : degree (g.cl (g.lift i)) = leastDegree n := by
    rw [he',degree_Z (by omega)]
  have hb (y : E) (hy : y ≠ 0) := minimum_bound hn (middle_candidate hn g y hy)
  refine ⟨fun x => ?_,fun y hy => ⟨(hb y hy).1,?_⟩,fun i => ⟨hdeg i,?_,?_⟩⟩
  · rw [g.generic]
    change x ∈ L triple n ↔ _
    rw [basis_lattice hn]
    have re (a : Fin 3 → ℤ) :
        ∑ i, a i • g.cl (g.lift i) = ∑ i, (a ∘ e.symm) i • Z n i := by
      rw [← Equiv.sum_comp e (fun i => (a ∘ e.symm) i • Z n i)]
      simp [he']
    constructor
    · rintro ⟨a,ha,_⟩
      refine ⟨a ∘ e,by dsimp only; rw [re]; simpa [Function.comp_def] using ha,fun b hb' => ?_⟩
      dsimp only at hb'
      rw [re] at hb'
      have eq := expansion_inj hn (hb'.trans ha.symm)
      funext i
      simpa using congrFun eq (e i)
    · rintro ⟨a,ha,_⟩
      rw [re] at ha
      exact ⟨_,ha,fun y hy => expansion_inj hn (hy.trans ha.symm)⟩
  · rw [(hb y hy).2]
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨e.symm j,by rw [he',e.apply_symm_apply,hj]⟩
    · rintro ⟨i,hi⟩; exact ⟨e i,hi.trans (he' i)⟩
  · intro hi
    have hz := hdeg i
    rw [hi,map_zero,show degree (0 : Middle n) = 0 by simp [degree]] at hz
    exact (least_pos n).ne hz
  · intro a b heq
    by_contra! h
    have hd := hdeg i
    rw [heq,map_add,degree_add] at hd
    linarith [(hb a h.1).1,(hb b h.2).1,least_pos n]


/-- Specializing to the free monoid of effective cycles on an index type
of integral subvarieties turns indecomposability into multiplicity one. -/
theorem multiplicity_one (hn : 2 ≤ n) {X : Type*} (g : MiddleGeometry n (X →₀ ℕ)) (i : Fin 3) :
    ∃ x : X, g.lift i = Finsupp.single x 1 := by
  classical
  obtain ⟨_,hne,hatom⟩ := (geometric_minimum hn g).2.2 i
  obtain ⟨x,hx⟩ : ∃ x, g.lift i x ≠ 0 := by
    by_contra! h
    exact hne (Finsupp.ext h)
  let a := Finsupp.single x (1 : ℕ)
  have ha : a ≤ g.lift i := by
    intro j
    unfold a
    rw [Finsupp.single_apply]
    split
    · subst j; omega
    · exact Nat.zero_le _
  have hnz : a ≠ 0 := by simp [a]
  have h := (hatom a (g.lift i - a) (add_tsub_cancel_of_le ha).symm).resolve_left hnz
  exact ⟨x,le_antisymm (tsub_eq_zero_iff_le.mp h) ha⟩

theorem distinct_Z (hn : 2 ≤ n) : Function.Injective (Z n) := by
  intro i j h
  have he : (fun k => if i = k then (1 : ℤ) else 0) =
      (fun k => if j = k then (1 : ℤ) else 0) := by
    apply expansion_inj hn
    simp [ite_smul,h]
  exact (show j = i by simpa using congrFun he i).symm

/-- Outside the middle, the geometric information consists of the
rational Hodge line and one top pairing. For p<n use the translated
Abel locus, for p>n the addition map on the (2n-p)-th symmetric power.
No assertion of primitivity or of equality of classes is an input. -/
structure OtherGeometry (n p : ℕ) where
  hodge : Set (Coh n)
  effective : Set (Coh n)
  generic : ∀ x, x ∈ hodge ↔ ∃ q : ℚ, x = (q : ℂ) • divided (θ triple n) p
  cycle : effective ⊆ hodge
  pairing : p ≤ 2*n → ∃ y : ⋀[ℂ]^(2*p) (Forms n), (y : Coh n) ∈ effective ∧
    integrate n ((y : Coh n) * divided (θ triple n) (2*n-p)) =
      ((2*n).choose p : ℂ) * 3^(min n (2*n-p))

lemma divided_pair (hp : k ≤ 2*n) :
    integrate n (divided (θ triple n) k * divided (θ triple n) (2*n-k)) =
      ((2*n).choose k : ℂ) * 3^n := by
  have h : ((2*n).choose k : ℂ) * k.factorial * (2*n-k).factorial = (2*n).factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hp
  have hc : ((2*n).choose k : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hp).ne'
  have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hd : ((2*n-k).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have e : divided (θ triple n) k * divided (θ triple n) (2*n-k) =
      ((2*n).choose k : ℂ) • divided (θ triple n) (2*n) := by
    rw [divided,divided,smul_mul_assoc,mul_smul_comm,← pow_add,Nat.add_sub_of_le hp,
      divided,smul_smul,smul_smul]
    congr 1
    rw [← h]
    field_simp
  rw [e,map_smul,integral_top,χ_triple,smul_eq_mul]
  push_cast
  rfl

theorem effective_generator (hp : k ≤ 2*n) (g : OtherGeometry n k) :
    generator n k ∈ g.effective ∧
    ∀ x, x ∈ g.hodge ∧ x ∈ HZ n (2*k) ↔ ∃ a : ℤ, x = a • generator n k := by
  have he : generator n k ∈ g.effective := by
    obtain ⟨y,hy,h⟩ := g.pairing hp
    obtain ⟨q,hq⟩ := (g.generic _).mp (g.cycle hy)
    rw [hq,smul_mul_assoc,map_smul,smul_eq_mul,divided_pair hp] at h
    have hc : ((2*n).choose k : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hp).ne'
    have e : (q : ℂ) = ((3 : ℂ)^(k-n))⁻¹ := by
      apply mul_right_cancel₀ (mul_ne_zero hc (by positivity : (3 : ℂ)^n ≠ 0))
      rw [h]
      have hh : (3 : ℂ)^n = 3^(k-n)*3^(min n (2*n-k)) := by
        rw [← pow_add,show k-n+min n (2*n-k) = n by omega]
      rw [hh]
      field_simp
    rw [generator,← e,← hq]
    exact hy
  refine ⟨he, fun x => ?_⟩
  constructor
  · rintro ⟨hx,hz⟩
    obtain ⟨q,rfl⟩ := (g.generic _).mp hx
    obtain ⟨a,ha⟩ := (primitive_line hp q).mp hz
    exact ⟨a,by rw [ha,generator,← Int.cast_smul_eq_zsmul ℂ,smul_smul,div_eq_mul_inv]⟩
  · rintro ⟨a,rfl⟩
    rw [generator,← Int.cast_smul_eq_zsmul ℂ,smul_smul,← div_eq_mul_inv]
    exact ⟨(g.generic _).mpr ⟨(a : ℚ)/3^(k-n),by push_cast; rfl⟩,
      (primitive_line hp _).mpr ⟨a,rfl⟩⟩


/-- The content computation and sharp minimum in the marked lattice.
The final implications identify the geometric conclusions under
the separated input records above. -/
theorem theorem_1_1_gcd (hn : 2 ≤ n) :
    (∀ p ≤ 2*n, (products n p).gcd (fun i => (3 : ℕ)^i) = 3^(p-n) ∧
      ∀ s : ℂ, s • divided (θ triple n) p ∈ HZ n (2*p) ↔
        ∃ a : ℤ, s = (a : ℂ) / 3^(p-n)) ∧
    Function.Injective (Z n) ∧
    IsLeast (degree '' Candidates n) (leastDegree n) ∧
    (∀ x ∈ Candidates n, degree x = leastDegree n ↔ ∃ j, x = Z n j) ∧
    (∀ j, degree (Z n j) = 3^(n-1) * ((2*n).factorial : ℝ) / n.factorial) ∧
    (∀ (E : Type) [AddCommMonoid E] (g : MiddleGeometry n E),
      (∀ x, x ∈ g.hodge ∧ (x : Coh n) ∈ HZ n (2*n) ↔
        ∃! a : Fin 3 → ℤ, ∑ i, a i • g.cl (g.lift i) = x) ∧
      (∀ y, y ≠ 0 → leastDegree n ≤ degree (g.cl y) ∧
        (degree (g.cl y) = leastDegree n ↔ ∃ i, g.cl y = g.cl (g.lift i))) ∧
      (∀ i, degree (g.cl (g.lift i)) = leastDegree n ∧ g.lift i ≠ 0 ∧
        ∀ a b, g.lift i = a+b → a = 0 ∨ b = 0)) ∧
    (∀ (X : Type) (g : MiddleGeometry n (X →₀ ℕ)) (i : Fin 3),
      ∃ x : X, g.lift i = Finsupp.single x 1) ∧
    (∀ p ≤ 2*n, p ≠ n → ∀ g : OtherGeometry n p, generator n p ∈ g.effective ∧
      ∀ x, x ∈ g.hodge ∧ x ∈ HZ n (2*p) ↔ ∃ a : ℤ, x = a • generator n p) := by
  have hn' : 0 < n := by omega
  refine ⟨fun _ hp => ⟨elementary_gcd hp, primitive_line hp⟩,distinct_Z hn,
    ⟨⟨Z n 0,Z_candidate 0,degree_Z hn' 0⟩,?_⟩,fun _ hx => (minimum_bound hn hx).2,
    degree_Z hn',fun _ _ => geometric_minimum hn,fun _ => multiplicity_one hn,
    fun _ hp _ => effective_generator hp⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (minimum_bound hn hx).1

end Proofs.CyclicPryms.CP_A2
