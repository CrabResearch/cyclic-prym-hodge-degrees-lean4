import Proofs.CyclicPryms.CP_A1_SymplecticPfaffian
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic

/-!
# Cyclic Pryms, the two monodromy calculations

The pencil acts on individual points of a fibre and on choices of lifts.
These are different actions. The connected algebraic monodromy in §6
acts instead on the primitive representation.
-/
noncomputable section
open Module Equiv
open scoped ComplexConjugate
namespace Proofs.CyclicPryms.CP_A3

section Octic
open Polynomial

def octic {R : Type} [CommRing R] (x : R) : R :=
  x^8 - 8*x^7 + 13*x^6 + 23*x^5 - 16*x^4 - 46*x^3 + 37*x^2 + 23*x + 5

theorem octic_expansion {R : Type} [CommRing R] (x : R) :
    (1+x)^3 * (x*(x-1)*(x-2)*(x-3)*(x-4)) - (x-5)*(1+x^2)^3 = octic x := by
  unfold octic
  ring

private theorem bezout {R : Type} [CommRing R] (x : R) :
    (-x^6+2*x^5-3*x^4-x^3+x^2-3*x-2) * octic x +
      (x^7-3*x^6+3*x^5+2*x^4+3*x^3+2*x+2) *
        (8*x^7-56*x^6+78*x^5+115*x^4-64*x^3-138*x^2+74*x+23) =
    1 + 7 * (x^14-10*x^13+34*x^12-35*x^11-33*x^10+44*x^9+101*x^8-41*x^7-
      58*x^6+7*x^5+77*x^4-48*x^3-38*x^2+19*x+5) := by
  unfold octic
  ring

/-- The affine discriminant test is in characteristic seven. The exclusions
of the branch locus and of the two coefficient zero sets are over ℂ. -/
theorem genus_5_octic_mod_7 :
    IsCoprime (octic (X : (ZMod 7)[X])) (derivative (octic (X : (ZMod 7)[X]))) ∧
    (∀ x : ℂ, octic x = 0 →
      x*(x-1)*(x-2)*(x-3)*(x-4)*(x-5)*(1+x)*(1+x^2) ≠ 0) ∧
    octic (0 : ℚ) / octic (1 : ℚ) = 5/4 * (1/2)^3 := by
  refine ⟨?_, ?_, by norm_num [octic]⟩
  · let x := (X : (ZMod 7)[X])
    have hd : derivative (octic x) =
        8*x^7-56*x^6+78*x^5+115*x^4-64*x^3-138*x^2+74*x+23 := by
      norm_num [octic, x, derivative_mul, derivative_X_pow]
      simp only [map_ofNat]
      ring
    have h7 : (7 : (ZMod 7)[X]) = 0 := by
      simpa only [map_ofNat, map_zero] using congrArg (C : ZMod 7 →+* (ZMod 7)[X]) (show (7 : ZMod 7) = 0 by decide)
    refine ⟨-x^6+2*x^5-3*x^4-x^3+x^2-3*x-2, x^7-3*x^6+3*x^5+2*x^4+3*x^3+2*x+2, ?_⟩
    rw [hd, bezout, h7, zero_mul, add_zero]
  · intro x hx
    have hb : 1+x^2 ≠ 0 := by
      intro he
      have hz : (680 : ℂ) = 0 := by
        unfold octic at hx
        linear_combination (-5*x-3)*hx +
          (5*x^7-37*x^6+36*x^5+191*x^4-47*x^3-469*x^2+94*x+695)*he
      norm_num at hz
    have ha : 1+x ≠ 0 := by
      intro he
      have : x = -1 := by linear_combination he
      norm_num [this, octic] at hx
    refine mul_ne_zero (mul_ne_zero ?_ ha) hb
    simp only [ne_eq, mul_eq_zero, sub_eq_zero]
    rintro (((((h|h)|h)|h)|h)|h) <;> norm_num [h, octic] at hx
end Octic

section Pencil
open SemidirectProduct Multiplicative
variable {d : ℕ}

abbrev Labels (d : ℕ) := Fin d → ZMod 3
abbrev Shifts (d : ℕ) := Multiplicative (Labels d)

def permute (d : ℕ) : Perm (Fin d) →* MulAut (Shifts d) where
  toFun σ :=
    { toFun := fun a => ofAdd (a.toAdd ∘ σ.symm)
      invFun := fun a => ofAdd (a.toAdd ∘ σ)
      left_inv := fun a => by simp [Function.comp_def]
      right_inv := fun a => by simp [Function.comp_def]
      map_mul' := fun _ _ => rfl }
  map_one' := rfl
  map_mul' _ _ := rfl

abbrev Wreath (d : ℕ) := Shifts d ⋊[permute d] Perm (Fin d)
def shift (a : Labels d) : Wreath d := inl (ofAdd a)
def purePerm (σ : Perm (Fin d)) : Wreath d := inr σ

def total (d : ℕ) : Wreath d →* Multiplicative (ZMod 3) where
  toFun g := ofAdd (∑ i, g.left.toAdd i)
  map_one' := by change ofAdd (∑ _ : Fin d, (0 : ZMod 3)) = 1; simp
  map_mul' g h := by
    change ofAdd (∑ i, (g.left.toAdd i + h.left.toAdd (g.right.symm i))) = _
    rw [Finset.sum_add_distrib, Equiv.sum_comp]
    rfl

/-- N in §3, with multiplicative notation on the deck transformations. -/
def N (d : ℕ) : Subgroup (Shifts d) := ((total d).comp inl).ker

theorem mem_N (a : Shifts d) : a ∈ N d ↔ ∑ i, a.toAdd i = 0 := by
  rw [N, MonoidHom.mem_ker]
  exact ofAdd.injective.eq_iff

theorem mem_total (g : Wreath d) : g ∈ (total d).ker ↔ g.left ∈ N d := by
  rfl

def diff (i j : Fin d) (s : ZMod 3) : Labels d := Pi.single i s - Pi.single j s

/-- The convention is to add the translation at the destination. -/
def branch (i j : Fin d) (s : ZMod 3) : Wreath d :=
  shift (diff i j s) * purePerm (swap i j)

def BranchLoops (d : ℕ) : Set (Wreath d) :=
  {g | ∃ i j s, i ≠ j ∧ g = branch i j s}

def onPoint (g : Wreath d) (x : Fin d × ZMod 3) : Fin d × ZMod 3 :=
  (g.right x.1, x.2 + g.left.toAdd (g.right x.1))

def onLifts (g : Wreath d) (a : Labels d) : Labels d :=
  g.left.toAdd + a ∘ g.right.symm

theorem onPoint_mul (g h : Wreath d) (x : Fin d × ZMod 3) :
    onPoint (g*h) x = onPoint g (onPoint h x) := by
  refine Prod.ext rfl ?_
  change x.2 + (g.left.toAdd (g.right (h.right x.1)) +
    h.left.toAdd (g.right.symm (g.right (h.right x.1)))) = _
  simp only [onPoint, symm_apply_apply]
  abel

theorem onLifts_mul (g h : Wreath d) (a : Labels d) :
    onLifts (g*h) a = onLifts g (onLifts h a) := by
  funext i
  exact add_assoc (g.left.toAdd i) (h.left.toAdd (g.right.symm i))
    (a (h.right.symm (g.right.symm i)))

def labelled (b : Labels d) : Perm (Fin d) →* Wreath d :=
  (MulAut.conj (shift b)).toMonoidHom.comp inr

lemma labelled_left (b : Labels d) (σ : Perm (Fin d)) :
    (labelled b σ).left.toAdd = b - b ∘ σ.symm := by
  change ((shift b * purePerm σ * (shift b)⁻¹).left).toAdd = _
  rw [shift, purePerm, ← map_inv, mul_left, mul_left, mul_right, left_inl, left_inr,
    right_inl, right_inr, map_one, mul_one, one_mul, left_inl]
  funext i
  exact (sub_eq_add_neg (b i) (b (σ.symm i))).symm

lemma labelled_right (b : Labels d) (σ : Perm (Fin d)) :
    (labelled b σ).right = σ := by
  change (shift b * purePerm σ * (shift b)⁻¹).right = _
  simp [shift, purePerm]

lemma labelled_swap (b : Labels d) (i j : Fin d) :
    labelled b (swap i j) = branch i j (b i - b j) := by
  apply SemidirectProduct.ext
  · apply toAdd.injective
    rw [labelled_left]
    simp only [branch, shift, purePerm, mul_left, right_inl, left_inl, left_inr, map_one, mul_one]
    change b - b ∘ (swap i j).symm = diff i j (b i - b j)
    funext k
    by_cases h : i = j
    · subst j; simp [diff]
    by_cases hi : k = i
    · subst k; simp [diff, h]
    by_cases hj : k = j
    · subst k; simp [diff, Ne.symm h]
    simp [diff, hi, hj, swap_apply_of_ne_of_ne hi hj]
  · rw [labelled_right]
    simp [branch, shift, purePerm]

lemma branch_symm (i j : Fin d) (s : ZMod 3) : branch j i (-s) = branch i j s := by
  rw [branch, branch, swap_comm j i]
  congr 2
  ext k
  simp [diff, Pi.single_apply]
  split_ifs <;> abel

def Joined (H : Subgroup (Wreath d)) (i j : Fin d) : Prop := ∃ s, branch i j s ∈ H

lemma Joined.refl (H : Subgroup (Wreath d)) (i : Fin d) : Joined H i i :=
  ⟨0, by rw [branch, diff, sub_self, show swap i i = (1 : Perm (Fin d)) from swap_self i]; simp [shift, purePerm]⟩

lemma Joined.symm {H : Subgroup (Wreath d)} {i j : Fin d} (h : Joined H i j) :
    Joined H j i := by
  obtain ⟨s, hs⟩ := h
  exact ⟨-s, by rwa [branch_symm]⟩

lemma Joined.trans {H : Subgroup (Wreath d)} {i j k : Fin d}
    (h : Joined H i j) (h' : Joined H j k) : Joined H i k := by
  by_cases hij : i = j
  · rwa [hij]
  by_cases hjk : j = k
  · rwa [← hjk]
  by_cases hik : i = k
  · rw [hik]; exact .refl _ _
  obtain ⟨s, hs⟩ := h
  obtain ⟨t, ht⟩ := h'
  let b : Labels d := fun l => if l = i then s else if l = k then -t else 0
  refine ⟨b i - b k, ?_⟩
  rw [← labelled_swap]
  apply SubmonoidClass.swap_mem_trans (H.comap (labelled b)) (b := j)
  · change labelled b (swap i j) ∈ H
    rw [labelled_swap, show b i - b j = s by simp [b, Ne.symm hij, hjk]]
    exact hs
  · change labelled b (swap j k) ∈ H
    rw [labelled_swap, show b j - b k = t by simp [b, Ne.symm hij, hjk, Ne.symm hik]]
    exact ht

lemma joined_of_mem {S : Set (Wreath d)} (hs : S ⊆ BranchLoops d)
    {g : Wreath d} (hg : g ∈ Subgroup.closure S) :
    ∀ i, Joined (Subgroup.closure S) i (g.right i) := by
  induction hg using Subgroup.closure_induction with
  | mem g h =>
    obtain ⟨i, j, s, _, rfl⟩ := hs h
    have hh : Joined (Subgroup.closure S) i j := ⟨s, Subgroup.subset_closure h⟩
    intro k
    change Joined _ k (swap i j k)
    rw [swap_apply_def]
    split_ifs with hi hj
    · rwa [hi]
    · rw [hj]; exact hh.symm
    · exact .refl _ _
  | one => exact fun i => .refl _ _
  | mul g h _ _ ih jh => exact fun i => (jh i).trans (ih _)
  | inv g _ ih =>
    intro i
    have he := ih (g.right.symm i)
    rw [apply_symm_apply] at he
    exact he.symm

lemma labelled_mem {H : Subgroup (Wreath d)} (r : Fin d)
    (hj : ∀ i, Joined H i r) : ∃ b, ∀ σ, labelled b σ ∈ H := by
  choose f hf using hj
  let b := Function.update f r 0
  have h (i : Fin d) : swap i r ∈ H.comap (labelled b) := by
    change labelled b (swap i r) ∈ H
    by_cases hi : i = r
    · subst i; rw [show swap r r = (1 : Perm (Fin d)) from swap_self r, map_one]; exact H.one_mem
    rw [labelled_swap, show b i - b r = f i by simp [b, hi]]
    exact hf i
  refine ⟨b, fun σ => ?_⟩
  change σ ∈ H.comap (labelled b)
  induction σ using Perm.swap_induction_on with
  | one => exact Subgroup.one_mem _
  | swap_mul σ i j _ ih =>
    apply Subgroup.mul_mem _ _ ih
    apply SubmonoidClass.swap_mem_trans _ (h i)
    rw [swap_comm]
    exact h j

def PointTransitive (H : Subgroup (Wreath d)) : Prop :=
  ∀ x y, ∃ g ∈ H, onPoint g x = y

lemma shift_add (x y : Labels d) : shift (x+y) = shift x * shift y :=
  map_mul inl (ofAdd x) (ofAdd y)

lemma shift_neg (x : Labels d) : shift (-x) = (shift x)⁻¹ := map_inv inl (ofAdd x)

lemma shift_sub (x y : Labels d) : shift (x-y) = shift x * (shift y)⁻¹ := by
  rw [sub_eq_add_neg, shift_add, shift_neg]

lemma shift_comm (g : Wreath d) (x : Labels d) :
    g * shift x = shift (x ∘ g.right.symm) * g := by
  apply SemidirectProduct.ext
  · simp only [shift, mul_left, left_inl, right_inl, map_one, MulAut.one_apply]
    exact mul_comm _ _
  · simp [shift]

lemma shifted_diff (g : Wreath d) (i j : Fin d) (s : ZMod 3) :
    g * shift (diff i j s) * g⁻¹ = shift (diff (g.right i) (g.right j) s) := by
  rw [shift_comm, mul_inv_cancel_right]
  congr 1
  funext k
  simp only [diff, Function.comp_apply, Pi.sub_apply, Pi.single_apply, Equiv.symm_apply_eq]

lemma root_translation {S : Set (Wreath d)} (hs : S ⊆ BranchLoops d)
    (hc : PointTransitive (Subgroup.closure S)) (r : Fin d)
    {b : Labels d} (hb : ∀ σ, labelled b σ ∈ Subgroup.closure S) :
    ∃ i j s, i ≠ j ∧ s ≠ 0 ∧ shift (diff i j s) ∈ Subgroup.closure S := by
  have hnot : ¬ S ⊆ (labelled b).range := by
    intro h
    obtain ⟨g, hg, he⟩ := hc (r,0) (r,1)
    have hle : Subgroup.closure S ≤ (labelled b).range := by rw [Subgroup.closure_le]; exact h
    obtain ⟨σ, rfl⟩ := hle hg
    have hr : σ r = r := by simpa [onPoint, labelled_right] using congrArg Prod.fst he
    have hh := congrArg Prod.snd he
    have hr' : σ.symm r = r := (σ.symm_apply_eq).mpr hr.symm
    simp [onPoint, labelled_left, labelled_right, hr, hr'] at hh
  obtain ⟨g, hg, hn⟩ := Set.not_subset.mp hnot
  obtain ⟨i,j,s,hij,rfl⟩ := hs hg
  refine ⟨i, j, s-(b i-b j), hij, sub_ne_zero.mpr (fun he =>
    hn ⟨swap i j, by rw [labelled_swap, he]⟩), ?_⟩
  have ht := (Subgroup.closure S).mul_mem (Subgroup.subset_closure hg)
    ((Subgroup.closure S).inv_mem (hb (swap i j)))
  rw [labelled_swap, branch, branch, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right,
    ← shift_sub] at ht
  have e : diff i j (s-(b i-b j)) = diff i j s - diff i j (b i-b j) := by
    funext k
    simp only [diff, Pi.sub_apply, Pi.single_apply]
    split_ifs <;> abel
  rwa [e]

lemma all_translations {H : Subgroup (Wreath d)} {b : Labels d}
    (hb : ∀ σ, labelled b σ ∈ H) {i j : Fin d} {s : ZMod 3}
    (hij : i ≠ j) (hs : s ≠ 0) (ht : shift (diff i j s) ∈ H)
    (a : Labels d) (ha : ∑ k, a k = 0) : shift a ∈ H := by
  have hroot (t : ZMod 3) : shift (diff i j t) ∈ H := by
    have hz : ∀ s t : ZMod 3, s ≠ 0 → t = 0 ∨ t = s ∨ t = -s := by decide
    rcases hz s t hs with rfl | rfl | rfl
    · simp [diff, shift]
    · exact ht
    · have e : diff i j (-s) = - diff i j s := by
        funext k
        simp [diff, Pi.single_apply]
        split_ifs <;> abel
      rw [e, shift_neg]
      exact H.inv_mem ht
  have hk (k : Fin d) : shift (diff k j (a k)) ∈ H := by
    by_cases h : j = k
    · subst k; simp [diff, shift]
    have hh := H.mul_mem (H.mul_mem (hb (swap i k)) (hroot (a k)))
      (H.inv_mem (hb (swap i k)))
    rwa [shifted_diff, labelled_right, swap_apply_left, swap_apply_of_ne_of_ne hij.symm h] at hh
  have he : ∑ k, diff k j (a k) = a := by
    funext l
    simp only [diff, Finset.sum_apply, Pi.sub_apply, Finset.sum_sub_distrib, Fintype.sum_pi_single]
    by_cases e : l = j <;> simp [e, ha]
  let K : AddSubgroup (Labels d) :=
    { carrier := {v | shift v ∈ H}
      zero_mem' := by change shift 0 ∈ H; simp [shift]
      add_mem' := fun hx hy => by change shift _ ∈ H; rw [shift_add]; exact H.mul_mem hx hy
      neg_mem' := fun hx => by change shift _ ∈ H; rw [shift_neg]; exact H.inv_mem hx }
  change a ∈ K
  exact he ▸ (K.sum_mem (t := Finset.univ) (f := fun k => diff k j (a k)) (fun k _ => hk k))

lemma generate_kernel (hd : 0 < d) {S : Set (Wreath d)} (hs : S ⊆ BranchLoops d)
    (hc : PointTransitive (Subgroup.closure S)) : Subgroup.closure S = (total d).ker := by
  have hu : Subgroup.closure S ≤ (total d).ker := by
    rw [Subgroup.closure_le]
    intro g hg
    obtain ⟨i,j,s,_,rfl⟩ := hs hg
    change branch i j s ∈ (total d).ker
    rw [mem_total, mem_N]
    simp only [branch, shift, purePerm, mul_left, right_inl, left_inl, left_inr, map_one, mul_one]
    change ∑ k, diff i j s k = 0
    simp [diff, Finset.sum_sub_distrib, Pi.single_apply]
  let r : Fin d := ⟨0, hd⟩
  obtain ⟨b,hb⟩ := labelled_mem (H := Subgroup.closure S) r (fun i => by
    obtain ⟨g,hg,he⟩ := hc (i,0) (r,0)
    have hr : g.right i = r := congrArg Prod.fst he
    rw [← hr]
    exact joined_of_mem hs hg i)
  obtain ⟨i,j,s,hij,hs',ht⟩ := root_translation hs hc r hb
  refine le_antisymm hu fun g hg => ?_
  let u := g * (labelled b g.right)⁻¹
  have h : u ∈ (total d).ker := (total d).ker.mul_mem hg ((total d).ker.inv_mem (hu (hb _)))
  have he : shift u.left.toAdd = u := by
    refine SemidirectProduct.ext rfl ?_
    simp [shift, u, labelled_right]
  have hm := all_translations hb hij hs' ht u.left.toAdd ((mem_N _).mp ((mem_total _).mp h))
  rw [he] at hm
  simpa [u] using (Subgroup.closure S).mul_mem hm (hb g.right)

lemma permute_mem (σ : Perm (Fin d)) (x : N d) : permute d σ x.val ∈ N d := by
  rw [mem_N]
  exact (Equiv.sum_comp σ.symm x.val.toAdd).trans ((mem_N _).mp x.property)

def actionN (d : ℕ) : Perm (Fin d) →* MulAut (N d) where
  toFun σ :=
    { toFun := fun x => ⟨_, permute_mem σ x⟩
      invFun := fun x => ⟨_, permute_mem σ⁻¹ x⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun x => Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (map_mul (permute d σ) x.val y.val) }
  map_one' := by ext x; rfl
  map_mul' := by intros; ext x; rfl

def splitKernel (d : ℕ) : (total d).ker ≃* (N d ⋊[actionN d] Perm (Fin d)) where
  toFun g := ⟨⟨g.val.left, g.property⟩, g.val.right⟩
  invFun x := ⟨⟨x.left.val,x.right⟩,x.left.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

lemma index_three {G : Type} [Group G] (f : G →* Multiplicative (ZMod 3))
    (h : Function.Surjective f) : f.ker.index = 3 := by
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr h, Subgroup.card_top]
  exact Nat.card_congr (toAdd : Multiplicative (ZMod 3) ≃ ZMod 3) |>.trans
    (by rw [Nat.card_eq_fintype_card, ZMod.card])

lemma choices_orbit (a b : Labels d) :
    (∃ g ∈ (total d).ker, onLifts g a = b) ↔ ∑ i, a i = ∑ i, b i := by
  constructor
  · rintro ⟨g,hg,rfl⟩
    simp only [onLifts, Pi.add_apply, Function.comp_apply, Finset.sum_add_distrib,
      Equiv.sum_comp, (mem_N _).mp ((mem_total _).mp hg), zero_add]
  · intro he
    refine ⟨shift (b-a), ?_, sub_add_cancel b a⟩
    rw [mem_total, mem_N]
    change ∑ i, (b i - a i) = 0
    rw [Finset.sum_sub_distrib, he, sub_self]

/-- Every transitive system of simple branch loops of the triple cover
generates the full split kernel. No pure permutations or deck differences
are assumed to belong to the group. -/
theorem prop_5_1_monodromy_group (hd : 0 < d) {S : Set (Wreath d)} (hs : S ⊆ BranchLoops d)
    (hc : PointTransitive (Subgroup.closure S)) :
    Subgroup.closure S = (total d).ker ∧ (Subgroup.closure S).index = 3 ∧
    Nonempty (Subgroup.closure S ≃* (N d ⋊[actionN d] Perm (Fin d))) ∧
    (N d).index = 3 ∧ Nat.card (N d) = 3^(d-1) ∧
    Nat.card (Subgroup.closure S) = 3^(d-1) * d.factorial ∧
    (∀ a b : Labels d, (∃ g ∈ Subgroup.closure S, onLifts g a = b) ↔
      ∑ i, a i = ∑ i, b i) := by
  have hsur : Function.Surjective ((total d).comp (inl : Shifts d →* Wreath d)) := by
    intro a
    refine ⟨ofAdd (Pi.single (⟨0,hd⟩ : Fin d) a.toAdd), ?_⟩
    apply toAdd.injective
    change ∑ i : Fin d, Pi.single (⟨0,hd⟩ : Fin d) a.toAdd i = a.toAdd
    simp [Pi.single_apply]
  have hi : (N d).index = 3 := index_three _ hsur
  have hcard : Nat.card (N d) = 3^(d-1) := by
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 3)
    have h := (N d).card_mul_index
    rw [hi, Nat.card_congr (toAdd : Shifts d ≃ Labels d), Nat.card_eq_fintype_card (α := Labels d)] at h
    rw [h, ← pow_succ, Nat.sub_add_cancel hd]
    simp [Labels, ZMod.card]
  rw [generate_kernel hd hs hc]
  refine ⟨rfl, index_three _ (fun a => ?_), ⟨splitKernel d⟩, hi, hcard, ?_, choices_orbit⟩
  · obtain ⟨b,hb⟩ := hsur a
    exact ⟨inl b,hb⟩
  · rw [Nat.card_congr ((splitKernel d).toEquiv.trans equivProd), Nat.card_prod, hcard,
      Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

lemma point_step (i j : Fin d) (h : i ≠ j) (a b : ZMod 3) :
    onPoint (branch j i (b-a)) (i,a) = (j,b) := by
  simp only [onPoint, branch, shift, purePerm, mul_right, right_inl, right_inr, one_mul,
    swap_apply_right, mul_left, left_inl, left_inr, map_one, mul_one, toAdd_ofAdd]
  simp [diff, h.symm]

/-- The full branch set is transitive for every degree at least two.
This gives an unconditional generating set, in addition to the result
for an arbitrary transitive family of actual pencil loops. -/
lemma all_branches_transitive (hd : 2 ≤ d) : PointTransitive (Subgroup.closure (BranchLoops d)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩
  by_cases hij : i = j
  · subst j
    obtain ⟨k,hk⟩ : ∃ k : Fin d, k ≠ i := by
      by_cases h : i.val = 0
      · exact ⟨⟨1,by omega⟩,fun he => by have := congrArg Fin.val he; simp [h] at this⟩
      exact ⟨⟨0,by omega⟩,fun he => h (congrArg Fin.val he.symm)⟩
    refine ⟨branch i k (b-0) * branch k i (0-a),
      Subgroup.mul_mem _ (Subgroup.subset_closure ⟨i,k,_,hk.symm,rfl⟩)
        (Subgroup.subset_closure ⟨k,i,_,hk,rfl⟩), ?_⟩
    rw [onPoint_mul, point_step _ _ hk.symm, point_step _ _ hk]
  · exact ⟨branch j i (b-a),Subgroup.subset_closure ⟨j,i,_,Ne.symm hij,rfl⟩,point_step i j hij a b⟩

theorem full_branch_generation (hd : 2 ≤ d) :
    Subgroup.closure (BranchLoops d) = (total d).ker :=
  generate_kernel (by omega) (Set.Subset.refl _) (all_branches_transitive hd)

def fibreEquiv (r : Fin d) (s : ZMod 3) :
    N d ≃ {v : Labels d // ∑ i, v i = s} where
  toFun x := ⟨x.val.toAdd + Pi.single r s, by
    simp [Finset.sum_add_distrib, (mem_N _).mp x.property, Pi.single_apply]⟩
  invFun v := ⟨ofAdd (v.val - Pi.single r s), by
    rw [mem_N]
    simp [Finset.sum_sub_distrib, v.property, Pi.single_apply]⟩
  left_inv x := Subtype.ext (toAdd.injective (add_sub_cancel_right _ _))
  right_inv v := Subtype.ext (sub_add_cancel _ _)

theorem choices_per_sum (hd : 2 ≤ d) (s : ZMod 3) :
    Nat.card {v : Labels d // ∑ i, v i = s} = 3^(d-1) := by
  let r : Fin d := ⟨0,by omega⟩
  rw [← Nat.card_congr (fibreEquiv r s)]
  exact (prop_5_1_monodromy_group (by omega : 0 < d) (Set.Subset.refl _)
    (all_branches_transitive hd)).2.2.2.2.1

theorem genus_five_lift_count (s : ZMod 3) :
    Nat.card {v : Labels 8 // ∑ i, v i = s} = 2187 := by
  rw [choices_per_sum (by decide : 2 ≤ 8)]
  norm_num

end Pencil

open HodgeLean.Foundations.Symplectic HodgeLean.Foundations.Lefschetz
open CP_A1

section ExteriorAction
variable {V : Type} [AddCommGroup V] [Module ℂ V] {d k : ℕ}
abbrev Sides (d : ℕ) := Fin d ⊕ Fin d
local notation "EA" => ExteriorAlgebra ℂ V
local notation "ι" => ExteriorAlgebra.ι ℂ
variable (B : Basis (Sides d) ℂ V)

/-- Exterior derivative of a single matrix unit. -/
def replaceOp (i j : Sides d) : Module.End ℂ (EA) :=
  (LinearMap.mul ℂ (EA) (ι (B i))).comp (interior (B.coord j))

/-- Eᵢⱼ on the standard module and −Eⱼᵢ on the dual. -/
def infinitesimal (i j : Fin d) : Module.End ℂ (EA) :=
  replaceOp B (.inl i) (.inl j) - replaceOp B (.inr j) (.inr i)

lemma replace_formula (i j : Sides d) (x : EA) :
    replaceOp B i j x = ι (B i) * interior (B.coord j) x := rfl

lemma replace_prod (i j : Sides d) (v : V) (y : EA) :
    replaceOp B i j (ι v * y) =
      B.coord j v • (ι (B i) * y) + ι v * replaceOp B i j y := by
  rw [replace_formula, replace_formula, interior_ι_mul, mul_sub, mul_smul_comm,
    ← mul_assoc (ι (B i)) (ι v), ι_mul_ι_swap, neg_mul, sub_neg_eq_add, mul_assoc]

lemma replace_derivation (i j : Sides d) (x y : EA) :
    replaceOp B i j (x * y) = replaceOp B i j x * y + x * replaceOp B i j y := by
  induction x using ExteriorAlgebra.induction generalizing y with
  | algebraMap r =>
    rw [replace_formula B i j (algebraMap _ _ _), show
        interior (B.coord j) (algebraMap ℂ (EA) r) = 0 from
        CliffordAlgebra.contractLeft_algebraMap _ _ _, mul_zero, zero_mul, zero_add,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul,
        smul_mul_assoc, one_mul]
  | «ι» v =>
    rw [replace_prod, ← mul_one (ι v), replace_prod, show replaceOp B i j 1 = 0 by
      rw [replace_formula, show interior (B.coord j) 1 = 0 from
        CliffordAlgebra.contractLeft_one _ _, mul_zero]]
    simp
  | add x z hx hz => rw [add_mul, map_add, hx, hz, map_add, add_mul, add_mul]; abel
  | mul x z hx hz =>
    rw [mul_assoc, hx, hz, hx, add_mul, mul_add]
    simp only [mul_assoc, add_assoc]

lemma infinitesimal_prod (i j : Fin d) (x y : EA) :
    infinitesimal B i j (x*y) = infinitesimal B i j x*y + x*infinitesimal B i j y := by
  simp only [infinitesimal, LinearMap.sub_apply, replace_derivation, sub_mul, mul_sub]
  abel

/-- Joint kernel of the off-diagonal units and diagonal differences of sl_d. -/
def slFixed (k : ℕ) : Submodule ℂ (⋀[ℂ]^k V) where
  carrier := {x | (∀ i j, i ≠ j → infinitesimal B i j x = 0) ∧
    ∀ i j, infinitesimal B i i x = infinitesimal B j j x}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx,dx⟩ ⟨hy,dy⟩
    exact ⟨fun i j h => by simp [hx i j h, hy i j h],
      fun i j => by simp only [Submodule.coe_add, map_add, dx i j, dy i j]⟩
  smul_mem' := by
    rintro a x ⟨hx,dx⟩
    exact ⟨fun i j h => by simp [hx i j h],
      fun i j => by simp only [Submodule.coe_smul, map_smul, dx i j]⟩

def monomial (v : Fin k → Sides d) : EA := ExteriorAlgebra.ιMulti ℂ k (B ∘ v)

lemma replace_monomial (i j : Sides d) (v : Fin k → Sides d) (hv : Function.Injective v) :
    replaceOp B i j (monomial B v) =
      if j ∈ Finset.univ.image v then
        monomial B (fun l => if v l = j then i else v l) else 0 := by
  induction k with
  | zero =>
    simp only [monomial, ExteriorAlgebra.ιMulti_zero_apply, replace_formula,
      show interior (B.coord j) 1 = 0 from CliffordAlgebra.contractLeft_one _ _]
    simp
  | succ k ih =>
    let u := v ∘ Fin.succ
    have hu : Function.Injective u := hv.comp (Fin.succ_injective _)
    have he : Finset.univ.image v = insert (v 0) (Finset.univ.image u) := by
      ext l
      simp [Fin.exists_fin_succ, u, eq_comm]
    have hstep (w : Fin (k+1) → Sides d) :
        monomial B w = ι (B (w 0)) * monomial B (w ∘ Fin.succ) := by
      rw [monomial, ExteriorAlgebra.ιMulti_succ_apply]; rfl
    rw [hstep, replace_prod, ih u hu, he]
    simp only [Finset.mem_insert]
    by_cases h : v 0 = j
    · subst j
      have hn (l : Fin k) : v l.succ ≠ v 0 := fun he => Fin.succ_ne_zero l (hv he)
      have hnot : v 0 ∉ Finset.univ.image u := by simp [u, hn]
      rw [ite_eq_right hnot, ite_eq_left (Or.inl rfl), hstep]
      simp [Basis.coord_apply, Function.comp_def, hn]
    · have hz : B.coord j (B (v 0)) = 0 := by simp [Basis.coord_apply, Ne.symm h]
      rw [hz, zero_smul, zero_add]
      simp only [or_iff_right (Ne.symm h)]
      split_ifs
      · rw [hstep, ite_eq_right h]; rfl
      · rw [mul_zero]

lemma number_monomial (i : Sides d) (v : Fin k → Sides d) (hv : Function.Injective v) :
    replaceOp B i i (monomial B v) =
      (if i ∈ Finset.univ.image v then (1 : ℂ) else 0) • monomial B v := by
  rw [replace_monomial B i i v hv, show (fun l => if v l = i then i else v l) = v by
    funext l; split <;> simp_all]
  simp

lemma replace_det (u : Fin d → Sides d) (hu : Function.Injective u) (i j : Fin d)
    (h : i ≠ j) : replaceOp B (u i) (u j) (monomial B u) = 0 := by
  rw [replace_monomial B _ _ u hu, ite_eq_left (Finset.mem_image_of_mem _ (Finset.mem_univ j))]
  apply (ExteriorAlgebra.ιMulti ℂ d).map_eq_zero_of_eq _ _ h
  simp [hu.ne h]

lemma det_fixed :
    exteriorPower.ιMulti ℂ d (B ∘ Sum.inl) ∈ slFixed B d ∧
    exteriorPower.ιMulti ℂ d (B ∘ Sum.inr) ∈ slFixed B d := by
  constructor
  · change (∀ i j, i ≠ j → infinitesimal B i j (monomial B Sum.inl) = 0) ∧
      ∀ i j, infinitesimal B i i (monomial B Sum.inl) = infinitesimal B j j (monomial B Sum.inl)
    constructor
    · intro i j h
      rw [infinitesimal, LinearMap.sub_apply, replace_det B _ Sum.inl_injective i j h,
        replace_monomial B _ _ _ Sum.inl_injective]
      simp
    · intro i j
      simp [infinitesimal, number_monomial B _ _ Sum.inl_injective]
  · change (∀ i j, i ≠ j → infinitesimal B i j (monomial B Sum.inr) = 0) ∧
      ∀ i j, infinitesimal B i i (monomial B Sum.inr) = infinitesimal B j j (monomial B Sum.inr)
    constructor
    · intro i j h
      rw [infinitesimal, LinearMap.sub_apply, replace_det B _ Sum.inr_injective j i h.symm,
        replace_monomial B _ _ _ Sum.inr_injective]
      simp
    · intro i j
      simp [infinitesimal, number_monomial B _ _ Sum.inr_injective]

lemma kills_omega (i j : Fin d) :
    infinitesimal B i j (sympVec (K := ℂ) (B ∘ Sum.inl) (B ∘ Sum.inr) : EA) = 0 := by
  let ω := sympVec (K := ℂ) (B ∘ Sum.inl) (B ∘ Sum.inr)
  have hc (φ : Dual ℂ V) : interior φ (ω : EA) = ι (contract ω φ) := by
    simpa only [mul_one, show interior φ 1 = 0 from CliffordAlgebra.contractLeft_one _ _,
      mul_zero, zero_add] using interior_sympVec_mul (B ∘ Sum.inl) (B ∘ Sum.inr) φ 1
  rw [infinitesimal, LinearMap.sub_apply, replace_formula, replace_formula, hc, hc,
    contract_sympVec_coord_inl, contract_sympVec_coord_inr, map_neg, mul_neg,
    ι_mul_ι_swap, sub_self]

end ExteriorAction

section Eigenbasis
variable {n : ℕ}
local notation "ι" => ExteriorAlgebra.ι ℂ

def dualFactors (c : Cover) (n : ℕ) : Fin (2*n) → Forms n :=
  interleave (fun i => xb i + conj (ζ c) • yb i) (fun i => -(xa i + conj (ζ c) • ya i))

lemma rotate_pairs {V : Type} [AddCommGroup V] [Module ℂ V] (a b : Fin n → V) :
    pairs b (fun i => -a i) = pairs a b := by
  induction n with
  | zero => simp [pairs]
  | succ n ih =>
    unfold pairs at *
    rw [ιMulti_interleave_succ, ιMulti_interleave_succ, map_neg, mul_neg,
      ι_mul_ι_swap (a _) (b _), neg_neg]
    exact congrArg (· * _) (ih (a ∘ Fin.castSucc) (b ∘ Fin.castSucc))

lemma dual_det (c : Cover) (n : ℕ) :
    exteriorPower.ιMulti ℂ (2*n) (dualFactors c n) = wBar c n := by
  apply Subtype.ext
  exact rotate_pairs (fun i => xa i + conj (ζ c) • ya i) (fun i => xb i + conj (ζ c) • yb i)

lemma frame_exists (c : Cover) (n : ℕ) :
    ∃ B : Basis (Sides (2*n)) ℂ (Forms n),
      B ∘ Sum.inl = factors (ζ c) n ∧ B ∘ Sum.inr = dualFactors c n := by
  let u := factors (ζ c) n
  let v := dualFactors c n
  have hli : LinearIndependent ℂ (Fin.append u v) := by
    by_contra hd
    have h := (ExteriorAlgebra.ιMulti ℂ (2*n+2*n)).map_linearDependent _ hd
    rw [← ExteriorAlgebra.ιMulti_mul_ιMulti] at h
    change (w c n : Coh n) * exteriorPower.ιMulti ℂ (2*n) (dualFactors c n) = 0 at h
    rw [dual_det] at h
    have ht := integral_weil c n
    rw [h, map_zero] at ht
    exact (mul_ne_zero (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero n (m_ne c))) ht.symm
  let B := (Basis.mk hli (hli.span_eq_top_of_card_eq_finrank' (by
    rw [Fintype.card_fin, forms_rank, two_mul (2*n)])).ge).reindex finSumFinEquiv.symm
  refine ⟨B, ?_, ?_⟩
  · funext i; simp [B,u]
  · funext i
    simp only [Function.comp_apply, B, Basis.reindex_apply, Equiv.symm_symm, Basis.coe_mk,
      finSumFinEquiv_apply_right, Fin.append_right]
    rfl

def frame (c : Cover) (n : ℕ) := (frame_exists c n).choose

lemma frame_left (c : Cover) (n : ℕ) : frame c n ∘ Sum.inl = factors (ζ c) n :=
  (frame_exists c n).choose_spec.1

lemma frame_right (c : Cover) (n : ℕ) : frame c n ∘ Sum.inr = dualFactors c n :=
  (frame_exists c n).choose_spec.2

def scale : Cover → ℂ | .triple => 1 | .quadruple => 2

lemma pair_identity {V : Type} [AddCommGroup V] [Module ℂ V] (c : Cover) (a y b t : V) :
    ι (a + ζ c • y) * ι (b + conj (ζ c) • t) +
      ι (b + ζ c • t) * ι (-(a + conj (ζ c) • y)) =
    scale c • (ι a * ι ((CP_A1.p c : ℂ) • b + (q c : ℂ) • t) +
      ι y * ι ((q c : ℂ) • b + (CP_A1.p c : ℂ) • t)) := by
  rw [map_neg, mul_neg, ι_mul_ι_swap (a + _) (b + _), neg_neg]
  have e (z u : ℂ) :
      ι (a + z • y) * ι (b + u • t) + ι (a + u • y) * ι (b + z • t) =
      (2 : ℂ) • (ι a * ι b) + (z+u) • (ι a * ι t + ι y * ι b) +
      (2*(z*u)) • (ι y * ι t) := by
    simp only [map_add, map_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    module
  rw [e, ζ_unit, ζ_conj]
  simp only [map_add, map_smul, mul_add, mul_smul_comm]
  cases c <;> norm_num [scale, CP_A1.p, q, traceCoeff]
  module

lemma frame_omega (c : Cover) (n : ℕ) :
    sympVec (K := ℂ) (frame c n ∘ Sum.inl) (frame c n ∘ Sum.inr) = scale c • θ c n := by
  rw [frame_left, frame_right]
  apply Subtype.ext
  simp only [θ, dualFactors, factors, sympVec, Submodule.coe_sum, Submodule.coe_smul,
    coe_ιMulti_two, interleave, Function.comp_apply]
  let e := reindexHalf n
  have h (f : Half n → Coh n) : ∑ i : Fin (2*n), f (interleaveIdx n i) =
      (∑ i, f (.inl i)) + (∑ i, f (.inr i)) := by
    rw [show interleaveIdx n = ⇑e from rfl, Equiv.sum_comp, Fintype.sum_sum_type]
  rw [h (fun i => ι (Sum.elim (fun l => xa l + ζ c • ya l)
      (fun l => xb l + ζ c • yb l) i) * ι (Sum.elim (fun l => xb l + conj (ζ c) • yb l)
      (fun l => -(xa l + conj (ζ c) • ya l)) i)),
    h (fun i => ι (Sum.elim xa ya i) * ι (Sum.elim
      (fun l => (CP_A1.p c : ℂ) • xb l + (q c : ℂ) • yb l)
      (fun l => (q c : ℂ) • xb l + (CP_A1.p c : ℂ) • yb l) i)),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => pair_identity c _ _ _ _

abbrev PrymFixed (c : Cover) (n p : ℕ) := slFixed (frame c n) (2*p)

def Ap (c : Cover) (n p : ℕ) : ⋀[ℂ]^(2*p) (Forms n) := ⟨divided (θ c n) p, divided_mem _ _⟩

lemma kills_Ap (c : Cover) (n p : ℕ) (i j : Fin (2*n)) :
    infinitesimal (frame c n) i j (divided (θ c n) p) = 0 := by
  have h := kills_omega (frame c n) i j
  rw [frame_omega, Submodule.coe_smul, map_smul] at h
  have hz := (smul_eq_zero.mp h).resolve_left (by cases c <;> norm_num [scale])
  rw [divided, map_smul]
  suffices infinitesimal (frame c n) i j ((θ c n : Coh n)^p) = 0 by simp [this]
  induction p with
  | zero =>
    rw [pow_zero, infinitesimal, LinearMap.sub_apply, replace_formula, replace_formula,
      show ∀ φ : Dual ℂ (Forms n), interior φ 1 = 0 from fun φ =>
        CliffordAlgebra.contractLeft_one _ φ,
      show ∀ φ : Dual ℂ (Forms n), interior φ 1 = 0 from fun φ =>
        CliffordAlgebra.contractLeft_one _ φ, mul_zero, mul_zero, sub_zero]
  | succ p ih => rw [pow_succ, infinitesimal_prod, ih, hz, zero_mul, mul_zero, add_zero]

lemma Ap_fixed (c : Cover) (n p : ℕ) : Ap c n p ∈ PrymFixed c n p :=
  ⟨fun i j _ => kills_Ap c n p i j, fun i j =>
    (kills_Ap c n p i i).trans (kills_Ap c n p j j).symm⟩

lemma W_fixed (c : Cover) (n : ℕ) : W c n ≤ PrymFixed c n n := by
  have h := det_fixed (frame c n)
  rw [frame_left, frame_right, dual_det] at h
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact h.1
  · exact h.2

end Eigenbasis

section Weights
variable {V : Type} [AddCommGroup V] [Module ℂ V] {d k : ℕ}
local notation "EA" => ExteriorAlgebra ℂ V

def supp (v : Fin k → Sides d) := Finset.univ.image v

@[simp] lemma mem_supp {a : Sides d} {v : Fin k → Sides d} :
    a ∈ supp v ↔ ∃ l, v l = a := by simp [supp]

lemma supp_card {v : Fin k → Sides d} (hv : Function.Injective v) :
    (supp v).card = k := by simp [supp, Finset.card_image_of_injective _ hv]

def weight (s : Finset (Sides d)) (i : Fin d) : ℂ :=
  (if Sum.inl i ∈ s then 1 else 0) - (if Sum.inr i ∈ s then 1 else 0)

lemma diagonal_action (B : Basis (Sides d) ℂ V) (i : Fin d)
    (v : Fin k → Sides d) (hv : Function.Injective v) :
    infinitesimal B i i (monomial B v) = weight (supp v) i • monomial B v := by
  rw [infinitesimal, LinearMap.sub_apply, number_monomial B _ _ hv, number_monomial B _ _ hv,
    ← sub_smul]
  rfl

lemma weight_cases {s : Finset (Sides d)} (h : ∀ i j, weight s i = weight s j) :
    s.toLeft = s.toRight ∨
    (s.toLeft = Finset.univ ∧ s.toRight = ∅) ∨ (s.toLeft = ∅ ∧ s.toRight = Finset.univ) := by
  by_cases he : s.toLeft = s.toRight
  · exact Or.inl he
  obtain ⟨i,hi⟩ := not_forall.mp (mt Finset.ext he)
  simp only [Finset.mem_toLeft, Finset.mem_toRight] at hi
  by_cases hl : Sum.inl i ∈ s
  · have hr : Sum.inr i ∉ s := fun e => hi (iff_of_true hl e)
    right; left
    constructor <;> ext j <;> have H := h i j <;>
      simp only [weight, ite_eq_left hl, ite_eq_right hr, Finset.mem_toLeft, Finset.mem_toRight,
        Finset.mem_univ, Finset.notMem_empty, iff_true, iff_false] at * <;>
      split_ifs at H <;> first | assumption | norm_num at H
  · have hr : Sum.inr i ∈ s := by by_contra e; exact hi (iff_of_false hl e)
    right; right
    constructor <;> ext j <;> have H := h i j <;>
      simp only [weight, ite_eq_right hl, ite_eq_left hr, Finset.mem_toLeft, Finset.mem_toRight,
        Finset.mem_univ, Finset.notMem_empty, iff_true, iff_false] at * <;>
      split_ifs at H <;> first | assumption | norm_num at H

/-- Vanishing on an exterior basis vector depends only on the occupied indices. -/
lemma same_support (B : Basis (Sides d) ℂ V) (x : EA)
    {v w : Fin k → Sides d} (_hv : Function.Injective v) (hw : Function.Injective w)
    (he : supp v = supp w) (h : x * monomial B v = 0) : x * monomial B w = 0 := by
  have ht (i : Fin k) : ∃ j, v j = w i := mem_supp.mp (by rw [he]; exact mem_supp.mpr ⟨i,rfl⟩)
  choose f hf using ht
  have hfi : Function.Injective f := fun i j e => hw (by rw [← hf i, ← hf j, e])
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfi)
  have heq : B ∘ w = (B ∘ v) ∘ σ := by funext i; exact congrArg B (hf i).symm
  rw [monomial, heq, AlternatingMap.map_perm, mul_smul_comm]
  exact (congrArg (fun a => Perm.sign σ • a) h).trans (smul_zero _)

/-- Move a complete pair from i to the vacant j. In the intermediate
monomial the standard entry is j and the dual entry is i. -/
lemma pair_move (B : Basis (Sides d) ℂ V) (x : EA)
    (h : ∀ i j, i ≠ j → ∀ v : Fin k → Sides d,
      x * infinitesimal B i j (monomial B v) = 0)
    (v : Fin k → Sides d) (hv : Function.Injective v)
    (i j : Fin d) (hi : Sum.inl i ∈ supp v) (hi' : Sum.inr i ∈ supp v)
    (hj : Sum.inl j ∉ supp v) (hj' : Sum.inr j ∉ supp v)
    (hz : x * monomial B v = 0) :
    x * monomial B ((Equiv.sumCongr (swap i j) (swap i j)) ∘ v) = 0 := by
  have hij : i ≠ j := fun he => hj (he ▸ hi)
  let u := (Equiv.sumCongr (swap i j) (Equiv.refl (Fin d))) ∘ v
  have hu : Function.Injective u := (Equiv.injective _).comp hv
  obtain ⟨a,ha⟩ := mem_supp.mp hi
  obtain ⟨b,hb⟩ := mem_supp.mp hi'
  have h1 : Sum.inl j ∈ Finset.univ.image u := mem_supp.mpr ⟨a, by simp [u, ha]⟩
  have h2 : Sum.inr i ∈ Finset.univ.image u := mem_supp.mpr ⟨b, by simp [u, hb, swap_apply_def]⟩
  have hh := h i j hij u
  rw [infinitesimal, LinearMap.sub_apply, replace_monomial B _ _ _ hu,
    replace_monomial B _ _ _ hu, ite_eq_left h1, ite_eq_left h2, mul_sub, sub_eq_zero] at hh
  have e1 : (fun l => if u l = Sum.inl j then Sum.inl i else u l) = v := by
    funext l
    have hne : v l ≠ Sum.inl j := fun e => hj (mem_supp.mpr ⟨l,e⟩)
    unfold u
    simp only [Function.comp_apply]
    cases e : v l with
    | inl z =>
      have hn : z ≠ j := by rintro rfl; exact hne e
      by_cases he : z = i <;> simp [he, swap_apply_def, hn]
    | inr z => simp [swap_apply_def]
  have e2 : (fun l => if u l = Sum.inr i then Sum.inr j else u l) =
      Equiv.sumCongr (swap i j) (swap i j) ∘ v := by
    funext l
    have hne : v l ≠ Sum.inr j := fun e => hj' (mem_supp.mpr ⟨l,e⟩)
    unfold u
    simp only [Function.comp_apply]
    cases e : v l with
    | inl z => simp only [sumCongr_apply, Sum.map_inl, reduceCtorEq, ↓reduceIte]
    | inr z =>
      have hn : z ≠ j := by rintro rfl; exact hne e
      simp [swap_apply_def, hn, apply_ite Sum.inr]
  rw [e1, e2, hz] at hh
  exact hh.symm

lemma supp_perm (σ : Perm (Fin d)) (v : Fin k → Sides d) :
    (supp (sumCongr σ σ ∘ v)).toLeft = (supp v).toLeft.map σ.toEmbedding ∧
    (supp (sumCongr σ σ ∘ v)).toRight = (supp v).toRight.map σ.toEmbedding := by
  constructor <;> ext i <;>
    simp only [Finset.mem_map, Finset.mem_toLeft, Finset.mem_toRight, mem_supp, coe_toEmbedding,
      Function.comp_apply]
  all_goals
    constructor
    · rintro ⟨l, hl⟩
      cases e : v l with
      | inl z => simp [e] at hl <;> exact ⟨z,⟨l,e⟩,hl⟩
      | inr z => simp [e] at hl <;> exact ⟨z,⟨l,e⟩,hl⟩
    · rintro ⟨z,⟨l,hl⟩,rfl⟩
      exact ⟨l, by simp [hl]⟩

lemma map_swap_same (s : Finset (Fin d)) (i j : Fin d) (h : i ∈ s ↔ j ∈ s) :
    s.map (swap i j).toEmbedding = s := by
  ext z
  rw [Finset.mem_map_equiv]
  by_cases hi : z = i
  · subst z; simpa using h.symm
  by_cases hj : z = j
  · subst z; simpa using h
  simp [swap_apply_of_ne_of_ne hi hj]

lemma supp_ext {s t : Finset (Sides d)} (hl : s.toLeft = t.toLeft)
    (hr : s.toRight = t.toRight) : s = t := by
  rw [← s.toLeft_disjSum_toRight, hl, hr, Finset.toLeft_disjSum_toRight]

lemma balanced_transfer (B : Basis (Sides d) ℂ V) (x : EA)
    (h : ∀ i j, i ≠ j → ∀ v : Fin k → Sides d,
      x * infinitesimal B i j (monomial B v) = 0)
    (v w : Fin k → Sides d) (hv : Function.Injective v) (hw : Function.Injective w)
    (ev : (supp v).toLeft = (supp v).toRight) (ew : (supp w).toLeft = (supp w).toRight)
    (hz : x * monomial B v = 0) : x * monomial B w = 0 := by
  have hperm (σ : Perm (Fin d)) : x * monomial B (sumCongr σ σ ∘ v) = 0 := by
    induction σ using Perm.swap_induction_on with
    | one =>
      have he : sumCongr (1 : Perm (Fin d)) (1 : Perm (Fin d)) ∘ v = v := by
        funext l; simp only [Function.comp_apply]; cases v l <;> rfl
      rwa [he]
    | swap_mul σ i j hij ih =>
      let u := sumCongr σ σ ∘ v
      have hu : Function.Injective u := (Equiv.injective _).comp hv
      have eu : (supp u).toLeft = (supp u).toRight := by
        rw [(supp_perm σ v).1, (supp_perm σ v).2, ev]
      have hup (l : Fin d) : Sum.inl l ∈ supp u ↔ Sum.inr l ∈ supp u := by
        rw [← Finset.mem_toLeft, ← Finset.mem_toRight, eu]
      have he : sumCongr (swap i j * σ) (swap i j * σ) ∘ v =
          sumCongr (swap i j) (swap i j) ∘ u := by
        funext l; simp only [Function.comp_apply, u]; cases v l <;> rfl
      rw [he]
      by_cases eq : Sum.inl i ∈ supp u ↔ Sum.inl j ∈ supp u
      · refine same_support B x hu ((Equiv.injective _).comp hu) ?_ ih
        have hl : i ∈ (supp u).toLeft ↔ j ∈ (supp u).toLeft := by
          rw [Finset.mem_toLeft, Finset.mem_toLeft]; exact eq
        apply supp_ext
        · rw [(supp_perm _ u).1, map_swap_same _ _ _ hl]
        · rw [(supp_perm _ u).2, ← eu, map_swap_same _ _ _ hl]
      by_cases hi : Sum.inl i ∈ supp u
      · have hj : Sum.inl j ∉ supp u := fun e => eq (iff_of_true hi e)
        exact pair_move B x h u hu i j hi ((hup i).mp hi) hj (mt (hup j).mpr hj) ih
      · have hj : Sum.inl j ∈ supp u := by by_contra e; exact eq (iff_of_false hi e)
        rw [swap_comm i j]
        exact pair_move B x h u hu j i hj ((hup j).mp hj) hi (mt (hup i).mpr hi) ih
  have hc : (supp v).toLeft.card = (supp w).toLeft.card := by
    have h₁ := (supp v).card_toLeft_add_card_toRight
    have h₂ := (supp w).card_toLeft_add_card_toRight
    rw [supp_card hv, ← ev] at h₁
    rw [supp_card hw, ← ew] at h₂
    omega
  obtain ⟨σ, hσ⟩ := Perm.exists_map_finset_eq _ _ hc
  apply same_support B x ((sumCongr σ σ).injective.comp hv) hw _ (hperm σ)
  apply supp_ext
  · rw [(supp_perm σ v).1, hσ]
  · rw [(supp_perm σ v).2, ← ev, hσ, ew]

end Weights

section Classification
variable {n p k : ℕ} {c : Cover}

/-- The derivations vanish on the entire top degree, generated by the
top polarization power. Only elements of that degree are integrated. -/
lemma kills_top (c : Cover) (i j : Fin (2*n)) {x : Coh n}
    (hx : x ∈ ⋀[ℂ]^(2*(2*n)) (Forms n)) : infinitesimal (frame c n) i j x = 0 := by
  let a := integrate n x / (χ c n : ℂ)
  have he : x = a • divided (θ c n) (2*n) := by
    exact congrArg Subtype.val (integral_injective n
      (a₁ := ⟨x,hx⟩) (a₂ := a • Ap c n (2*n)) (by
        change integrate n x = integrate n (a • divided (θ c n) (2*n))
        unfold a
        rw [map_smul, integral_top, smul_eq_mul, div_mul_cancel₀ _ (χ_ne c n)]))
  rw [he, map_smul, kills_Ap, smul_zero]

lemma top_pair (hk : 2*p+k = 2*(2*n)) (x : ⋀[ℂ]^(2*p) (Forms n))
    (v : Fin k → Sides (2*n)) :
    (x : Coh n) * monomial (frame c n) v ∈ ⋀[ℂ]^(2*(2*n)) (Forms n) := by
  rw [← hk]
  exact mul_mem_of_mem x.property (exteriorPower.ιMulti ℂ _ _).property

lemma transfer_derivative (hk : 2*p+k = 2*(2*n)) (x : ⋀[ℂ]^(2*p) (Forms n))
    (v : Fin k → Sides (2*n)) (i j : Fin (2*n)) :
    (x : Coh n) * infinitesimal (frame c n) i j (monomial (frame c n) v) = -(infinitesimal (frame c n) i j x * monomial (frame c n) v) := by
  have h := kills_top c i j (top_pair (c := c) hk x v)
  rw [infinitesimal_prod, add_comm] at h
  exact eq_neg_of_add_eq_zero_left h

lemma off_diag (hk : 2*p+k = 2*(2*n)) {x : ⋀[ℂ]^(2*p) (Forms n)}
    (hx : x ∈ PrymFixed c n p) (i j : Fin (2*n)) (hij : i ≠ j)
    (v : Fin k → Sides (2*n)) : (x : Coh n) * infinitesimal (frame c n) i j (monomial (frame c n) v) = 0 := by
  rw [transfer_derivative hk, hx.1 i j hij, zero_mul, neg_zero]

lemma constant_weights (hk : 2*p+k = 2*(2*n)) {x : ⋀[ℂ]^(2*p) (Forms n)}
    (hx : x ∈ PrymFixed c n p) (v : Fin k → Sides (2*n)) (hv : Function.Injective v)
    (h : (x : Coh n) * monomial (frame c n) v ≠ 0) :
    ∀ i j, weight (supp v) i = weight (supp v) j := by
  intro i j
  have he := (transfer_derivative (c := c) hk x v i i).trans
    (by rw [hx.2 i j, ← transfer_derivative (c := c) hk x v j j] :
      _ = (x : Coh n) * infinitesimal (frame c n) j j (monomial (frame c n) v))
  rw [diagonal_action _ i _ hv, diagonal_action _ j _ hv, mul_smul_comm,
    mul_smul_comm] at he
  exact (smul_left_injective ℂ h) he

def noEnds (c : Cover) (x : ⋀[ℂ]^(2*p) (Forms n)) : Prop :=
  p = n → (x : Coh n) * (w c n : Coh n) = 0 ∧ (x : Coh n) * (wBar c n : Coh n) = 0

lemma balanced_support (hk : 2*p+k = 2*(2*n)) {x : ⋀[ℂ]^(2*p) (Forms n)}
    (hx : x ∈ PrymFixed c n p) (he : noEnds c x)
    (v : Fin k → Sides (2*n)) (hv : Function.Injective v)
    (h : (x : Coh n) * monomial (frame c n) v ≠ 0) :
    (supp v).toLeft = (supp v).toRight := by
  have hc := (supp v).card_toLeft_add_card_toRight
  rw [supp_card hv] at hc
  rcases weight_cases (constant_weights hk hx v hv h) with hb | ⟨hl,hr⟩ | ⟨hl,hr⟩
  · exact hb
  · rw [hl,hr,Finset.card_univ, Fintype.card_fin, Finset.card_empty] at hc
    obtain rfl : k = 2*n := by omega
    exfalso; apply h
    apply same_support _ _ Sum.inl_injective hv
    · apply supp_ext
      · rw [hl]; ext; simp
      · rw [hr]; ext; simp
    rw [monomial, frame_left]
    exact (he (by omega)).1
  · rw [hl,hr,Finset.card_univ, Fintype.card_fin, Finset.card_empty] at hc
    obtain rfl : k = 2*n := by omega
    exfalso; apply h
    apply same_support _ _ Sum.inr_injective hv
    · apply supp_ext
      · rw [hl]; ext; simp
      · rw [hr]; ext; simp
    rw [monomial, frame_right, ← exteriorPower.ιMulti_apply_coe, dual_det]
    exact (he (by omega)).2

lemma nonzero_test (c : Cover) (hk : 2*p+k = 2*(2*n)) {x : ⋀[ℂ]^(2*p) (Forms n)}
    (hx : x ≠ 0) : ∃ v : Fin k → Sides (2*n), Function.Injective v ∧
      (x : Coh n) * monomial (frame c n) v ≠ 0 := by
  by_contra! h
  apply hx
  let b := frame c n
  let vol := LinearEquiv.ofFinrankEq (R := ℂ)
    (⋀[ℂ]^(finrank ℂ (Forms n)) (Forms n)) ℂ
    (by rw [exteriorPower.finrank_eq, Nat.choose_self, finrank_self])
  have hd : 2*p+k = finrank ℂ (Forms n) := hk.trans (forms_rank n).symm
  apply (LinearMap.IsPerfPair.bijective_left (exteriorPower.wedgePairing vol hd)).1
  rw [map_zero]
  apply LinearMap.ext_on (exteriorPower.ιMulti_span ℂ k (Forms n))
  rintro _ ⟨u, rfl⟩
  have hzero : ((LinearMap.mul ℂ (Coh n) x).compAlternatingMap
      (ExteriorAlgebra.ιMulti ℂ k)) = 0 := by
    apply b.ext_alternating
    exact fun v hv => h v hv
  have he : exteriorPower.wedge ℂ (Forms n) (2*p) k x (exteriorPower.ιMulti ℂ _ u) = 0 := by
    apply Subtype.ext
    rw [coe_wedge, exteriorPower.ιMulti_apply_coe]
    exact AlternatingMap.congr_fun hzero u
  simp [exteriorPower.wedgePairing, he]

lemma Ap_nonzero (c : Cover) (hp : p ≤ 2*n) : Ap c n p ≠ 0 := by
  intro h
  have he : (p.factorial : ℂ)⁻¹ • (θ c n : Coh n)^p = 0 := congrArg Subtype.val h
  have hz := (smul_eq_zero.mp he).resolve_left
    (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
  have ht := integral_top c n
  rw [divided, ← Nat.add_sub_of_le hp, pow_add, hz, zero_mul, smul_zero, map_zero] at ht
  exact χ_ne c n ht.symm

lemma Ap_noEnds (c : Cover) (hn : 0 < n) (p : ℕ) : noEnds c (Ap c n p) := by
  intro hp
  subst p
  let i : Fin (2*n) := ⟨0, by omega⟩
  have h (u : Fin (2*n) → Sides (2*n)) (hu : Function.Injective u)
      (hw : weight (supp u) i ≠ 0) :
      (Ap c n n : Coh n) * monomial (frame c n) u = 0 := by
    have hh := transfer_derivative (c := c) (show 2*n+2*n=2*(2*n) by omega) (Ap c n n) u i i
    rw [diagonal_action _ _ _ hu, mul_smul_comm, show (Ap c n n : Coh n) =
      divided (θ c n) n from rfl, kills_Ap, zero_mul, neg_zero] at hh
    exact (smul_eq_zero.mp hh).resolve_left hw
  have hl := h Sum.inl Sum.inl_injective (by simp [weight])
  have hr := h Sum.inr Sum.inr_injective (by simp [weight])
  rw [monomial, frame_left] at hl
  rw [monomial, frame_right, ← exteriorPower.ιMulti_apply_coe, dual_det] at hr
  exact ⟨hl,hr⟩

lemma noEnds_span (hn : 0 < n) (hp : p ≤ 2*n)
    {x : ⋀[ℂ]^(2*p) (Forms n)} (hx : x ∈ PrymFixed c n p)
    (he : noEnds c x) : x ∈ Submodule.span ℂ {Ap c n p} := by
  have hk : 2*p+2*(2*n-p) = 2*(2*n) := by omega
  obtain ⟨v,hv,hv'⟩ := nonzero_test c hk (Ap_nonzero c hp)
  have hb := balanced_support hk (Ap_fixed c n p) (Ap_noEnds c hn p) v hv hv'
  let z := monomial (frame c n) v
  let t := integrate n
  have hnz : t ((Ap c n p : Coh n) * z) ≠ 0 := by
    intro hz
    apply hv'
    exact congrArg Subtype.val (integral_injective n (a₁ := ⟨_,top_pair (c := c) hk (Ap c n p) v⟩)
      (a₂ := 0) (hz.trans (map_zero _).symm))
  let a := t ((x : Coh n)*z) / t ((Ap c n p : Coh n)*z)
  let y := x - a • Ap c n p
  have hy : y ∈ PrymFixed c n p := Submodule.sub_mem _ hx (Submodule.smul_mem _ _ (Ap_fixed _ _ _))
  have hy' : noEnds c y := by
    intro e
    have ha := Ap_noEnds c hn p e
    have h := he e
    simp only [y, Submodule.coe_sub, Submodule.coe_smul, sub_mul, smul_mul_assoc, h.1, h.2,
      ha.1,ha.2,smul_zero,sub_zero,and_self]
  have hz : (y : Coh n) * z = 0 := by
    refine congrArg Subtype.val (integral_injective n
      (a₁ := ⟨_,top_pair (c := c) hk y v⟩) (a₂ := 0) ?_)
    change t ((y : Coh n) * z) = t 0
    simp only [y, Submodule.coe_sub, Submodule.coe_smul, sub_mul, smul_mul_assoc, map_sub,
        map_smul, smul_eq_mul, a, div_mul_cancel₀ _ hnz, sub_self, map_zero]
  have hy0 : y = 0 := by
    by_contra h
    obtain ⟨u, hu, hu'⟩ := nonzero_test c hk h
    exact hu' (balanced_transfer _ _ (off_diag hk hy) v u hv hu hb
      (balanced_support hk hy hy' u hu hu') hz)
  exact Submodule.mem_span_singleton.mpr ⟨a,(sub_eq_zero.mp hy0).symm⟩

lemma disjoint_Weil (c : Cover) (hn : 0 < n) :
    Disjoint (Submodule.span ℂ {A c n}) (W c n) := by
  rw [disjoint_comm, Submodule.disjoint_span_singleton]
  intro ha
  have h : ∀ z ∈ W c n, (A c n : Coh n) * (z : Coh n) = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i,rfl⟩ := hz
      fin_cases i
      · exact (Ap_noEnds c hn n rfl).1
      · exact (Ap_noEnds c hn n rfl).2
    | zero => simp
    | add x y _ _ hx hy => simp [mul_add, hx, hy]
    | smul a x _ hx => simp [hx]
  have he := h _ ha
  change (divided (θ c n) n) * (divided (θ c n) n) = 0 at he
  rw [divided, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, ← two_mul] at he
  have hfac : (n.factorial : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hp := (smul_eq_zero.mp he).resolve_left (mul_ne_zero hfac hfac)
  have ht := integral_top c n
  rw [divided, hp, smul_zero, map_zero] at ht
  exact (χ_ne c n ht.symm).elim

lemma middle_decomposition (c : Cover) (hn : 0 < n) :
    PrymFixed c n n = Submodule.span ℂ {A c n} ⊔ W c n := by
  refine le_antisymm (fun x hx => ?_) (sup_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (Ap_fixed c n n)) (W_fixed c n))
  let t (x y : Middle n) := integrate n ((x : Coh n) * y)
  have hpair : t (w c n) (wBar c n) ≠ 0 := by
    unfold t
    rw [integral_weil]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ (m_ne c))
  let a := t x (wBar c n) / t (w c n) (wBar c n)
  let b := t x (w c n) / t (w c n) (wBar c n)
  let z := a • w c n + b • wBar c n
  have hz : z ∈ W c n := Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0,rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1,rfl⟩))
  have hzero (y : Middle n) (h : t (x-z) y = 0) : ((x-z : Middle n) : Coh n) * y = 0 := by
    have hm : ((x-z : Middle n) : Coh n) * y ∈ ⋀[ℂ]^(2*(2*n)) (Forms n) := by
      rw [two_mul (2*n)]; exact mul_mem_of_mem (x-z).property y.property
    exact congrArg Subtype.val (integral_injective n (a₁ := ⟨_,hm⟩) (a₂ := 0)
      (h.trans (map_zero _).symm))
  have he : noEnds c (x-z) := by
    intro _
    have hw : (w c n : Coh n) * w c n = 0 := by simp [w, detLine_mul, zero_pow hn.ne']
    have hb : (wBar c n : Coh n) * wBar c n = 0 := by simp [wBar, detLine_mul, zero_pow hn.ne']
    have hc := (commute_of_even (wBar c n) (w c n)).eq
    unfold t at hpair
    constructor <;> apply hzero <;>
      simp only [t, z, Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul, sub_mul,
        add_mul, smul_mul_assoc, hw, hb, hc, smul_zero, zero_add, add_zero, map_sub, map_smul,
        smul_eq_mul, a, b, div_mul_cancel₀ _ hpair, sub_self]
  have hm := noEnds_span hn (show n ≤ 2*n by omega)
    (Submodule.sub_mem _ hx (W_fixed _ _ hz)) he
  exact Submodule.mem_sup.mpr ⟨x-z,hm,z,hz,sub_add_cancel _ _⟩

/-- Complexified invariants for each allowed cyclotomic field. The summands
are the actual divided polarization power and the determinant classes of §2. -/
theorem complex_invariants (c : Cover) (hn : 0 < n) (hp : p ≤ 2*n) :
    (p ≠ n → PrymFixed c n p = Submodule.span ℂ {Ap c n p}) ∧
    PrymFixed c n n = Submodule.span ℂ {A c n} ⊔ W c n ∧
    Disjoint (Submodule.span ℂ {A c n}) (W c n) ∧
    finrank ℂ (PrymFixed c n p) = if p = n then 3 else 1 := by
  have h (hpn : p ≠ n) : PrymFixed c n p = Submodule.span ℂ {Ap c n p} :=
    le_antisymm (fun _ hx => noEnds_span hn hp hx (fun e => (hpn e).elim))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (Ap_fixed _ _ _))
  refine ⟨h, middle_decomposition c hn, disjoint_Weil c hn, ?_⟩
  split_ifs with hpn
  · subst p
    rw [middle_decomposition c hn]
    have hr := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℂ {A c n}) (W c n)
    rw [(disjoint_Weil c hn).eq_bot, finrank_bot, add_zero, finrank_span_singleton (A_ne_zero c n),
      weil_plane c hn] at hr
    exact hr
  · rw [h hpn, finrank_span_singleton (Ap_nonzero c hp)]

end Classification

section PolynomialClosure
open Matrix
variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Mat (I : Type) := Matrix I I ℂ
abbrev Equations (I : Type) := MvPolynomial (I × I) ℂ

def value (P : Equations I) (M : Mat I) : ℂ := MvPolynomial.eval (fun k => M k.1 k.2) P

/-- Polynomial tests with left and right matrix parameters. Including the
parameters makes multiplicative stability immediate. Setting both to 1
recovers every polynomial equation in the matrix entries. -/
def zClosure (Γ : Submonoid (Mat I)) : Submonoid (Mat I) where
  carrier := {M | ∀ (P : Equations I) (L R : Mat I),
    (∀ A ∈ Γ, value P (L*A*R) = 0) → value P (L*M*R) = 0}
  one_mem' := fun _ _ _ h => h 1 Γ.one_mem
  mul_mem' := by
    intro X Y hX hY P L R h
    rw [← mul_assoc]
    apply hY P (L*X) R
    intro A hA
    rw [mul_assoc (L*X) A R]
    apply hX P L (A*R)
    intro B hB
    simpa only [mul_assoc] using h (B*A) (Γ.mul_mem hB hA)

omit [Fintype I] [DecidableEq I] in
lemma poly_line (P : Equations I) (A B : Mat I) :
    ∃ f : Polynomial ℂ, ∀ t : ℂ, f.eval t = value P (A + t • B) := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a, by simp [value]⟩
  | add P Q hp hq =>
    obtain ⟨f,hf⟩ := hp
    obtain ⟨g,hg⟩ := hq
    exact ⟨f+g,fun t => by rw [Polynomial.eval_add,hf,hg]; simp [value]⟩
  | mul_X P k hp =>
    obtain ⟨f,hf⟩ := hp
    refine ⟨f*(Polynomial.C (A k.1 k.2)+Polynomial.X*Polynomial.C (B k.1 k.2)), fun t => ?_⟩
    rw [Polynomial.eval_mul,hf]
    simp [value]
    exact Or.inl (mul_comm _ _)

lemma line_closure {Γ : Submonoid (Mat I)} (A B : Mat I)
    (h : {t : ℂ | A + t • B ∈ Γ}.Infinite) (t : ℂ) : A + t • B ∈ zClosure Γ := by
  intro P L R hp
  obtain ⟨f,hf⟩ := poly_line P (L*A*R) (L*B*R)
  have he (u : ℂ) : f.eval u = value P (L*(A+u • B)*R) := by
    rw [hf, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  have hz : f = 0 := Polynomial.eq_of_infinite_eval_eq _ _ (h.mono (by
    intro u hu
    change f.eval u = Polynomial.eval u 0
    rw [he, hp _ hu, Polynomial.eval_zero]))
  rw [← he,hz,Polynomial.eval_zero]

/-- Four elementary operations give reciprocal diagonal entries. -/
lemma torus_word (i j : I) (hij : i ≠ j) (t : ℂ) (ht : t ≠ 0) :
    transvection i j (t-1) * (transvection j i 1 *
      (transvection i j (t⁻¹-1) * transvection j i (-t))) =
    diagonal (fun k => if k = i then t else if k = j then t⁻¹ else 1) := by
  ext k l
  by_cases hi : k = i
  · subst k
    rw [transvection_mul_apply_same, transvection_mul_apply_of_ne _ _ _ _ hij,
      transvection_mul_apply_same, transvection_mul_apply_same,
      transvection_mul_apply_of_ne _ _ _ _ hij.symm, transvection_mul_apply_same]
    by_cases h : l = i <;> by_cases h' : l = j <;>
      simp [transvection, single_apply, one_apply, diagonal_apply, hij, hij.symm,
        h, h', eq_comm] <;> field_simp <;>
      simp_all [ne_comm]
  by_cases hj : k = j
  · subst k
    rw [transvection_mul_apply_of_ne _ _ _ _ hij.symm, transvection_mul_apply_same,
      transvection_mul_apply_of_ne _ _ _ _ hij.symm, transvection_mul_apply_same]
    by_cases h : l = i <;> by_cases h' : l = j <;>
      simp [transvection, single_apply, one_apply, diagonal_apply, hij, hij.symm,
        h, h', eq_comm] <;> field_simp <;>
      simp_all [ne_comm]
  rw [transvection_mul_apply_of_ne _ _ _ _ hi, transvection_mul_apply_of_ne _ _ _ _ hj,
    transvection_mul_apply_of_ne _ _ _ _ hi]
  simp [transvection, one_apply, diagonal_apply, hi, hj, Ne.symm hj]

lemma diagonal_mem (K : Submonoid (Mat I)) (r : I)
    (h : ∀ i j, i ≠ j → ∀ t, transvection i j t ∈ K)
    (f : I → ℂ) (hf : ∏ i, f i = 1) : diagonal f ∈ K := by
  have hn : ∀ i, f i ≠ 0 := fun i =>
    (Finset.prod_ne_zero_iff.mp (by rw [hf]; exact one_ne_zero : ∏ i, f i ≠ 0)) i (Finset.mem_univ i)
  let D (s : Finset I) (k : I) :=
    if k = r then (∏ i ∈ s, f i)⁻¹ else if k ∈ s then f k else 1
  have hm (s : Finset I) (hr : r ∉ s) : diagonal (D s) ∈ K := by
    induction s using Finset.induction_on with
    | empty => simp [D, diagonal_one]
    | @insert i s hi ih =>
      have hir : i ≠ r := by rintro rfl; simp at hr
      have ht := K.mul_mem (h i r hir (f i - 1)) (K.mul_mem (h r i hir.symm 1)
        (K.mul_mem (h i r hir ((f i)⁻¹-1)) (h r i hir.symm (-f i))))
      rw [torus_word i r hir _ (hn i)] at ht
      have hh := K.mul_mem (ih (fun e => hr (Finset.mem_insert_of_mem e))) ht
      rw [diagonal_mul_diagonal] at hh
      convert hh using 2
      funext k
      by_cases hk : k = r
      · subst k; simp [D, hir.symm, Finset.prod_insert hi]
      by_cases hki : k = i
      · subst k; simp [D, hir, hi]
      simp [D, hk, hki]
  have he : D (Finset.univ.erase r) = f := by
    funext i
    by_cases hi : i = r
    · subst i
      simp only [D, ↓reduceIte]
      exact inv_eq_of_mul_eq_one_right ((Finset.prod_erase_mul _ _ (Finset.mem_univ r)).trans hf)
    simp [D, hi]
  exact he ▸ hm (Finset.univ.erase r) (Finset.notMem_erase _ _)

lemma elementary_generate (K : Submonoid (Mat I)) (r : I)
    (h : ∀ i j, i ≠ j → ∀ t, transvection i j t ∈ K)
    (M : Mat I) (hd : M.det = 1) : M ∈ K := by
  refine diagonal_transvection_induction (fun A => A ∈ K) M (fun f hf => ?_)
    (fun t => h t.i t.j t.hij t.c) (fun _ _ => K.mul_mem)
  apply diagonal_mem K r h
  rwa [det_diagonal, hd] at hf

lemma commutator_word {i j k : I} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (t : ℂ) :
    transvection i j t * transvection j k 1 * transvection i j (-t) *
      transvection j k (-1) = transvection i k t := by
  simp only [transvection, add_mul, mul_add, one_mul, mul_one,
    neg_mul, mul_neg, single_mul_single_same, single_mul_single_of_ne _ _ _ _ hij.symm,
    single_mul_single_of_ne _ _ _ _ hik.symm, single_mul_single_of_ne _ _ _ _ hjk.symm,
    zero_mul, ← single_neg]
  abel

end PolynomialClosure

section Density
open Matrix
variable {n : ℕ} {c : Cover}

/-- Integral means entries in the cyclotomic order ℤ[ζ]. -/
def order (c : Cover) := Algebra.adjoin ℤ ({ζ c} : Set ℂ)

def J (n : ℕ) : Mat (Half n) := fromBlocks 0 1 (-1) 0

def integralSU (c : Cover) (n : ℕ) : Set (Mat (Half n)) :=
  {g | g.det = 1 ∧ g.conjTranspose * J n * g = J n ∧ ∀ i j, g i j ∈ order c}

/-- Upper and lower square-zero blocks for the two maximal isotropic subspaces. -/
def direction (upper : Bool) (B : Mat (Fin n)) : Mat (Half n) :=
  if upper then fromBlocks 0 B 0 0 else fromBlocks 0 0 B 0

def herm (i j : Fin n) (z : ℂ) : Mat (Fin n) :=
  single i j z + single j i (conj z)

lemma herm_star (i j : Fin n) (z : ℂ) : (herm i j z).conjTranspose = herm i j z := by
  simp [herm, conjTranspose_single, add_comm]

lemma direction_add (u : Bool) (B C : Mat (Fin n)) :
    direction u (B+C) = direction u B + direction u C := by
  cases u <;> simp [direction, fromBlocks_add]

lemma direction_smul (u : Bool) (t : ℂ) (B : Mat (Fin n)) :
    direction u (t • B) = t • direction u B := by
  cases u <;> simp [direction, fromBlocks_smul]

lemma direction_mul (u : Bool) (B C : Mat (Fin n)) :
    direction u B * direction u C = 0 := by
  cases u <;> simp [direction, fromBlocks_multiply]

lemma root_integral (u : Bool) (i j : Fin n) (z : ℂ)
    (hz : z ∈ order c) (hz' : conj z ∈ order c) :
    1 + direction u (herm i j z) ∈ integralSU c n := by
  have hm (a b : Fin n) : herm i j z a b ∈ order c := by
    simp only [herm, Matrix.add_apply, single_apply]
    split_ifs <;> exact add_mem (by first | assumption | exact zero_mem _) (by first | assumption | exact zero_mem _)
  have he : 1 + direction u (herm i j z) =
      if u then fromBlocks 1 (herm i j z) 0 1 else fromBlocks 1 0 (herm i j z) 1 := by
    cases u <;> rw [← fromBlocks_one (l := Fin n) (m := Fin n)] <;>
      simp [direction, fromBlocks_add, -fromBlocks_one]
  rw [he]
  cases u <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> refine ⟨?_, ?_, ?_⟩
  all_goals first
    | solve | simp [det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁]
    | solve | simp [J, fromBlocks_conjTranspose, fromBlocks_multiply, herm_star]
    | intro a b
      rcases a with a|a <;> rcases b with b|b <;>
        simp [one_apply, hm] <;> split <;> simp

/-- On a finite-index subgroup each integral unipotent survives after
raising it to some positive power. The exponent can depend on the element. -/
def ContainsPowers (c : Cover) (Γ : Submonoid (Mat (Half n))) : Prop :=
  ∀ g ∈ integralSU c n, ∃ m : ℕ, 0 < m ∧ g^m ∈ Γ

lemma line_of_power {Γ : Submonoid (Mat (Half n))} (hΓ : ContainsPowers c Γ)
    (u : Bool) (i j : Fin n) (z : ℂ) (hz : z ∈ order c) (hz' : conj z ∈ order c)
    (t : ℂ) : 1 + t • direction u (herm i j z) ∈ zClosure Γ := by
  let B := direction u (herm i j z)
  obtain ⟨m, hm, hg⟩ := hΓ _ (root_integral u i j z hz hz')
  have hpow (l : ℕ) : (1+B)^l = 1 + (l : ℂ) • B := by
    induction l with
    | zero => simp
    | succ l ih =>
      have hb : B*B = 0 := direction_mul _ _ _
      rw [pow_succ, ih, add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, hb,
        smul_zero, add_zero, Nat.cast_succ, add_smul, one_smul]
      abel
  have hi : Function.Injective (fun l : ℕ => ((m*l : ℕ) : ℂ)) :=
    Nat.cast_injective.comp (fun _ _ h => Nat.eq_of_mul_eq_mul_left hm h)
  apply line_closure
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨l,rfl⟩
  change 1+((m*l : ℕ) : ℂ) • B ∈ Γ
  rw [← hpow, pow_mul]
  exact Γ.pow_mem hg _

lemma root_of_order (c : Cover) : ζ c ∈ order c ∧ conj (ζ c) ∈ order c := by
  have hz : ζ c ∈ order c := Algebra.subset_adjoin (Set.mem_singleton _)
  refine ⟨hz, ?_⟩
  rw [ζ_conj]
  exact sub_mem (neg_mem (intCast_mem _ _)) hz

lemma isolate_unit (c : Cover) (i j : Fin n) (t : ℂ) :
    ∃ a b : ℂ, a • herm i j 1 + b • herm i j (ζ c) = single i j t := by
  let b := t / (ζ c - conj (ζ c))
  let a := -(b * conj (ζ c))
  have hb : b * (ζ c - conj (ζ c)) = t := div_mul_cancel₀ _ (sub_ne_zero.mpr (ζ_diff c).symm)
  have ha : a + b*ζ c = t := by rw [← hb]; unfold a; ring
  refine ⟨a,b,?_⟩
  simp only [herm, map_one, smul_add, smul_single, smul_eq_mul, mul_one]
  rw [add_add_add_comm, ← single_add, ← single_add, ha, show a + b*conj (ζ c) = 0 by
    unfold a; ring]
  simp

lemma block_roots {Γ : Submonoid (Mat (Half n))} (hΓ : ContainsPowers c Γ)
    (u : Bool) (i j : Fin n) (t : ℂ) :
    1 + direction u (single i j t) ∈ zClosure Γ := by
  obtain ⟨a,b,he⟩ := isolate_unit c i j t
  have h₁ := line_of_power hΓ u i j 1 (one_mem _) (by rw [map_one]; exact one_mem _) a
  have h₂ := line_of_power hΓ u i j _ (root_of_order c).1 (root_of_order c).2 b
  rw [← direction_smul] at h₁ h₂
  have h := (zClosure Γ).mul_mem h₁ h₂
  rw [add_mul, one_mul, mul_add, mul_one, direction_mul, add_zero, add_assoc,
    add_comm (direction u _), ← direction_add, he] at h
  exact h

lemma direction_single (u : Bool) (i j : Fin n) (t : ℂ) :
    direction u (single i j t) =
      if u then single (.inl i) (.inr j) t else single (.inr i) (.inl j) t := by
  ext a b
  cases u <;> cases a <;> cases b <;> simp [direction, single_apply]

lemma all_roots {Γ : Submonoid (Mat (Half n))} (hΓ : ContainsPowers c Γ)
    (i j : Half n) (hij : i ≠ j) (t : ℂ) : transvection i j t ∈ zClosure Γ := by
  have hu (a b : Fin n) (s : ℂ) :
      transvection (Sum.inl a) (Sum.inr b) s ∈ zClosure Γ := by
    simpa [direction_single, transvection] using block_roots hΓ true a b s
  have hl (a b : Fin n) (s : ℂ) :
      transvection (Sum.inr a) (Sum.inl b) s ∈ zClosure Γ := by
    simpa [direction_single, transvection] using block_roots hΓ false a b s
  rcases i with a|a <;> rcases j with b|b
  · rw [← commutator_word (j := Sum.inr a) (by simp) (by simp) hij]
    exact mul_mem (mul_mem (mul_mem (hu _ _ _) (hl _ _ _)) (hu _ _ _)) (hl _ _ _)
  · exact hu _ _ _
  · exact hl _ _ _
  · rw [← commutator_word (j := Sum.inl a) (by simp) (by simp) hij]
    exact mul_mem (mul_mem (mul_mem (hl _ _ _) (hu _ _ _)) (hl _ _ _)) (hu _ _ _)

/-- The complex Zariski closure contains SL, expressed by all polynomial
equations in the entries, even for the finite-index image. -/
theorem su_zariski_density (hn : 0 < n) {Γ : Submonoid (Mat (Half n))}
    (hΓ : ContainsPowers c Γ) (P : Equations (Half n))
    (hp : ∀ A ∈ Γ, value P A = 0) (M : Mat (Half n)) (hd : M.det = 1) :
    value P M = 0 := by
  have h := elementary_generate (zClosure Γ) (.inl ⟨0,hn⟩) (all_roots hΓ) M hd
  simpa using h P 1 1 (by simpa using hp)

/-- A concrete finite-index interface for the geometric monodromy worker.
`relIndex` measures the index of Γ ∩ SU in SU. -/
def arithmeticGroup (c : Cover) (n : ℕ) : Subgroup (SpecialLinearGroup (Half n) ℂ) :=
  Subgroup.closure {g | (g : Mat (Half n)) ∈ integralSU c n}

def matricesOf (Γ : Subgroup (SpecialLinearGroup (Half n) ℂ)) : Submonoid (Mat (Half n)) :=
  Γ.toSubmonoid.map SpecialLinearGroup.coeMonoidHom

theorem finite_index_powers {Γ : Subgroup (SpecialLinearGroup (Half n) ℂ)}
    (h : Γ.relIndex (arithmeticGroup c n) ≠ 0) : ContainsPowers c (matricesOf Γ) := by
  intro g hg
  let a : SpecialLinearGroup (Half n) ℂ := ⟨g,hg.1⟩
  have ha : a ∈ arithmeticGroup c n := Subgroup.subset_closure hg
  obtain ⟨m,hm,_,hm'⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero h ha
  exact ⟨m,hm,a^m,hm'.1,SpecialLinearGroup.coe_pow a m⟩

theorem finite_index_zariski_density (hn : 0 < n) {Γ : Subgroup (SpecialLinearGroup (Half n) ℂ)}
    (h : Γ.relIndex (arithmeticGroup c n) ≠ 0) (P : Equations (Half n))
    (hp : ∀ A ∈ Γ, value P (A : Mat (Half n)) = 0) (M : Mat (Half n)) (hd : M.det = 1) :
    value P M = 0 := by
  apply su_zariski_density hn (finite_index_powers h) P _ M hd
  rintro _ ⟨A,hA,rfl⟩
  exact hp A hA

end Density

section LieDensity
open Matrix
variable {n : ℕ} {c : Cover}

theorem zClosure_eq_SL (hn : 0 < n) {Γ : Subgroup (SpecialLinearGroup (Half n) ℂ)}
    (h : Γ.relIndex (arithmeticGroup c n) ≠ 0) (M : Mat (Half n)) :
    M ∈ zClosure (matricesOf Γ) ↔ M.det = 1 := by
  constructor
  · intro hm
    let X : Matrix (Half n) (Half n) (Equations (Half n)) :=
      Matrix.of fun i j => MvPolynomial.X (i,j)
    have he (A : Mat (Half n)) : value (X.det - 1) A = A.det - 1 := by
      rw [value, map_sub, map_one, RingHom.map_det]
      congr 2
      ext i j
      simp [X]
    have hkey := hm (X.det - 1) 1 1 (by
      rintro _ ⟨A,hA,rfl⟩
      rw [one_mul, mul_one, he, sub_eq_zero]
      exact A.property)
    rwa [one_mul, mul_one, he, sub_eq_zero] at hkey
  · exact elementary_generate _ (.inl ⟨0, hn⟩) (all_roots (finite_index_powers h)) M

/-- The smallest complex vector space closed under commutators and containing
the integral Hermitian block directions. -/
def suLie (c : Cover) (n : ℕ) : Submodule ℂ (Mat (Half n)) :=
  sInf {L | (∀ X ∈ L, ∀ Y ∈ L, X*Y - Y*X ∈ L) ∧
    ∀ (u : Bool) (i j : Fin n) (z : ℂ), z ∈ order c → conj z ∈ order c →
      direction u (herm i j z) ∈ L}

lemma traceless_span {I : Type} [Fintype I] [DecidableEq I]
    (r : I) (L : Submodule ℂ (Mat I))
    (hb : ∀ X ∈ L, ∀ Y ∈ L, X*Y-Y*X ∈ L)
    (ho : ∀ i j, i ≠ j → ∀ t, single i j t ∈ L) {A : Mat I} (hA : A.trace = 0) : A ∈ L := by
  let f (i j : I) := single i j (A i j) - single r r (if j = i then A i i else 0)
  have hf (i j : I) : f i j ∈ L := by
    by_cases hij : i = j
    · subst j
      by_cases hi : i = r
      · subst i; simp [f]
      have h := hb _ (ho i r hi (A i i)) _ (ho r i (Ne.symm hi) 1)
      simpa [f, single_mul_single_same] using h
    · simpa [f, Ne.symm hij] using ho i j hij (A i j)
  have he : ∑ i, ∑ j, f i j = A := by
    simp only [f, Finset.sum_sub_distrib, ← matrix_eq_sum_single]
    have hz : ∑ i, ∑ j, single r r (if j = i then A i i else 0) = (0 : Mat I) := by
      ext a b
      simp only [Matrix.sum_apply, single_apply, Matrix.zero_apply]
      split_ifs
      · simpa [Matrix.trace] using hA
      · simp
    rw [hz, sub_zero]
  exact he ▸ L.sum_mem (t := Finset.univ) (f := fun i => ∑ j, f i j)
    (fun i _ => L.sum_mem (fun j _ => hf i j))

/-- The integral special unitary root directions generate exactly sl₂ₙ.
The two coefficients 1 and ζ separate opposite entries of a Hermitian
block. The bracket of opposite units produces the diagonal differences. -/
theorem su_lie_density (c : Cover) (hn : 0 < n) :
    suLie c n = LinearMap.ker (traceLinearMap (Half n) ℂ ℂ) := by
  apply le_antisymm
  · apply sInf_le
    constructor
    · intro X _ Y _
      change (X*Y-Y*X).trace = 0
      rw [trace_sub, trace_mul_comm, sub_self]
    · intro u i j z _ _
      change (direction u (herm i j z)).trace = 0
      rw [herm, direction_add, trace_add, direction_single, direction_single]
      cases u <;> simp [trace_single_eq_of_ne]
  · apply le_sInf
    rintro L ⟨hb,hd⟩ M hM
    have hunit (u : Bool) (i j : Fin n) (t : ℂ) : direction u (single i j t) ∈ L := by
      obtain ⟨a,b,he⟩ := isolate_unit c i j t
      rw [← he, direction_add, direction_smul, direction_smul]
      exact L.add_mem (L.smul_mem _ (hd u i j 1 (one_mem _) (by simp)))
        (L.smul_mem _ (hd u i j _ (root_of_order c).1 (root_of_order c).2))
    have hu (a b : Fin n) (t : ℂ) : single (Sum.inl a) (Sum.inr b) t ∈ L := by
      simpa [direction_single] using hunit true a b t
    have hl (a b : Fin n) (t : ℂ) : single (Sum.inr a) (Sum.inl b) t ∈ L := by
      simpa [direction_single] using hunit false a b t
    refine traceless_span (.inl ⟨0,hn⟩) L hb ?_ hM
    rintro (a|a) (b|b) hab t
    · have h := hb _ (hu a a t) _ (hl a b 1)
      rwa [single_mul_single_same, single_mul_single_of_ne _ _ _ _ hab.symm,
        sub_zero, mul_one] at h
    · exact hu a b t
    · exact hl a b t
    · have h := hb _ (hl a a t) _ (hu a b 1)
      rwa [single_mul_single_same, single_mul_single_of_ne _ _ _ _ hab.symm,
        sub_zero, mul_one] at h

theorem su_lie_finrank (c : Cover) (hn : 0 < n) :
    finrank ℂ (suLie c n) = (2*n)^2 - 1 := by
  rw [su_lie_density c hn]
  let t := traceLinearMap (Half n) ℂ ℂ
  have hs : Function.Surjective t := by
    intro z
    let i : Half n := .inl ⟨0,hn⟩
    exact ⟨single i i z, trace_single_eq_same i z⟩
  have h := t.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, finrank_self, Module.finrank_matrix, finrank_self, mul_one,
    Fintype.card_sum, Fintype.card_fin] at h
  rw [two_mul, sq]
  change finrank ℂ (LinearMap.ker t) = _
  omega

end LieDensity

section LieInterface
open Matrix
variable {n p : ℕ}

/-- Infinitesimal action in the two eigenspaces of the actual Prym lattice.
The matrix indices in the split skew-Hermitian presentation are reindexed
to the interleaved eigenbasis of CP-A1. -/
def lieAction (c : Cover) (M : Mat (Half n)) (x : Coh n) : Coh n :=
  ∑ i, ∑ j, M i j • infinitesimal (frame c n) ((reindexHalf n).symm i)
    ((reindexHalf n).symm j) x

lemma lieAction_single (c : Cover) (i j : Half n) (x : Coh n) :
    lieAction c (single i j 1) x =
      infinitesimal (frame c n) ((reindexHalf n).symm i) ((reindexHalf n).symm j) x := by
  simp [lieAction, single_apply, ite_smul, ite_and]

lemma lieAction_sub (c : Cover) (M N : Mat (Half n)) (x : Coh n) :
    lieAction c (M-N) x = lieAction c M x - lieAction c N x := by
  simp only [lieAction, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem fixed_iff_lie (c : Cover) (hn : 0 < n) (x : ⋀[ℂ]^(2*p) (Forms n)) :
    x ∈ PrymFixed c n p ↔ ∀ M ∈ suLie c n, lieAction c M x = 0 := by
  rw [su_lie_density c hn]
  constructor
  · intro hx M hM
    change M.trace = 0 at hM
    let r : Fin (2*n) := ⟨0,by omega⟩
    have he (i : Half n) :
        ∑ j, M i j • infinitesimal (frame c n) ((reindexHalf n).symm i)
          ((reindexHalf n).symm j) x = M i i • infinitesimal (frame c n) r r x := by
      rw [Finset.sum_eq_single i]
      · rw [hx.2 _ r]
      · intro j _ hji
        rw [hx.1 _ _ ((reindexHalf n).symm.injective.ne hji.symm), smul_zero]
      · simp
    simp only [lieAction, he, ← Finset.sum_smul]
    rw [show ∑ i, M i i = 0 from hM, zero_smul]
  · intro hx
    constructor
    · intro i j h
      have he := hx (single (reindexHalf n i) (reindexHalf n j) 1) (by
        exact trace_single_eq_of_ne _ _ _ ((reindexHalf n).injective.ne h))
      simpa only [lieAction_single, Equiv.symm_apply_apply] using he
    · intro i j
      have he := hx (single (reindexHalf n i) (reindexHalf n i) 1 -
          single (reindexHalf n j) (reindexHalf n j) 1) (by
        change Matrix.trace (single (reindexHalf n i) (reindexHalf n i) (1 : ℂ) -
          single (reindexHalf n j) (reindexHalf n j) 1) = 0
        rw [trace_sub, trace_single_eq_same, trace_single_eq_same, sub_self])
      simpa only [lieAction_sub, lieAction_single, Equiv.symm_apply_apply, sub_eq_zero] using he

end LieInterface

section Rational
variable {n k p : ℕ}
local notation "ι" => ExteriorAlgebra.ι ℂ

def word (v : Fin k → Idx n) : Coh n := ExteriorAlgebra.ιMulti ℂ k (basis n ∘ v)

/-- For a homogeneous class of complementary degree these are its signed
coordinates in the exterior basis of the integral marking. -/
def rationalTests (n k : ℕ) : Submodule ℚ (Coh n) where
  carrier := {x | ∀ v : Fin k → Idx n, ∃ q : ℚ, x * word v = (q : ℂ) • volume n}
  zero_mem' := fun _ => ⟨0, by simp⟩
  add_mem' := by
    intro x y hx hy v
    obtain ⟨a,ha⟩ := hx v
    obtain ⟨b,hb⟩ := hy v
    exact ⟨a+b, by rw [add_mul, ha, hb, Rat.cast_add, add_smul]⟩
  smul_mem' := by
    intro c x hx v
    obtain ⟨a,ha⟩ := hx v
    exact ⟨c*a, by rw [← Rat.cast_smul_eq_qsmul ℂ, smul_mul_assoc, ha, smul_smul, Rat.cast_mul]⟩

lemma word_top (n : ℕ) : (1 : Coh n) ∈ rationalTests n (2*(2*n)) := by
  let f : Fin (2*(2*n)) → Idx n := interleave
    (interleave (fun i => .inl (.inl i)) (fun i => .inl (.inr i)))
    (interleave (fun i => .inr (.inl i)) (fun i => .inr (.inr i)))
  have he : volume n = word f := by
    unfold volume blocks pairs word
    congr 1
    funext i
    simp only [f, interleave, Function.comp_apply]
    cases interleaveIdx (2*n) i with
    | inl j => simp only [Sum.elim_inl, Function.comp_apply]; cases interleaveIdx n j <;> rfl
    | inr j => simp only [Sum.elim_inr, Function.comp_apply]; cases interleaveIdx n j <;> rfl
  have hf : Function.Injective f := by
    intro a b h
    by_contra hn
    apply volume_ne n
    rw [he]
    exact (ExteriorAlgebra.ιMulti ℂ _).map_eq_zero_of_eq _ (congrArg (basis n) h) hn
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf,by simp [Idx, Half]; omega⟩)
  intro v
  rw [one_mul]
  by_cases hv : Function.Injective v
  · let σ := Equiv.ofBijective (e.symm ∘ v)
      (Finite.injective_iff_bijective.mp (e.symm.injective.comp hv))
    have hσ : basis n ∘ v = (basis n ∘ f) ∘ σ := by
      funext i
      exact congrArg (basis n) (e.apply_symm_apply (v i)).symm
    refine ⟨((Perm.sign σ : ℤ) : ℚ), ?_⟩
    rw [he, word, hσ, AlternatingMap.map_perm, Units.smul_def, Rat.cast_intCast,
      Int.cast_smul_eq_zsmul]
    rfl
  · obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hv
    exact ⟨0, by rw [Rat.cast_zero,zero_smul]; exact
      (ExteriorAlgebra.ιMulti ℂ _).map_eq_zero_of_eq _ (congrArg (basis n) hij) hne⟩

lemma rat_append {x : Coh n} (hx : x ∈ rationalTests n (k+1)) (i : Idx n) :
    x * ι (basis n i) ∈ rationalTests n k := by
  intro v
  have he : word (Fin.cons i v) = ι (basis n i) * word v := by
    rw [word, ExteriorAlgebra.ιMulti_succ_apply]
    simp [word, Matrix.vecTail, Function.comp_def]
  rw [mul_assoc, ← he]
  exact hx _

lemma rat_int {x : Coh n} (hx : x ∈ rationalTests n k) (a : ℤ) :
    (a : ℂ) • x ∈ rationalTests n k := by
  simpa only [← Rat.cast_smul_eq_qsmul ℂ, Rat.cast_intCast] using
    (rationalTests n k).smul_mem (a : ℚ) hx

lemma rat_theta {x : Coh n} (hx : x ∈ rationalTests n (k+2)) (c : Cover) :
    x * (θ c n : Coh n) ∈ rationalTests n k := by
  simp only [θ, sympVec, Submodule.coe_sum, Finset.mul_sum, coe_ιMulti_two]
  apply Submodule.sum_mem
  intro i _
  simp only [interleave, Function.comp_apply]
  cases interleaveIdx n i with
  | inl l =>
    simp only [Sum.elim_inl, map_add, map_smul, ← mul_assoc, mul_add, mul_smul_comm]
    exact Submodule.add_mem _ (rat_int (rat_append (rat_append hx _) _) _)
      (rat_int (rat_append (rat_append hx _) _) _)
  | inr l =>
    simp only [Sum.elim_inr, map_add, map_smul, ← mul_assoc, mul_add, mul_smul_comm]
    exact Submodule.add_mem _ (rat_int (rat_append (rat_append hx _) _) _)
      (rat_int (rat_append (rat_append hx _) _) _)

lemma rational_Ap (c : Cover) (hk : 2*p+k = 2*(2*n)) :
    (Ap c n p : Coh n) ∈ rationalTests n k := by
  have hpow (p k : ℕ) (he : 2*p+k = 2*(2*n)) : (θ c n : Coh n)^p ∈ rationalTests n k := by
    induction p generalizing k with
    | zero => rw [pow_zero, show k = 2*(2*n) by omega]; exact word_top n
    | succ p ih => rw [pow_succ]; exact rat_theta (ih _ (by omega)) c
  change (p.factorial : ℂ)⁻¹ • (θ c n : Coh n)^p ∈ _
  simpa only [← Rat.cast_smul_eq_qsmul ℂ, Rat.cast_inv, Rat.cast_natCast] using
    (rationalTests n k).smul_mem ((p.factorial : ℚ)⁻¹) (hpow p k hk)

def quadraticPair (c : Cover) (k : ℕ) (x y : Coh n) : Prop :=
  ∃ b ∈ rationalTests n k, ∃ d ∈ rationalTests n k, x = b + ζ c • d ∧ y = b + conj (ζ c) • d

lemma quadratic_step (c : Cover) (z : ℂ) (hz : z^2 + (traceCoeff c : ℂ)*z + 1 = 0)
    (b d u v : Coh n) :
    (b + z • d)*(u+z • v) =
      b*u - d*v + z • (d*u + b*v - (traceCoeff c : ℂ) • (d*v)) := by
  have he : z*z = -1 - (traceCoeff c : ℂ)*z := by linear_combination hz
  have h : (b + z • d)*(u+z • v) =
      b*u + z • (d*u+b*v) + (z*z) • (d*v) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    module
  rw [h, he]
  module

lemma quadratic_append {c : Cover} {x y : Coh n} (h : quadraticPair c (k+1) x y)
    (i j : Idx n) : quadraticPair c k
      (x * ι (basis n i + ζ c • basis n j)) (y * ι (basis n i + conj (ζ c) • basis n j)) := by
  obtain ⟨b,hb,d,hd,rfl,rfl⟩ := h
  refine ⟨_, Submodule.sub_mem _ (rat_append hb i) (rat_append hd j), _,
    Submodule.sub_mem _ (Submodule.add_mem _ (rat_append hd i) (rat_append hb j))
      (rat_int (rat_append hd j) (traceCoeff c)), ?_, ?_⟩
  · rw [map_add, map_smul]; exact quadratic_step c _ (ζ_poly c) _ _ _ _
  · rw [map_add, map_smul]; exact quadratic_step c _ (ζ_bar_poly c) _ _ _ _

lemma quadratic_word {c : Cover} {x y : Coh n} {r : ℕ} (h : quadraticPair c (k+r) x y)
    (u v : Fin r → Idx n) : quadraticPair c k
      (x * ExteriorAlgebra.ιMulti ℂ r (fun i => basis n (u i) + ζ c • basis n (v i)))
      (y * ExteriorAlgebra.ιMulti ℂ r (fun i => basis n (u i) + conj (ζ c) • basis n (v i))) := by
  induction r generalizing x y with
  | zero => simpa using h
  | succ r ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply, ← mul_assoc, ← mul_assoc]
    exact ih (quadratic_append h (u 0) (v 0)) (u ∘ Fin.succ) (v ∘ Fin.succ)

lemma quadratic_det (c : Cover) (n : ℕ) :
    quadraticPair c (2*n) (w c n : Coh n) (wBar c n : Coh n) := by
  let u : Fin (2*n) → Idx n := interleave (fun i => .inl (.inl i)) (fun i => .inr (.inl i))
  let v : Fin (2*n) → Idx n := interleave (fun i => .inl (.inr i)) (fun i => .inr (.inr i))
  have he (z : ℂ) : factors z n = fun i => basis n (u i) + z • basis n (v i) := by
    funext i
    simp only [factors, u, v, interleave, Function.comp_apply]
    cases interleaveIdx n i <;> rfl
  have h : quadraticPair c (2*n+2*n) (1 : Coh n) 1 := by
    rw [← two_mul]
    exact ⟨1,word_top _,0,Submodule.zero_mem _,by simp,by simp⟩
  simpa only [w,wBar,detLine,exteriorPower.ιMulti_apply_coe, he, one_mul] using
    quadratic_word h u v

/-- The rational coordinates of the two determinant lines, w = B + ζ D. -/
def weilD (c : Cover) (n : ℕ) : Middle n :=
  (ζ c - conj (ζ c))⁻¹ • (w c n - wBar c n)

def weilB (c : Cover) (n : ℕ) : Middle n := w c n - ζ c • weilD c n

theorem rational_weil (c : Cover) (n : ℕ) :
    (weilB c n : Coh n) ∈ rationalTests n (2*n) ∧
    (weilD c n : Coh n) ∈ rationalTests n (2*n) ∧
    w c n = weilB c n + ζ c • weilD c n ∧
    wBar c n = weilB c n + conj (ζ c) • weilD c n := by
  obtain ⟨b,hb,d,hd,h,h'⟩ := quadratic_det c n
  have he : (weilD c n : Coh n) = d := by
    rw [weilD, Submodule.coe_smul, Submodule.coe_sub,h,h',add_sub_add_left_eq_sub,
      ← sub_smul, inv_smul_smul₀ (sub_ne_zero.mpr (ζ_diff c).symm)]
  have hf : (weilB c n : Coh n) = b := by
    rw [weilB, Submodule.coe_sub, Submodule.coe_smul,h,he,add_sub_cancel_right]
  exact ⟨hf.symm ▸ hb, he.symm ▸ hd, Subtype.ext (by
    rw [Submodule.coe_add, Submodule.coe_smul,h,hf,he]), Subtype.ext (by
    rw [Submodule.coe_add, Submodule.coe_smul,h',hf,he])⟩

lemma weil_span (c : Cover) (n : ℕ) :
    W c n = Submodule.span ℂ (Set.range ![weilB c n, weilD c n]) := by
  have hw : w c n ∈ W c n := Submodule.subset_span ⟨0,rfl⟩
  have hb : wBar c n ∈ W c n := Submodule.subset_span ⟨1,rfl⟩
  have hd : weilD c n ∈ W c n := Submodule.smul_mem _ _ (Submodule.sub_mem _ hw hb)
  let T := Submodule.span ℂ (Set.range ![weilB c n, weilD c n])
  have hB : weilB c n ∈ T := Submodule.subset_span ⟨0,rfl⟩
  have hD : weilD c n ∈ T := Submodule.subset_span ⟨1,rfl⟩
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact (rational_weil c n).2.2.1.symm ▸ T.add_mem hB (T.smul_mem (ζ c) hD)
    · exact (rational_weil c n).2.2.2.symm ▸ T.add_mem hB (T.smul_mem (conj (ζ c)) hD)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact Submodule.sub_mem _ hw (Submodule.smul_mem _ _ hd)
    · exact hd

lemma word_ext (hk : 2*p+k = 2*(2*n)) {x y : ⋀[ℂ]^(2*p) (Forms n)}
    (h : ∀ v : Fin k → Idx n, (x : Coh n)*word v = (y : Coh n)*word v) : x = y := by
  let vol := LinearEquiv.ofFinrankEq (R := ℂ)
    (⋀[ℂ]^(finrank ℂ (Forms n)) (Forms n)) ℂ
    (by rw [exteriorPower.finrank_eq, Nat.choose_self, finrank_self])
  have hd : 2*p+k = finrank ℂ (Forms n) := hk.trans (forms_rank n).symm
  apply (LinearMap.IsPerfPair.bijective_left (exteriorPower.wedgePairing vol hd)).1
  apply LinearMap.ext_on (exteriorPower.ιMulti_span ℂ k (Forms n))
  rintro _ ⟨u,rfl⟩
  have he : (LinearMap.mul ℂ (Coh n) x).compAlternatingMap (ExteriorAlgebra.ιMulti ℂ k) =
      (LinearMap.mul ℂ (Coh n) y).compAlternatingMap (ExteriorAlgebra.ιMulti ℂ k) :=
    (basis n).ext_alternating (fun v _ => h v)
  have hh : exteriorPower.wedge ℂ (Forms n) (2*p) k x (exteriorPower.ιMulti ℂ _ u) =
      exteriorPower.wedge ℂ (Forms n) (2*p) k y (exteriorPower.ιMulti ℂ _ u) := by
    apply Subtype.ext
    rw [coe_wedge, coe_wedge, exteriorPower.ιMulti_apply_coe]
    exact AlternatingMap.congr_fun he u
  simp only [exteriorPower.wedgePairing, LinearMap.compr₂_apply, hh]

/-- Descent by projecting complex coefficients to ℚ, evaluated on each
complementary integral basis word. No choice of projection changes the span. -/
theorem rational_descent {I : Type} [Fintype I] (hk : 2*p+k = 2*(2*n))
    (b : I → ⋀[ℂ]^(2*p) (Forms n))
    (hb : ∀ i, (b i : Coh n) ∈ rationalTests n k)
    (x : ⋀[ℂ]^(2*p) (Forms n)) (hx : (x : Coh n) ∈ rationalTests n k)
    (hs : x ∈ Submodule.span ℂ (Set.range b)) : x ∈ Submodule.span ℚ (Set.range b) := by
  obtain ⟨coeff,hcoeff⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hs
  obtain ⟨π,hπ⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℂ) ≠ 0)
  have hq (a : ℚ) (u : ℂ) : π (u * a) = π u * a := by
    rw [mul_comm, ← smul_eq_mul, Rat.cast_smul_eq_qsmul, map_smul, smul_eq_mul, mul_comm]
  refine (Submodule.mem_span_range_iff_exists_fun ℚ).mpr ⟨π ∘ coeff, word_ext hk ?_⟩
  intro v
  choose q hqv using fun i => hb i v
  obtain ⟨r,hr⟩ := hx v
  have he : ∑ i, coeff i * (q i : ℂ) = (r : ℂ) := by
    apply smul_left_injective ℂ (volume_ne n)
    change (∑ i, coeff i * (q i : ℂ)) • volume n = (r : ℂ) • volume n
    rw [← hr, ← hcoeff, Submodule.coe_sum, Finset.sum_mul, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Submodule.coe_smul, smul_mul_assoc, hqv, smul_smul]
  have hp : ∑ i, π (coeff i) * q i = r := by
    have hr' : π (r : ℂ) = r := by simpa [hπ] using hq r 1
    simpa only [map_sum, hq, hr'] using congrArg π he
  rw [hr, Submodule.coe_sum, Finset.sum_mul]
  conv_rhs => rw [← hp, Rat.cast_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Function.comp_apply, ← Rat.cast_smul_eq_qsmul ℂ, Submodule.coe_smul, smul_mul_assoc,
      hqv, smul_smul, Rat.cast_mul]

/-- The rational form of the joint kernel in the integral marking. -/
def rationalFixed (c : Cover) (n p : ℕ) : Submodule ℚ (⋀[ℂ]^(2*p) (Forms n)) :=
  (PrymFixed c n p).restrictScalars ℚ ⊓ (rationalTests n (2*(2*n-p))).comap
    ((⋀[ℂ]^(2*p) (Forms n)).subtype.restrictScalars ℚ)

lemma rational_basis {I : Type} [Fintype I] {c : Cover} (hp : p ≤ 2*n)
    (b : I → ⋀[ℂ]^(2*p) (Forms n))
    (hb : ∀ i, (b i : Coh n) ∈ rationalTests n (2*(2*n-p)))
    (hs : PrymFixed c n p = Submodule.span ℂ (Set.range b))
    (hd : finrank ℂ (PrymFixed c n p) = Fintype.card I) :
    rationalFixed c n p = Submodule.span ℚ (Set.range b) ∧ LinearIndependent ℚ b ∧
    finrank ℚ (rationalFixed c n p) = Fintype.card I := by
  have hi : LinearIndependent ℂ b := linearIndependent_iff_card_eq_finrank_span.mpr (by
    rw [hs] at hd; exact hd.symm)
  have he : rationalFixed c n p = Submodule.span ℚ (Set.range b) := by
    apply le_antisymm
    · rintro x ⟨hx,hx'⟩
      exact rational_descent (by omega) b hb x hx' (hs ▸ (show x ∈ PrymFixed c n p from hx))
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact ⟨show b i ∈ PrymFixed c n p by rw [hs]; exact Submodule.subset_span ⟨i,rfl⟩, hb i⟩
  exact ⟨he,hi.restrict_scalars' ℚ, by rw [he,finrank_span_eq_card (hi.restrict_scalars' ℚ)]⟩

theorem lemma_6_1_rational (c : Cover) (hn : 0 < n) (hp : p ≤ 2*n) :
    (p ≠ n → rationalFixed c n p = Submodule.span ℚ {Ap c n p} ∧
      finrank ℚ (rationalFixed c n p) = 1) ∧
    rationalFixed c n n = Submodule.span ℚ {A c n} ⊔
      Submodule.span ℚ (Set.range ![weilB c n, weilD c n]) ∧
    LinearIndependent ℚ ![A c n, weilB c n, weilD c n] ∧
    finrank ℚ (rationalFixed c n n) = 3 := by
  constructor
  · intro h
    have he := complex_invariants c hn hp
    have ht := rational_basis (c := c) hp (fun _ : Fin 1 => Ap c n p)
      (fun _ => rational_Ap c (by omega)) (by simp [he.1 h]) (by simp [he.2.2.2, h])
    simpa using And.intro ht.1 ht.2.2
  · have ht := rational_basis (c := c) (show n ≤ 2*n by omega)
        ![A c n, weilB c n, weilD c n] (by
          intro i
          rw [show 2*(2*n-n) = 2*n by omega]
          fin_cases i
          · exact rational_Ap c (show 2*n+2*n = 2*(2*n) by omega)
          · exact (rational_weil c n).1
          · exact (rational_weil c n).2.1)
        (by rw [middle_decomposition c hn, weil_span, Matrix.range_cons (A c n), Submodule.span_union])
        (by rw [(complex_invariants c hn (show n ≤ 2*n by omega)).2.2.2]; simp)
    rw [Matrix.range_cons, Submodule.span_union, Fintype.card_fin] at ht
    exact ht

end Rational

/-- Lemma 6.1, the invariant calculation over ℚ with its complex Lie
action. The geometric assertion identifying very general Hodge classes
with these invariants is the separate Hodge locus and monodromy step. -/
theorem lemma_6_1_su_invariants {n p : ℕ} (c : Cover) (hn : 0 < n) (hp : p ≤ 2*n) :
    (∀ x : ⋀[ℂ]^(2*p) (Forms n), x ∈ rationalFixed c n p ↔
      (∀ M ∈ suLie c n, lieAction c M x = 0) ∧
      (x : Coh n) ∈ rationalTests n (2*(2*n-p))) ∧
    (p ≠ n → rationalFixed c n p = Submodule.span ℚ {Ap c n p}) ∧
    rationalFixed c n n = Submodule.span ℚ {A c n} ⊔
      Submodule.span ℚ (Set.range ![weilB c n, weilD c n]) ∧
    LinearIndependent ℚ ![A c n, weilB c n, weilD c n] ∧
    finrank ℚ (rationalFixed c n p) = (if p = n then 3 else 1) ∧
    suLie c n = LinearMap.ker (Matrix.traceLinearMap (Half n) ℂ ℂ) ∧
    finrank ℂ (suLie c n) = (2*n)^2 - 1 := by
  obtain ⟨h,hm,hi,hr⟩ := lemma_6_1_rational c hn hp
  refine ⟨fun x => and_congr (fixed_iff_lie c hn x) Iff.rfl, fun he => (h he).1,
    hm,hi,?_,su_lie_density c hn,su_lie_finrank c hn⟩
  split_ifs with e
  · subst p; exact hr
  · exact (h e).2

end Proofs.CyclicPryms.CP_A3
