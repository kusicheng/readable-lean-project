import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

open SimpleGraph Equiv

section HypercubeAutomorphisms

variable (k : ℕ)

/-- The vertices of the cube are bit vectors of length $k$. -/
abbrev CubeVertex (k : ℕ) := Fin k → ZMod 2

/-- Two vertices of the cube graph are adjacent when they differ in exactly one coordinate. -/
def hypercubeGraph (k : ℕ) : SimpleGraph (CubeVertex k) where
  Adj x y := ∃! i : Fin k, x i ≠ y i
  symm := by
    intro x y h
    simpa only [ne_comm] using h
  loopless := by
    rintro x ⟨i, hi, _⟩
    exact hi rfl

/-- The basis vector at coordinate $i$ is $1$ there and $0$ everywhere else. -/
def basisVec (i : Fin k) : CubeVertex k := Pi.single i 1

private lemma bit_add_one_add_one (a : ZMod 2) : a + 1 + 1 = a := by
  rw [add_assoc, show (1 : ZMod 2) + 1 = 0 by decide, add_zero]

private lemma bit_eq_one {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a <;> first | exact (ha rfl).elim | rfl

private lemma bit_eq_add_one {a b : ZMod 2} (hne : a ≠ b) : b = a + 1 := by
  have hsub : b - a ≠ 0 := fun h => hne (sub_eq_zero.mp h).symm
  calc
    b = (b - a) + a := (sub_add_cancel b a).symm
    _ = a + 1 := by rw [bit_eq_one hsub, add_comm]

@[simp] lemma basisVec_same (i : Fin k) : basisVec k i i = 1 :=
  Pi.single_eq_same i 1

@[simp] lemma basisVec_other {i j : Fin k} (h : j ≠ i) : basisVec k i j = 0 :=
  Pi.single_eq_of_ne h 1

lemma basisVec_injective : Function.Injective (basisVec k) := by
  intro i j h
  by_cases hij : i = j
  · exact hij
  · have h' := congrFun h i
    rw [basisVec_same, basisVec_other k hij] at h'
    exact (one_ne_zero h').elim

lemma cube_flip_twice (x : CubeVertex k) (i : Fin k) :
    x + basisVec k i + basisVec k i = x := by
  funext j
  by_cases hji : j = i
  · subst j
    simpa only [Pi.add_apply, basisVec_same] using bit_add_one_add_one (x i)
  · simp only [Pi.add_apply, basisVec_other k hji, add_zero]

/-- Adjacency in the cube is equivalent to flipping one bit. -/
lemma hypercubeGraph_adj_iff (x y : CubeVertex k) :
    (hypercubeGraph k).Adj x y ↔ ∃ i : Fin k, y = x + basisVec k i := by
  change (∃! i : Fin k, x i ≠ y i) ↔ ∃ i : Fin k, y = x + basisVec k i
  constructor
  · rintro ⟨i, hi, huniq⟩
    refine ⟨i, funext fun j => ?_⟩
    by_cases hji : j = i
    · subst j
      simpa only [Pi.add_apply, basisVec_same] using bit_eq_add_one hi
    · have hxy : x j = y j := by
        by_contra hne
        exact hji (huniq j hne)
      simp only [Pi.add_apply, basisVec_other k hji, add_zero, hxy]
  · rintro ⟨i, rfl⟩
    refine ⟨i, ?_, ?_⟩
    · intro h
      simp only [Pi.add_apply, basisVec_same] at h
      exact zero_ne_one (add_left_cancel ((add_zero (x i)).trans h))
    · intro j hj
      exact Classical.byContradiction fun hji =>
        hj (by simp only [Pi.add_apply, basisVec_other k hji, add_zero])

/-- First permute the input coordinates and then add the bit vector $a$. -/
def phiEquiv (a : CubeVertex k) (σ : Perm (Fin k)) : CubeVertex k ≃ CubeVertex k where
  toFun x i := x (σ i) + a i
  invFun y i := y (σ.symm i) + a (σ.symm i)
  left_inv x := funext fun i => by
    change x (σ (σ.symm i)) + a (σ.symm i) + a (σ.symm i) = x i
    rw [σ.apply_symm_apply, add_assoc, ZModModule.add_self, add_zero]
  right_inv y := funext fun i => by
    change y (σ.symm (σ i)) + a (σ.symm (σ i)) + a i = y i
    rw [σ.symm_apply_apply, add_assoc, ZModModule.add_self, add_zero]

/-- A coordinate permutation followed by a translation is a graph automorphism. -/
def phiAut (a : CubeVertex k) (σ : Perm (Fin k)) : hypercubeGraph k ≃g hypercubeGraph k where
  toEquiv := phiEquiv k a σ
  map_rel_iff' := by
    intro x y
    change (∃! i : Fin k, x (σ i) + a i ≠ y (σ i) + a i) ↔
      (∃! i : Fin k, x i ≠ y i)
    apply σ.existsUnique_congr
    intro i
    exact not_congr ⟨add_right_cancel, fun h => congrArg (· + a i) h⟩

@[simp] lemma phiAut_apply (a : CubeVertex k) (σ : Perm (Fin k)) (x : CubeVertex k)
    (i : Fin k) : phiAut k a σ x i = x (σ i) + a i := rfl

lemma phiAut_zero (a : CubeVertex k) (σ : Perm (Fin k)) : phiAut k a σ 0 = a := by
  funext i
  rw [phiAut_apply, Pi.zero_apply, zero_add]

lemma phiAut_basis (a : CubeVertex k) (σ : Perm (Fin k)) (i : Fin k) :
    phiAut k a σ (basisVec k i) = basisVec k (σ.symm i) + a := by
  funext j
  rw [phiAut_apply, Pi.add_apply]
  by_cases hj : σ j = i
  · have hj' : j = σ.symm i := σ.apply_eq_iff_eq_symm_apply.mp hj
    rw [hj, hj', basisVec_same, basisVec_same]
  · have hj' : j ≠ σ.symm i := fun heq => hj (σ.apply_eq_iff_eq_symm_apply.mpr heq)
    rw [basisVec_other k hj, basisVec_other k hj']

/-- An automorphism fixing the origin permutes its neighbors, the basis vectors. -/
lemma exists_perm_of_map_zero (f : hypercubeGraph k ≃g hypercubeGraph k) (hf0 : f 0 = 0) :
    ∃ σ : Perm (Fin k), ∀ i : Fin k, f (basisVec k i) = basisVec k (σ i) := by
  have h_adj : ∀ i : Fin k, ∃ j : Fin k, f (basisVec k i) = basisVec k j := by
    intro i
    have h0i : (hypercubeGraph k).Adj 0 (basisVec k i) :=
      (hypercubeGraph_adj_iff k 0 (basisVec k i)).2 ⟨i, (zero_add _).symm⟩
    have hf0i := f.map_adj_iff.mpr h0i
    rw [hf0] at hf0i
    obtain ⟨j, hj⟩ := (hypercubeGraph_adj_iff k 0 (f (basisVec k i))).1 hf0i
    exact ⟨j, hj.trans (zero_add (basisVec k j))⟩
  choose g hg using h_adj
  have hg_inj : Function.Injective g := by
    intro i j hij
    apply basisVec_injective k
    apply f.injective
    rw [hg i, hg j, hij]
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj), hg⟩

/-- The support of a cube vertex consists of its nonzero coordinates. -/
def cubeSupport (x : CubeVertex k) : Finset (Fin k) :=
  Finset.univ.filter fun i => x i ≠ 0

@[simp] lemma mem_cubeSupport (x : CubeVertex k) (i : Fin k) :
    i ∈ cubeSupport k x ↔ x i ≠ 0 := by
  simp [cubeSupport]

/-- Flipping a nonzero coordinate removes it from the support. -/
lemma cubeSupport_flip (x : CubeVertex k) (i : Fin k) (hi : x i ≠ 0) :
    cubeSupport k (x + basisVec k i) = (cubeSupport k x).erase i := by
  ext j
  by_cases hji : j = i
  · subst j
    simp only [mem_cubeSupport, Pi.add_apply, basisVec_same, bit_eq_one hi,
      show (1 : ZMod 2) + 1 = 0 by decide, ne_self_iff_false, Finset.mem_erase,
      false_and]
  · simp only [mem_cubeSupport, Pi.add_apply, basisVec_other k hji, add_zero,
      Finset.mem_erase]
    exact ⟨fun h => ⟨hji, h⟩, And.right⟩

lemma cubeSupport_flip_card_lt (x : CubeVertex k) (i : Fin k) (hi : x i ≠ 0) :
    (cubeSupport k (x + basisVec k i)).card < (cubeSupport k x).card := by
  rw [cubeSupport_flip k x i hi]
  exact Finset.card_lt_card (Finset.erase_ssubset ((mem_cubeSupport k x i).2 hi))

/-- The two different single-bit flips of a vertex have just two possible common
neighbors, obtained by flipping neither or both of those bits. -/
lemma cube_common_neighbor (x v : CubeVertex k) {i j : Fin k} (hij : i ≠ j)
    (hi : (hypercubeGraph k).Adj (x + basisVec k i) v)
    (hj : (hypercubeGraph k).Adj (x + basisVec k j) v) :
    v = x ∨ v = x + basisVec k j + basisVec k i := by
  obtain ⟨p, hp⟩ := (hypercubeGraph_adj_iff k _ _).1 hi
  obtain ⟨q, hq⟩ := (hypercubeGraph_adj_iff k _ _).1 hj
  by_cases hpi : p = i
  · subst p
    exact Or.inl (hp.trans (cube_flip_twice k x i))
  · have hqi : q = i := by
      by_contra hne
      have hcoord := congrFun (hp.symm.trans hq) i
      simp only [Pi.add_apply, basisVec_same, basisVec_other k (Ne.symm hpi),
        basisVec_other k hij, basisVec_other k (Ne.symm hne), add_zero] at hcoord
      exact one_ne_zero (add_left_cancel (hcoord.trans (add_zero _).symm))
    exact Or.inr (hqi ▸ hq)

/-- An automorphism fixing the origin and every basis vector is the identity. -/
lemma eq_id_of_fix_zero_and_basis (f : hypercubeGraph k ≃g hypercubeGraph k)
    (hf0 : f 0 = 0) (hfb : ∀ i : Fin k, f (basisVec k i) = basisVec k i) :
    f = SimpleGraph.Iso.refl := by
  apply RelIso.ext
  have hfix : ∀ n : ℕ, ∀ x : CubeVertex k, (cubeSupport k x).card = n → f x = x := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hn
      by_cases hnonzero : ∃ i : Fin k, x i ≠ 0
      · obtain ⟨i, hi⟩ := hnonzero
        by_cases hsecond : ∃ j : Fin k, j ≠ i ∧ x j ≠ 0
        · obtain ⟨j, hji, hj⟩ := hsecond
          let y := x + basisVec k i
          let w := x + basisVec k j
          let z := w + basisVec k i
          have hy : (cubeSupport k y).card < n := hn ▸ cubeSupport_flip_card_lt k x i hi
          have hw : (cubeSupport k w).card < n := hn ▸ cubeSupport_flip_card_lt k x j hj
          have hwi : w i ≠ 0 := by
            change (x + basisVec k j) i ≠ 0
            simpa only [Pi.add_apply, basisVec_other k hji.symm, add_zero] using hi
          have hz : (cubeSupport k z).card < n :=
            (cubeSupport_flip_card_lt k w i hwi).trans hw
          have hyx : (hypercubeGraph k).Adj x y :=
            (hypercubeGraph_adj_iff k x y).2 ⟨i, rfl⟩
          have hwx : (hypercubeGraph k).Adj x w :=
            (hypercubeGraph_adj_iff k x w).2 ⟨j, rfl⟩
          have hyfx : (hypercubeGraph k).Adj y (f x) := by
            have h := f.map_adj_iff.mpr hyx.symm
            rwa [ih _ hy y rfl] at h
          have hwfx : (hypercubeGraph k).Adj w (f x) := by
            have h := f.map_adj_iff.mpr hwx.symm
            rwa [ih _ hw w rfl] at h
          rcases cube_common_neighbor k x (f x) hji.symm hyfx hwfx with h | h
          · exact h
          · have hxz : x = z := f.injective (h.trans (ih _ hz z rfl).symm)
            rw [← hxz, hn] at hz
            exact (Nat.lt_irrefl n hz).elim
        · have hx : x = basisVec k i := by
            funext j
            by_cases hji : j = i
            · subst j
              rw [basisVec_same, bit_eq_one hi]
            · have hj : x j = 0 := Classical.byContradiction fun hj =>
                hsecond ⟨j, hji, hj⟩
              rw [hj, basisVec_other k hji]
          rw [hx, hfb i]
      · have hx : x = 0 :=
          funext fun i => Classical.byContradiction fun hi => hnonzero ⟨i, hi⟩
        rw [hx, hf0]
  intro x
  exact hfix _ x rfl

/-- The translation and permutation of a cube automorphism are read from its
values at the origin and basis vectors. -/
lemma phiAut_injective :
    Function.Injective (fun p : CubeVertex k × Perm (Fin k) => phiAut k p.1 p.2) := by
  rintro ⟨a, σ⟩ ⟨b, τ⟩ h
  change phiAut k a σ = phiAut k b τ at h
  have hab : a = b := by
    rw [← phiAut_zero k a σ, h, phiAut_zero]
  subst b
  have hst : σ.symm = τ.symm := by
    apply Equiv.ext
    intro i
    apply basisVec_injective k
    apply add_right_cancel (b := a)
    rw [← phiAut_basis, h, phiAut_basis]
  exact Prod.ext rfl (Equiv.symm_bijective.injective hst)

/-- Every automorphism of the cube has a unique translation and coordinate permutation. -/
theorem hypercube_aut_classification (f : hypercubeGraph k ≃g hypercubeGraph k) :
    ∃! p : CubeVertex k × Perm (Fin k), f = phiAut k p.1 p.2 := by
  let a := f 0
  let t := phiAut k a (Equiv.refl (Fin k))
  let g := RelIso.trans f (RelIso.symm t)
  have ht0 : t 0 = a := phiAut_zero k a _
  have hg0 : g 0 = 0 := RelIso.symm_apply_eq t |>.2 ht0.symm
  obtain ⟨σ, hσ⟩ := exists_perm_of_map_zero k g hg0
  let p := phiAut k a σ.symm
  have hp0 : f 0 = p 0 := (phiAut_zero k a σ.symm).symm
  have hpb : ∀ i : Fin k, f (basisVec k i) = p (basisVec k i) := by
    intro i
    have h := congrArg t (hσ i)
    change t (RelIso.symm t (f (basisVec k i))) = t (basisVec k (σ i)) at h
    rw [RelIso.apply_symm_apply] at h
    change _ = phiAut k a σ.symm (basisVec k i)
    rw [h]
    change phiAut k a (Equiv.refl (Fin k)) (basisVec k (σ i)) = _
    simp only [phiAut_basis, Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_symm]
  let h := RelIso.trans f (RelIso.symm p)
  have hh0 : h 0 = 0 := (RelIso.symm_apply_eq p).2 hp0
  have hhb : ∀ i : Fin k, h (basisVec k i) = basisVec k i :=
    fun i => (RelIso.symm_apply_eq p).2 (hpb i)
  have hid := eq_id_of_fix_zero_and_basis k h hh0 hhb
  have hf : f = p := by
    apply RelIso.ext
    intro x
    have hx := DFunLike.congr_fun hid x
    change RelIso.symm p (f x) = x at hx
    exact (RelIso.symm_apply_eq p).1 hx
  refine ⟨(a, σ.symm), hf, ?_⟩
  intro q hq
  exact phiAut_injective k (hq.symm.trans hf)

/-- Bit vectors and coordinate permutations parameterize the automorphisms of the cube. -/
noncomputable def hypercubeAutEquiv :
    (CubeVertex k × Perm (Fin k)) ≃ (hypercubeGraph k ≃g hypercubeGraph k) := by
  apply Equiv.ofBijective (fun p : CubeVertex k × Perm (Fin k) => phiAut k p.1 p.2)
  refine ⟨phiAut_injective k, ?_⟩
  intro f
  obtain ⟨p, hp, _⟩ := hypercube_aut_classification k f
  exact ⟨p, hp.symm⟩

noncomputable instance hypercubeAutFintype : Fintype (hypercubeGraph k ≃g hypercubeGraph k) :=
  Fintype.ofEquiv (CubeVertex k × Perm (Fin k)) (hypercubeAutEquiv k)

/-- The $k$-cube has $k!\cdot 2^k$ automorphisms. -/
theorem card_hypercube_aut : Fintype.card (hypercubeGraph k ≃g hypercubeGraph k) =
    k.factorial * 2 ^ k := by
  calc
    Fintype.card (hypercubeGraph k ≃g hypercubeGraph k) =
        Fintype.card (CubeVertex k × Perm (Fin k)) :=
      Fintype.card_congr (hypercubeAutEquiv k).symm
    _ = k.factorial * 2 ^ k := by
      unfold CubeVertex
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, ZMod.card,
        Nat.mul_comm]

end HypercubeAutomorphisms
