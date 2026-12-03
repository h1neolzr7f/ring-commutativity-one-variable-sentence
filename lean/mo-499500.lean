import OMAStatements.S_mo_499500

open OMA.S_mo_499500

namespace MO499500Disproof

private instance : DecidableEq (FreeMonoid Bool) :=
  fun a b => decidable_of_iff (a.toList = b.toList) FreeMonoid.toList.injective.eq_iff

/-! ### Part 1: Shortlex order on `List Bool` -/

private def lexLt : List Bool → List Bool → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a = b then lexLt as bs else (!a && b)

private theorem lexLt_irrefl : ∀ u : List Bool, lexLt u u = false
  | [] => rfl
  | a :: as => by simp [lexLt, lexLt_irrefl as]

private theorem lexLt_trans :
    ∀ {u v w : List Bool}, lexLt u v = true → lexLt v w = true → lexLt u w = true
  | [], [], _, h1, _ => by simp [lexLt] at h1
  | [], _ :: _, [], _, h2 => by simp [lexLt] at h2
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h1, _ => by simp [lexLt] at h1
  | _ :: _, _ :: _, [], _, h2 => by simp [lexLt] at h2
  | a :: as, b :: bs, c :: cs, h1, h2 => by
      cases a <;> cases b <;> cases c <;> simp [lexLt] at h1 h2 ⊢
      · exact lexLt_trans h1 h2
      · exact lexLt_trans h1 h2

private theorem lexLt_total :
    ∀ {u v : List Bool}, u.length = v.length → u ≠ v →
      lexLt u v = true ∨ lexLt v u = true
  | [], [], _, hne => absurd rfl hne
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | a :: as, b :: bs, hlen, hne => by
      cases a <;> cases b <;> simp [lexLt]
      · exact lexLt_total (Nat.succ.inj hlen) (fun h => hne (congrArg (List.cons false) h))
      · exact lexLt_total (Nat.succ.inj hlen) (fun h => hne (congrArg (List.cons true) h))

private theorem lexLt_append_right (w : List Bool) :
    ∀ {u v : List Bool}, u.length = v.length → lexLt u v = true →
      lexLt (u ++ w) (v ++ w) = true
  | [], [], _, h => by simp [lexLt] at h
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | a :: as, b :: bs, hlen, h => by
      cases a <;> cases b <;> simp [lexLt] at h ⊢
      · exact lexLt_append_right w (Nat.succ.inj hlen) h
      · exact lexLt_append_right w (Nat.succ.inj hlen) h

private theorem lexLt_append_left :
    ∀ (w : List Bool) {u v : List Bool}, lexLt u v = true →
      lexLt (w ++ u) (w ++ v) = true
  | [], _, _, h => h
  | c :: cs, _, _, h => by
      simp [lexLt]
      exact lexLt_append_left cs h

private def slLt (u v : List Bool) : Prop :=
  u.length < v.length ∨ (u.length = v.length ∧ lexLt u v = true)

private def slLe (u v : List Bool) : Prop :=
  u = v ∨ slLt u v

private theorem slLt_irrefl (u : List Bool) : ¬ slLt u u := by
  rintro (h | ⟨_, h⟩)
  · exact Nat.lt_irrefl _ h
  · rw [lexLt_irrefl] at h; cases h

private theorem slLt_trans {u v w : List Bool} (h1 : slLt u v) (h2 : slLt v w) : slLt u w := by
  rcases h1 with h1 | ⟨hl1, h1⟩ <;> rcases h2 with h2 | ⟨hl2, h2⟩
  · exact Or.inl (Nat.lt_trans h1 h2)
  · exact Or.inl (hl2 ▸ h1)
  · exact Or.inl (hl1.symm ▸ h2)
  · exact Or.inr ⟨hl1.trans hl2, lexLt_trans h1 h2⟩

private theorem slLt_total (u v : List Bool) : u = v ∨ slLt u v ∨ slLt v u := by
  rcases lt_trichotomy u.length v.length with h | h | h
  · exact Or.inr (Or.inl (Or.inl h))
  · by_cases heq : u = v
    · exact Or.inl heq
    · rcases lexLt_total h heq with hlt | hlt
      · exact Or.inr (Or.inl (Or.inr ⟨h, hlt⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h.symm, hlt⟩))
  · exact Or.inr (Or.inr (Or.inl h))

private theorem slLe_of_not_slLt {u v : List Bool} (h : ¬ slLt v u) : slLe u v := by
  rcases slLt_total u v with rfl | hlt | hgt
  · exact Or.inl rfl
  · exact Or.inr hlt
  · exact absurd hgt h

private theorem slLe_trans {u v w : List Bool} (h1 : slLe u v) (h2 : slLe v w) : slLe u w := by
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (slLt_trans h1 h2)

private theorem slLt_append_right (w : List Bool) {u v : List Bool} (h : slLt u v) :
    slLt (u ++ w) (v ++ w) := by
  rcases h with h | ⟨hl, h⟩
  · exact Or.inl (by simp [List.length_append]; omega)
  · exact Or.inr ⟨by simp [List.length_append, hl], lexLt_append_right w hl h⟩

private theorem slLt_append_left (w : List Bool) {u v : List Bool} (h : slLt u v) :
    slLt (w ++ u) (w ++ v) := by
  rcases h with h | ⟨hl, h⟩
  · exact Or.inl (by simp [List.length_append]; omega)
  · exact Or.inr ⟨by simp [List.length_append, hl], lexLt_append_left w h⟩

private theorem slLt_append_of_lt_le {u₁ v₁ u₂ v₂ : List Bool}
    (h1 : slLt u₁ v₁) (h2 : slLe u₂ v₂) : slLt (u₁ ++ u₂) (v₁ ++ v₂) := by
  rcases h2 with rfl | h2
  · exact slLt_append_right u₂ h1
  · exact slLt_trans (slLt_append_right u₂ h1) (slLt_append_left v₁ h2)

private theorem slLe_append {u₁ v₁ u₂ v₂ : List Bool}
    (h1 : slLe u₁ v₁) (h2 : slLe u₂ v₂) : slLe (u₁ ++ u₂) (v₁ ++ v₂) := by
  rcases h1 with rfl | h1
  · rcases h2 with rfl | h2
    · exact Or.inl rfl
    · exact Or.inr (slLt_append_left u₁ h2)
  · exact Or.inr (slLt_append_of_lt_le h1 h2)

private theorem exists_slMax (s : Finset (FreeMonoid Bool)) (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ w ∈ s, slLe w.toList m.toList := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
      by_cases hse : s.Nonempty
      · rcases ih hse with ⟨m, hm, hmax⟩
        rcases slLt_total a.toList m.toList with heq | hlt | hgt
        · refine ⟨m, Finset.mem_insert_of_mem hm, ?_⟩
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hws
          · exact Or.inl heq
          · exact hmax w hws
        · refine ⟨m, Finset.mem_insert_of_mem hm, ?_⟩
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hws
          · exact Or.inr hlt
          · exact hmax w hws
        · refine ⟨a, Finset.mem_insert_self a s, ?_⟩
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hws
          · exact Or.inl rfl
          · exact slLe_trans (hmax w hws) (Or.inr hgt)
      · rw [Finset.not_nonempty_iff_eq_empty] at hse
        subst hse
        refine ⟨a, Finset.mem_singleton_self a, ?_⟩
        intro w hw
        rw [Finset.mem_singleton.mp hw]
        exact Or.inl rfl

private theorem toList_pow_length (m : FreeMonoid Bool) :
    ∀ k : ℕ, (m ^ k).toList.length = k * m.toList.length
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ, FreeMonoid.toList_mul, List.length_append, toList_pow_length m k]
      ring

/-! ### Part 2: Noncommutative ring `MonoidAlgebra (ZMod p) (FreeMonoid Bool)` -/

private abbrev NCRing (p : ℕ) : Type := MonoidAlgebra (ZMod p) (FreeMonoid Bool)

private noncomputable def emb (p : ℕ) : ZMod p →+* NCRing p :=
  MonoidAlgebra.singleOneRingHom

private theorem emb_coeff_one (p : ℕ) (c : ZMod p) :
    (emb p c).coeff (1 : FreeMonoid Bool) = c := by
  simp [emb, MonoidAlgebra.singleOneRingHom_apply]

private theorem emb_injective (p : ℕ) : Function.Injective (emb p) := by
  intro a b h
  have h1 := congrArg (fun f : NCRing p => f.coeff (1 : FreeMonoid Bool)) h
  simpa [emb_coeff_one] using h1

private theorem coeff_emb_mul (p : ℕ) (c : ZMod p) (y : NCRing p) (w : FreeMonoid Bool) :
    (emb p c * y).coeff w = c * y.coeff w := by
  unfold emb
  rw [MonoidAlgebra.singleOneRingHom_apply, MonoidAlgebra.coeff_mul]
  change (Finsupp.single (1 : FreeMonoid Bool) c).sum
    (fun a r => y.coeff.sum fun b s => if a * b = w then r * s else 0) = c * y.coeff w
  rw [Finsupp.sum_single_index (by simp)]
  simp only [one_mul]
  rw [Finsupp.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.mp h, mul_zero]

private theorem coeff_finset_sum {p : ℕ} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → NCRing p) (w : FreeMonoid Bool) :
    (∑ i ∈ s, f i).coeff w = ∑ i ∈ s, (f i).coeff w := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih]

private theorem pow_coeff_gt_and_eq {p : ℕ} (x : NCRing p) (m : FreeMonoid Bool)
    (hmax : ∀ w ∈ x.coeff.support, slLe w.toList m.toList) :
    ∀ k : ℕ,
      (∀ w : FreeMonoid Bool, slLt (m ^ k).toList w.toList → (x ^ k).coeff w = 0) ∧
      (x ^ k).coeff (m ^ k) = (x.coeff m) ^ k
  | 0 => by
      have h1 : (1 : NCRing p) = MonoidAlgebra.single 1 1 := by
        simpa [emb, MonoidAlgebra.singleOneRingHom_apply] using (map_one (emb p)).symm
      constructor
      · intro w hlt
        have hne : (1 : FreeMonoid Bool) ≠ w := by
          intro heq
          subst heq
          exact slLt_irrefl _ hlt
        rw [pow_zero, h1]
        simp [hne]
      · rw [pow_zero, pow_zero, pow_zero, h1]
        simp
  | k + 1 => by
      rcases pow_coeff_gt_and_eq x m hmax k with ⟨ih_gt, ih_eq⟩
      have hxk_le : ∀ a ∈ (x ^ k).coeff.support, slLe a.toList (m ^ k).toList := fun a ha =>
        slLe_of_not_slLt (fun hlt => (Finsupp.mem_support_iff.mp ha) (ih_gt a hlt))
      constructor
      · intro w hlt
        rw [pow_succ, MonoidAlgebra.coeff_mul, Finsupp.sum, Finset.sum_eq_zero]
        intro a ha
        rw [Finsupp.sum, Finset.sum_eq_zero]
        intro b hb
        have hle : slLe (a * b).toList (m ^ (k + 1)).toList := by
          rw [pow_succ, FreeMonoid.toList_mul, FreeMonoid.toList_mul]
          exact slLe_append (hxk_le a ha) (hmax b hb)
        have hne : a * b ≠ w := by
          intro heq
          subst heq
          rcases hle with hle | hle
          · rw [hle] at hlt
            exact slLt_irrefl _ hlt
          · exact slLt_irrefl _ (slLt_trans hle hlt)
        simp [hne]
      · rw [pow_succ, MonoidAlgebra.coeff_mul, pow_succ, Finsupp.sum]
        have hinner : ∀ a ∈ (x ^ k).coeff.support,
            (x.coeff.sum fun b y => if a * b = m ^ k * m then (x ^ k).coeff a * y else 0) =
              if a = m ^ k then (x ^ k).coeff (m ^ k) * x.coeff m else 0 := by
          intro a ha
          rw [Finsupp.sum]
          by_cases ham : a = m ^ k
          · subst ham
            by_cases hm : m ∈ x.coeff.support
            · rw [if_pos rfl, Finset.sum_eq_single_of_mem m hm]
              · simp
              · intro b hb hbm
                have hblt : slLt b.toList m.toList := by
                  rcases hmax b hb with heq | hlt
                  · exact absurd (FreeMonoid.toList.injective heq) hbm
                  · exact hlt
                have hlt : slLt (m ^ k * b).toList (m ^ k * m).toList := by
                  rw [FreeMonoid.toList_mul, FreeMonoid.toList_mul]
                  exact slLt_append_left (m ^ k).toList hblt
                have hne : m ^ k * b ≠ m ^ k * m := fun h => slLt_irrefl _ (h ▸ hlt)
                simp [hne]
            · rw [if_pos rfl, Finsupp.notMem_support_iff.mp hm, mul_zero]
              apply Finset.sum_eq_zero
              intro b hb
              have hbm : b ≠ m := fun h => hm (h ▸ hb)
              have hblt : slLt b.toList m.toList := by
                rcases hmax b hb with heq | hlt
                · exact absurd (FreeMonoid.toList.injective heq) hbm
                · exact hlt
              have hlt : slLt (m ^ k * b).toList (m ^ k * m).toList := by
                rw [FreeMonoid.toList_mul, FreeMonoid.toList_mul]
                exact slLt_append_left (m ^ k).toList hblt
              have hne : m ^ k * b ≠ m ^ k * m := fun h => slLt_irrefl _ (h ▸ hlt)
              simp [hne]
          · rw [if_neg ham]
            apply Finset.sum_eq_zero
            intro b hb
            have halt : slLt a.toList (m ^ k).toList := by
              rcases hxk_le a ha with heq | hlt
              · exact absurd (FreeMonoid.toList.injective heq) ham
              · exact hlt
            have hlt : slLt (a * b).toList (m ^ k * m).toList := by
              rw [FreeMonoid.toList_mul, FreeMonoid.toList_mul]
              exact slLt_append_of_lt_le halt (hmax b hb)
            have hne : a * b ≠ m ^ k * m := fun h => slLt_irrefl _ (h ▸ hlt)
            simp [hne]
        rw [Finset.sum_congr rfl hinner]
        by_cases hmk : m ^ k ∈ (x ^ k).coeff.support
        · rw [Finset.sum_eq_single_of_mem (m ^ k) hmk]
          · simp [ih_eq, pow_succ]
          · intro a _ hne
            simp [hne]
        · rw [Finset.sum_eq_zero (fun a ha => by
            have hne : a ≠ m ^ k := fun h => hmk (h ▸ ha)
            simp [hne])]
          have h0 : (x ^ k).coeff (m ^ k) = 0 := Finsupp.notMem_support_iff.mp hmk
          rw [ih_eq] at h0
          rw [pow_succ, h0, zero_mul]

private theorem transcendental_of_not_mem_range {p : ℕ} [Fact (Nat.Prime p)]
    (x : NCRing p) (hx : x ∉ Set.range (emb p))
    (g : Polynomial (ZMod p)) (hg : g ≠ 0) :
    g.eval₂ (emb p) x ≠ 0 := by
  have hex : ∃ w ∈ x.coeff.support, w ≠ (1 : FreeMonoid Bool) := by
    by_contra hall
    push Not at hall
    apply hx
    refine ⟨x.coeff 1, ?_⟩
    ext w
    by_cases hw : w = 1
    · subst hw; exact emb_coeff_one p (x.coeff 1)
    · have hnotin : w ∉ x.coeff.support := fun hmem => hw (hall w hmem)
      rw [Finsupp.notMem_support_iff.mp hnotin]
      simp [emb, MonoidAlgebra.singleOneRingHom_apply, Ne.symm hw]
  rcases hex with ⟨w₀, hw₀, hw₀_ne⟩
  rcases exists_slMax x.coeff.support ⟨w₀, hw₀⟩ with ⟨m, hm, hmax⟩
  have hm_pos : 0 < m.toList.length := by
    have hw₀_pos : 0 < w₀.toList.length := by
      cases h : w₀.toList with
      | nil => exact absurd (FreeMonoid.toList.injective (by simp [h])) hw₀_ne
      | cons _ _ => simp
    rcases hmax w₀ hw₀ with heq | hlt
    · rw [← heq]; exact hw₀_pos
    · rcases hlt with hlt | ⟨heq, _⟩
      · omega
      · omega
  set d := g.natDegree
  have hd_mem : d ∈ g.support := Polynomial.natDegree_mem_support_of_nonzero hg
  have heval_apply :
      (g.eval₂ (emb p) x).coeff (m ^ d) = ∑ k ∈ g.support, g.coeff k * (x ^ k).coeff (m ^ d) := by
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum, coeff_finset_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact coeff_emb_mul p (g.coeff k) (x ^ k) (m ^ d)
  have hcoeff_ne : (g.eval₂ (emb p) x).coeff (m ^ d) ≠ 0 := by
    rw [heval_apply]
    rw [Finset.sum_eq_single_of_mem d hd_mem]
    · rw [(pow_coeff_gt_and_eq x m hmax d).2]
      have hcd : g.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg
      have hxm : x.coeff m ≠ 0 := Finsupp.mem_support_iff.mp hm
      exact mul_ne_zero hcd (pow_ne_zero d hxm)
    · intro k hk hkd
      have hkle : k ≤ d := Polynomial.le_natDegree_of_mem_supp k hk
      have hklt : k < d := lt_of_le_of_ne hkle hkd
      have hsl : slLt (m ^ k).toList (m ^ d).toList := by
        left
        rw [toList_pow_length, toList_pow_length]
        exact Nat.mul_lt_mul_of_pos_right hklt hm_pos
      rw [(pow_coeff_gt_and_eq x m hmax k).1 (m ^ d) hsl, mul_zero]
  intro hzero
  rw [hzero] at hcoeff_ne
  exact hcoeff_ne (by simp)

private theorem ncRing_noncomm (p : ℕ) [Fact (Nat.Prime p)] :
    ∃ a b : NCRing p, a * b ≠ b * a := by
  refine ⟨MonoidAlgebra.single (FreeMonoid.of false) 1,
          MonoidAlgebra.single (FreeMonoid.of true) 1, ?_⟩
  intro h
  have h1 := congrArg (fun f : NCRing p => f.coeff (FreeMonoid.of false * FreeMonoid.of true)) h
  have hne : FreeMonoid.of true * FreeMonoid.of false ≠ FreeMonoid.of false * FreeMonoid.of true := by
    intro heq
    have hlist := congrArg FreeMonoid.toList heq
    simp at hlist
  simp [MonoidAlgebra.single_mul_single, hne] at h1

/-! ### Part 3: Formulas, numerals, and elementary equivalence on finite polynomial sets -/

private noncomputable def isNumeralBelow : ℕ → Formula
  | 0 => .falsum
  | k + 1 =>
      .implies (.implies (.vanishes (Polynomial.X - Polynomial.C (k : ℤ))) .falsum)
        (isNumeralBelow k)

private noncomputable def allNumeral (m : ℕ) : Sentence :=
  ⟨.forallX (isNumeralBelow m), trivial⟩

private theorem isNumeralBelow_holds {R : Type} [Ring R] :
    ∀ (m : ℕ) (x : R), (isNumeralBelow m).Holds x ↔ ∃ k : ℕ, k < m ∧ x = (k : R)
  | 0, x => by simp [isNumeralBelow, Formula.Holds]
  | k + 1, x => by
      simp only [isNumeralBelow, Formula.Holds, isNumeralBelow_holds k x]
      have heval :
          (Polynomial.X - Polynomial.C (k : ℤ)).eval₂ (Int.castRingHom R) x = 0 ↔ x = (k : R) := by
        simp [Polynomial.eval₂_sub, Polynomial.eval₂_X, sub_eq_zero]
      rw [heval]
      constructor
      · intro h
        by_cases hx : x = (k : R)
        · exact ⟨k, Nat.lt_succ_self k, hx⟩
        · rcases h hx with ⟨j, hj, rfl⟩
          exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩ hne
        have hjk : j ≠ k := fun h => hne (by subst h; rfl)
        exact ⟨j, by omega, rfl⟩

private theorem allNumeral_forcesCommutativity (m : ℕ) :
    ForcesCommutativity (allNumeral m) := by
  intro R _ h x y
  rcases (isNumeralBelow_holds m x).mp (h x) with ⟨i, _, rfl⟩
  rcases (isNumeralBelow_holds m y).mp (h y) with ⟨j, _, rfl⟩
  rw [← Nat.cast_mul, mul_comm, Nat.cast_mul]

private theorem allNumeral_holds_zmod (p : ℕ) [NeZero p] :
    (allNumeral p).val.Holds (0 : ZMod p) := by
  intro x
  rw [isNumeralBelow_holds]
  exact ⟨x.val, ZMod.val_lt x, (ZMod.natCast_zmod_val x).symm⟩

private def polys : Formula → Finset (Polynomial ℤ)
  | .falsum => ∅
  | .vanishes f => {f}
  | .implies l r => polys l ∪ polys r
  | .forallX b => polys b

private def AgreeOn {R S : Type} [Ring R] [Ring S] (P : Finset (Polynomial ℤ)) (x : R) (y : S) :
    Prop :=
  ∀ f ∈ P, f.eval₂ (Int.castRingHom R) x = 0 ↔ f.eval₂ (Int.castRingHom S) y = 0

private theorem holds_iff_of_agreeOn {R S : Type} [Ring R] [Ring S]
    (P : Finset (Polynomial ℤ))
    (hforth : ∀ x : R, ∃ y : S, AgreeOn P x y)
    (hback : ∀ y : S, ∃ x : R, AgreeOn P x y) :
    ∀ (φ : Formula), polys φ ⊆ P → ∀ (x : R) (y : S), AgreeOn P x y →
      (φ.Holds x ↔ φ.Holds y)
  | .falsum, _, _, _, _ => Iff.rfl
  | .vanishes f, hsub, x, y, hxy =>
      hxy f (hsub (by simp [polys]))
  | .implies l r, hsub, x, y, hxy => by
      have hl : polys l ⊆ P := Finset.Subset.trans Finset.subset_union_left hsub
      have hr : polys r ⊆ P := Finset.Subset.trans Finset.subset_union_right hsub
      simp only [Formula.Holds]
      rw [holds_iff_of_agreeOn P hforth hback l hl x y hxy,
          holds_iff_of_agreeOn P hforth hback r hr x y hxy]
  | .forallX b, hsub, _, _, _ => by
      simp only [Formula.Holds]
      constructor
      · intro hx y'
        rcases hback y' with ⟨x', hxy'⟩
        exact (holds_iff_of_agreeOn P hforth hback b hsub x' y' hxy').mp (hx x')
      · intro hy x'
        rcases hforth x' with ⟨y', hxy'⟩
        exact (holds_iff_of_agreeOn P hforth hback b hsub x' y' hxy').mpr (hy y')

private theorem emb_comp_intCast (p : ℕ) :
    (emb p).comp (Int.castRingHom (ZMod p)) = Int.castRingHom (NCRing p) := by
  ext
  simp

private theorem agreeOn_emb {p : ℕ} (P : Finset (Polynomial ℤ)) (y : ZMod p) :
    AgreeOn P (emb p y) y := by
  intro f _
  have hhom :
      f.eval₂ (Int.castRingHom (NCRing p)) (emb p y) =
        emb p (f.eval₂ (Int.castRingHom (ZMod p)) y) := by
    rw [Polynomial.hom_eval₂, emb_comp_intCast]
  rw [hhom]
  exact ⟨fun h => emb_injective p (by simpa using h), fun h => by simp [h]⟩

private theorem exists_generic_zmod (P : Finset (Polynomial ℤ)) (p : ℕ) [Fact (Nat.Prime p)]
    (hp : ∑ f ∈ P, f.natDegree < p) :
    ∃ y : ZMod p, ∀ f ∈ P,
      f.eval₂ (Int.castRingHom (ZMod p)) y = 0 ↔ f.map (Int.castRingHom (ZMod p)) = 0 := by
  let bad : Finset (ZMod p) :=
    P.biUnion fun f =>
      if f.map (Int.castRingHom (ZMod p)) = 0 then ∅
      else (f.map (Int.castRingHom (ZMod p))).roots.toFinset
  have hcard : bad.card < (Finset.univ : Finset (ZMod p)).card := by
    calc bad.card
        ≤ ∑ f ∈ P,
            (if f.map (Int.castRingHom (ZMod p)) = 0 then (∅ : Finset (ZMod p))
             else (f.map (Int.castRingHom (ZMod p))).roots.toFinset).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ f ∈ P, f.natDegree := by
          refine Finset.sum_le_sum fun f _ => ?_
          split_ifs with h0
          · simp
          · calc (f.map (Int.castRingHom (ZMod p))).roots.toFinset.card
                ≤ (f.map (Int.castRingHom (ZMod p))).roots.card := Multiset.toFinset_card_le _
              _ ≤ (f.map (Int.castRingHom (ZMod p))).natDegree := Polynomial.card_roots' _
              _ ≤ f.natDegree := Polynomial.natDegree_map_le
      _ < p := hp
      _ = Fintype.card (ZMod p) := (ZMod.card p).symm
      _ = (Finset.univ : Finset (ZMod p)).card := rfl
  have hex : ∃ y : ZMod p, y ∉ bad := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (ZMod p)) ⊆ bad := fun y _ => hall y
    exact absurd (Finset.card_le_card hsub) (not_le_of_gt hcard)
  rcases hex with ⟨y, hy⟩
  refine ⟨y, fun f hf => ?_⟩
  rw [← Polynomial.eval_map]
  set fp := f.map (Int.castRingHom (ZMod p))
  constructor
  · intro heval
    by_contra hfp
    apply hy
    rw [Finset.mem_biUnion]
    refine ⟨f, hf, ?_⟩
    rw [if_neg hfp, Multiset.mem_toFinset, Polynomial.mem_roots hfp]
    exact heval
  · intro hfp
    simp [hfp]

end MO499500Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499500.main) := by
  rintro ⟨φ, hcomm, hmax⟩
  set P := MO499500Disproof.polys φ.val
  rcases Nat.exists_infinite_primes (∑ f ∈ P, f.natDegree + 1) with ⟨p, hp_ge, hp_prime⟩
  have : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have hp_gt : ∑ f ∈ P, f.natDegree < p := by omega
  have hφ_zmod : φ.val.Holds (0 : ZMod p) :=
    hmax (MO499500Disproof.allNumeral p)
      (MO499500Disproof.allNumeral_forcesCommutativity p)
      (ZMod p)
      (MO499500Disproof.allNumeral_holds_zmod p)
  rcases MO499500Disproof.exists_generic_zmod P p hp_gt with ⟨y₀, hy₀⟩
  have hforth : ∀ x : MO499500Disproof.NCRing p,
      ∃ y : ZMod p, MO499500Disproof.AgreeOn P x y := by
    intro x
    by_cases hx : x ∈ Set.range (MO499500Disproof.emb p)
    · rcases hx with ⟨c, rfl⟩
      exact ⟨c, MO499500Disproof.agreeOn_emb P c⟩
    · refine ⟨y₀, fun f hf => ?_⟩
      rw [hy₀ f hf]
      have heval :
          f.eval₂ (Int.castRingHom (MO499500Disproof.NCRing p)) x =
            (f.map (Int.castRingHom (ZMod p))).eval₂ (MO499500Disproof.emb p) x := by
        rw [Polynomial.eval₂_map, MO499500Disproof.emb_comp_intCast]
      rw [heval]
      constructor
      · intro h0
        by_contra hne
        exact MO499500Disproof.transcendental_of_not_mem_range x hx _ hne h0
      · intro h0
        simp [h0]
  have hback : ∀ y : ZMod p,
      ∃ x : MO499500Disproof.NCRing p, MO499500Disproof.AgreeOn P x y :=
    fun y => ⟨MO499500Disproof.emb p y, MO499500Disproof.agreeOn_emb P y⟩
  have h0 : MO499500Disproof.AgreeOn P (0 : MO499500Disproof.NCRing p) (0 : ZMod p) := by
    have h := MO499500Disproof.agreeOn_emb (p := p) P 0
    simpa [map_zero] using h
  have hφ_nc : φ.val.Holds (0 : MO499500Disproof.NCRing p) :=
    (MO499500Disproof.holds_iff_of_agreeOn P hforth hback φ.val (Finset.Subset.refl P) 0 0 h0).mpr
      hφ_zmod
  rcases MO499500Disproof.ncRing_noncomm p with ⟨a, b, hab⟩
  exact hab (hcomm (MO499500Disproof.NCRing p) hφ_nc a b)
