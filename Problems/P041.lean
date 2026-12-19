import Mathlib.Data.Finset.Powerset
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

/-!
# P041: Mynhardt–Roux, *Irredundance Graphs*, §6 Problem 5

"Determine other graphs `G` such that `G(IR) = G`, or show that complete graphs are the only
graphs with this property."

This file formalises the **partial** result of `problems/P041/proof.md`: among finite abelian
Cayley graphs (every circulant included, with no connectedness or order restriction), the only
graphs isomorphic to their IR-graph are the complete graphs. The question for arbitrary finite
graphs is left open and is *not* stated here.
-/

namespace P041

variable {V : Type*} [Finite V] (G : SimpleGraph V)

/-- `D` is irredundant: every `v ∈ D` has a private neighbour `w`, i.e. `N[w] ∩ D = {v}`,
where `N[w] = insert w (G.neighborSet w)` is the closed neighbourhood. -/
def Irredundant (D : Set V) : Prop :=
  ∀ v ∈ D, ∃ w : V, (insert w (G.neighborSet w)) ∩ D = {v}

/-- An IR-set: an irredundant set of maximum cardinality (not merely inclusion-maximal). -/
def IsIRSet (D : Set V) : Prop :=
  Irredundant G D ∧ ∀ E : Set V, Irredundant G E → E.ncard ≤ D.ncard

/-- The IR-graph `G(IR)`: one vertex per IR-set; `D, D'` adjacent exactly when
`D \ D' = {u}`, `D' \ D = {v}` and `u v` is an edge of `G`. -/
def irGraph : SimpleGraph {D : Set V // IsIRSet G D} where
  Adj D E := ∃ u v, D.val \ E.val = {u} ∧ E.val \ D.val = {v} ∧ G.Adj u v
  symm := ⟨fun _ _ ⟨u, v, h1, h2, h3⟩ => ⟨v, u, h2, h1, h3.symm⟩⟩
  loopless := ⟨fun D ⟨u, _, h1, _, _⟩ => by
    rw [Set.sdiff_self] at h1
    exact (Set.singleton_nonempty u).ne_empty h1.symm⟩

/-- `G` is a fixed point of the IR-graph operator: `G ≅ G(IR)` (equality up to isomorphism). -/
def FixedPoint : Prop := Nonempty (G ≃g irGraph G)

/-- Under the hypotheses of the partial theorem, Mathlib's undirected Cayley graph
has the difference criterion used in the proof. -/
lemma cayley_adj_iff {A : Type*} [AddCommGroup A] (S : Set A)
    (h0 : 0 ∉ S) (hs : ∀ a : A, a ∈ S ↔ -a ∈ S) (x y : A) :
    (SimpleGraph.addCayley S).Adj x y ↔ y - x ∈ S := by
  rw [SimpleGraph.addCayley_adj, add_comm (-x), add_comm (-y), ← sub_eq_add_neg, ← sub_eq_add_neg]
  rw [hs (x - y), neg_sub]
  exact ⟨fun h => h.2.elim id id, fun h => ⟨by rintro rfl; simp [h0] at h, Or.inl h⟩⟩


/-! ## Translation and the Cayley form of the definitions -/

section Basic

variable {A : Type*} [AddCommGroup A]

/-- `sh a X = X + a`. -/
def sh (a : A) (X : Set A) : Set A := {x | x - a ∈ X}

@[simp] lemma mem_sh {a x : A} {X : Set A} : x ∈ sh a X ↔ x - a ∈ X := Iff.rfl

lemma sh_sh (a b : A) (X : Set A) : sh a (sh b X) = sh (a + b) X := by
  ext x; simp [sub_sub]

@[simp] lemma sh_zero (X : Set A) : sh 0 X = X := by ext; simp

lemma sh_inter (a : A) (X Y : Set A) : sh a (X ∩ Y) = sh a X ∩ sh a Y := rfl

lemma sh_diff (a : A) (X Y : Set A) : sh a (X \ Y) = sh a X \ sh a Y := rfl

lemma sh_singleton (a u : A) : sh a {u} = {u + a} := by
  ext x; simp [sub_eq_iff_eq_add]

lemma sh_neg_sh (a : A) (X : Set A) : sh (-a) (sh a X) = X := by
  rw [sh_sh, neg_add_cancel, sh_zero]

lemma sh_injective (a : A) : Function.Injective (sh a : Set A → Set A) := by
  intro X Y h
  have := congrArg (sh (-a)) h
  rwa [sh_neg_sh, sh_neg_sh] at this

lemma sh_eq_image (a : A) (X : Set A) : sh a X = (· + a) '' X := by
  ext x
  simp only [mem_sh, Set.mem_image]
  constructor
  · intro h; exact ⟨x - a, h, sub_add_cancel x a⟩
  · rintro ⟨y, hy, rfl⟩; simpa using hy

lemma ncard_sh [Finite A] (a : A) (X : Set A) : (sh a X).ncard = X.ncard := by
  rw [sh_eq_image]; exact Set.ncard_image_of_injective _ (add_left_injective a)

variable {S : Set A}

/-- irredundance in the Cayley graph, with closed neighbourhoods `sh w (insert 0 S)`. -/
def Irr (S : Set A) (D : Set A) : Prop := ∀ v ∈ D, ∃ w, sh w (insert 0 S) ∩ D = {v}

/-- IR-set in the Cayley graph. -/
def IR (S : Set A) (D : Set A) : Prop := Irr S D ∧ ∀ E, Irr S E → E.ncard ≤ D.ncard

/-- a slide `X → Y`. -/
def Slide (S : Set A) (X Y : Set A) : Prop :=
  ∃ u v, X \ Y = {u} ∧ Y \ X = {v} ∧ v - u ∈ S

lemma closed_nbhd (h0 : (0 : A) ∉ S) (hs : ∀ a : A, a ∈ S ↔ -a ∈ S) (w : A) :
    insert w ((SimpleGraph.addCayley S).neighborSet w) = sh w (insert 0 S) := by
  ext x
  simp [SimpleGraph.mem_neighborSet, cayley_adj_iff S h0 hs, sub_eq_zero]

lemma irr_iff (h0 : (0 : A) ∉ S) (hs : ∀ a : A, a ∈ S ↔ -a ∈ S) (D : Set A) :
    Irredundant (SimpleGraph.addCayley S) D ↔ Irr S D := by
  simp only [Irredundant, Irr, closed_nbhd h0 hs]

lemma isIR_iff (h0 : (0 : A) ∉ S) (hs : ∀ a : A, a ∈ S ↔ -a ∈ S) (D : Set A) :
    IsIRSet (SimpleGraph.addCayley S) D ↔ IR S D := by
  simp only [IsIRSet, IR, irr_iff h0 hs]

lemma irAdj_iff (h0 : (0 : A) ∉ S) (hs : ∀ a : A, a ∈ S ↔ -a ∈ S) [Finite A]
    (X Y : {D : Set A // IsIRSet (SimpleGraph.addCayley S) D}) :
    (irGraph (SimpleGraph.addCayley S)).Adj X Y ↔ Slide S X.1 Y.1 := by
  simp only [irGraph, Slide, cayley_adj_iff S h0 hs]

lemma irr_sh {D : Set A} (h : Irr S D) (a : A) : Irr S (sh a D) := by
  intro v hv
  obtain ⟨w, hw⟩ := h (v - a) hv
  refine ⟨w + a, ?_⟩
  rw [show sh (w + a) (insert 0 S) = sh a (sh w (insert 0 S)) by rw [sh_sh, add_comm],
    ← sh_inter, hw, sh_singleton, sub_add_cancel]

lemma irr_subset {D E : Set A} (h : Irr S D) (hE : E ⊆ D) : Irr S E := by
  intro v hv
  obtain ⟨w, hw⟩ := h v (hE hv)
  refine ⟨w, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    have : x ∈ sh w (insert 0 S) ∩ D := ⟨hx.1, hE hx.2⟩
    rwa [hw] at this
  · rintro x rfl
    have : x ∈ sh w (insert 0 S) ∩ D := by rw [hw]; rfl
    exact ⟨this.1, hv⟩

lemma IR_sh [Finite A] {D : Set A} (h : IR S D) (a : A) : IR S (sh a D) :=
  ⟨irr_sh h.1 a, fun E hE => by rw [ncard_sh]; exact h.2 E hE⟩

lemma slide_sh {X Y : Set A} (h : Slide S X Y) (a : A) : Slide S (sh a X) (sh a Y) := by
  obtain ⟨u, v, h1, h2, h3⟩ := h
  refine ⟨u + a, v + a, ?_, ?_, ?_⟩
  · rw [← sh_diff, h1, sh_singleton]
  · rw [← sh_diff, h2, sh_singleton]
  · simpa using h3

lemma slide_symm (h0 : (0 : A) ∉ S) (hs : ∀ a : A, a ∈ S ↔ -a ∈ S) {X Y : Set A}
    (h : Slide S X Y) : Slide S Y X := by
  obtain ⟨u, v, h1, h2, h3⟩ := h
  exact ⟨v, u, h2, h1, by rw [hs, neg_sub]; exact h3⟩

end Basic

/-! ## Consequences of being a fixed point, in Cayley form -/

section FP

variable {A : Type*} [AddCommGroup A] [Finite A]

/-- What we use of `G ≅ G(IR)`: equal orders, and every IR-set has `|S|` slide neighbours. -/
structure FP (S : Set A) : Prop where
  card : Nat.card {D : Set A // IR S D} = Nat.card A
  deg : ∀ X, IR S X → Nat.card {Y : Set A // IR S Y ∧ Slide S X Y} = S.ncard

lemma fp_of_fixed {S : Set A} (h0 : (0 : A) ∉ S) (hs : ∀ a : A, a ∈ S ↔ -a ∈ S)
    (e : SimpleGraph.addCayley S ≃g irGraph (SimpleGraph.addCayley S)) : FP S := by
  have eqv : {D : Set A // IsIRSet (SimpleGraph.addCayley S) D} ≃ {D : Set A // IR S D} :=
    Equiv.subtypeEquivRight (fun D => isIR_iff h0 hs D)
  refine ⟨?_, ?_⟩
  · rw [← Nat.card_congr eqv, Nat.card_congr e.toEquiv]
  · intro X hX
    let X' : {D : Set A // IsIRSet (SimpleGraph.addCayley S) D} := ⟨X, (isIR_iff h0 hs X).mpr hX⟩
    let x := e.symm X'
    -- neighbours of `X'` in the IR-graph
    have e1 : {Y : Set A // IR S Y ∧ Slide S X Y} ≃
        (irGraph (SimpleGraph.addCayley S)).neighborSet X' :=
      { toFun := fun Y => ⟨⟨Y.1, (isIR_iff h0 hs _).mpr Y.2.1⟩, (irAdj_iff h0 hs _ _).mpr Y.2.2⟩
        invFun := fun Y => ⟨Y.1.1, (isIR_iff h0 hs _).mp Y.1.2, (irAdj_iff h0 hs _ _).mp Y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have e2 : (SimpleGraph.addCayley S).neighborSet x ≃
        (irGraph (SimpleGraph.addCayley S)).neighborSet X' :=
      { toFun := fun y => ⟨e y.1, by
          have := (e.map_adj_iff (v := x) (w := y.1)).mpr y.2
          simpa [x] using this⟩
        invFun := fun Y => ⟨e.symm Y.1, by
          have := (e.symm.map_adj_iff (v := X') (w := Y.1)).mpr Y.2
          simpa [x] using this⟩
        left_inv := fun y => by simp
        right_inv := fun Y => by simp }
    have e3 : (SimpleGraph.addCayley S).neighborSet x ≃ S :=
      { toFun := fun y => ⟨y.1 - x, (cayley_adj_iff S h0 hs _ _).mp y.2⟩
        invFun := fun s => ⟨s.1 + x, (cayley_adj_iff S h0 hs _ _).mpr (by simpa using s.2)⟩
        left_inv := fun y => by simp
        right_inv := fun s => by simp }
    rw [Nat.card_congr (e1.trans (e2.symm.trans e3)), Nat.card_coe_set_eq]

end FP

/-! ## Isomorphism invariance of the fixed-point property -/

section Iso

variable {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}

lemma irr_map (φ : G ≃g H) {D : Set V} (h : Irredundant G D) : Irredundant H (φ '' D) := by
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨w, hw⟩ := h v hv
  refine ⟨φ w, ?_⟩
  have : insert (φ w) (H.neighborSet (φ w)) = φ '' (insert w (G.neighborSet w)) := by
    ext y
    obtain ⟨y, rfl⟩ := φ.surjective y
    simp only [Set.mem_insert_iff, SimpleGraph.mem_neighborSet, φ.map_adj_iff,
      φ.injective.mem_set_image, φ.injective.eq_iff]
  rw [this, ← Set.image_inter φ.injective, hw, Set.image_singleton]

lemma image_symm_image (φ : G ≃g H) (D : Set V) : φ.symm '' (φ '' D) = D := by
  rw [Set.image_image]; simp

lemma isIR_map (φ : G ≃g H) {D : Set V} (h : IsIRSet G D) : IsIRSet H (φ '' D) := by
  refine ⟨irr_map φ h.1, fun E hE => ?_⟩
  have h1 := h.2 _ (irr_map φ.symm hE)
  rw [Set.ncard_image_of_injective _ φ.injective]
  rwa [Set.ncard_image_of_injective _ φ.symm.injective] at h1

lemma image_sdiff_eq_singleton (φ : G ≃g H) (X Y : Set V) (u : V) :
    φ '' X \ φ '' Y = {φ u} ↔ X \ Y = {u} := by
  rw [← Set.image_diff φ.injective, ← Set.image_singleton]
  exact φ.injective.image_injective.eq_iff

def irMap (φ : G ≃g H) : irGraph G ≃g irGraph H :=
  { toFun := fun D => ⟨φ '' D.1, isIR_map φ D.2⟩
    invFun := fun D => ⟨φ.symm '' D.1, isIR_map φ.symm D.2⟩
    left_inv := fun D => Subtype.ext (image_symm_image φ D.1)
    right_inv := fun D => Subtype.ext (by
      have := image_symm_image φ.symm D.1
      simpa using this)
    map_rel_iff' := by
      intro D E
      change (∃ u v, φ '' D.1 \ φ '' E.1 = {u} ∧ φ '' E.1 \ φ '' D.1 = {v} ∧ H.Adj u v) ↔
        (∃ u v, D.1 \ E.1 = {u} ∧ E.1 \ D.1 = {v} ∧ G.Adj u v)
      constructor
      · rintro ⟨u, v, h1, h2, h3⟩
        obtain ⟨u, rfl⟩ := φ.surjective u
        obtain ⟨v, rfl⟩ := φ.surjective v
        exact ⟨u, v, (image_sdiff_eq_singleton φ _ _ _).mp h1,
          (image_sdiff_eq_singleton φ _ _ _).mp h2, φ.map_adj_iff.mp h3⟩
      · rintro ⟨u, v, h1, h2, h3⟩
        exact ⟨φ u, φ v, (image_sdiff_eq_singleton φ _ _ _).mpr h1,
          (image_sdiff_eq_singleton φ _ _ _).mpr h2, φ.map_adj_iff.mpr h3⟩ }

lemma fixed_of_iso (φ : G ≃g H) (h : FixedPoint G) : FixedPoint H := by
  obtain ⟨e⟩ := h
  exact ⟨(φ.symm.trans e).trans (irMap φ)⟩

end Iso

/-! ## Connectivity of Cayley graphs -/

section Conn

variable {A : Type*} [AddCommGroup A] {S : Set A}

lemma cay_reach (h0 : (0 : A) ∉ S) (hs : ∀ a : A, a ∈ S ↔ -a ∈ S) (x : A) :
    (SimpleGraph.addCayley S).Reachable 0 x ↔ x ∈ AddSubgroup.closure S := by
  have tr : ∀ a b c : A, (SimpleGraph.addCayley S).Reachable b c →
      (SimpleGraph.addCayley S).Reachable (a + b) (a + c) := by
    intro a b c h
    let f : SimpleGraph.addCayley S →g SimpleGraph.addCayley S :=
      ⟨fun y => a + y, fun {u v} huv => by
        rw [cayley_adj_iff S h0 hs] at huv ⊢
        simpa using huv⟩
    exact h.map f
  constructor
  · intro h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact zero_mem _
    | @tail y z _ hyz ih =>
      have : z - y ∈ S := (cayley_adj_iff S h0 hs _ _).mp hyz
      have := add_mem ih (AddSubgroup.subset_closure this)
      simpa using this
  · intro hx
    induction hx using AddSubgroup.closure_induction with
    | mem s hs' =>
      exact SimpleGraph.Adj.reachable ((cayley_adj_iff S h0 hs _ _).mpr (by simpa using hs'))
    | zero => rfl
    | add x y _ _ hx hy =>
      exact hx.trans (by simpa using tr x 0 y hy)
    | neg x _ hx =>
      have := tr (-x) 0 x hx
      simp only [add_zero, neg_add_cancel] at this
      exact this.symm

lemma cay_connected_iff (h0 : (0 : A) ∉ S) (hs : ∀ a : A, a ∈ S ↔ -a ∈ S) :
    (SimpleGraph.addCayley S).Connected ↔ AddSubgroup.closure S = ⊤ := by
  constructor
  · intro h
    rw [eq_top_iff]
    intro x _
    exact (cay_reach h0 hs x).mp (h.preconnected 0 x)
  · intro h
    rw [SimpleGraph.connected_iff]
    refine ⟨fun x y => ?_, ⟨0⟩⟩
    have hx := (cay_reach h0 hs x).mpr (h ▸ AddSubgroup.mem_top x)
    have hy := (cay_reach h0 hs y).mpr (h ▸ AddSubgroup.mem_top y)
    exact hx.symm.trans hy

end Conn

/-! ## Size bounds for IR-sets of a noncomplete Cayley graph -/

section Bounds

variable {A : Type*} [AddCommGroup A] [Finite A] {S : Set A}

lemma pair_irr (hs : ∀ a : A, a ∈ S ↔ -a ∈ S) {c : A} (hc : c ≠ 0) (hcS : c ∉ S) :
    Irr S ({0, c} : Set A) := by
  intro v hv
  refine ⟨v, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, mem_sh, Set.mem_insert_iff, Set.mem_singleton_iff] at hv ⊢
  rcases hv with rfl | rfl
  · simp only [sub_zero]
    constructor
    · rintro ⟨h1 | h1, rfl | rfl⟩
      · rfl
      · exact absurd h1 hc
      · rfl
      · exact absurd h1 hcS
    · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
  · constructor
    · rintro ⟨h1 | h1, rfl | rfl⟩
      · exact absurd (by simpa using h1 : v = 0) hc
      · rfl
      · exact absurd ((hs _).mpr (by simpa using h1)) hcS
      · rfl
    · rintro rfl; exact ⟨Or.inl (sub_self _), Or.inr rfl⟩

lemma two_le_ncard (hs : ∀ a : A, a ∈ S ↔ -a ∈ S) {c : A} (hc : c ≠ 0) (hcS : c ∉ S)
    {D : Set A} (hD : IR S D) : 2 ≤ D.ncard := by
  have := hD.2 _ (pair_irr hs hc hcS)
  rwa [Set.ncard_pair hc.symm] at this

lemma ncard_add_two_le (h0 : (0 : A) ∉ S) (hs : ∀ a : A, a ∈ S ↔ -a ∈ S) {s : A} (hsS : s ∈ S)
    (hn : 3 ≤ Nat.card A) {D : Set A} (hD : Irr S D) : D.ncard + 2 ≤ Nat.card A := by
  by_contra hlt
  push_neg at hlt
  have hc : Dᶜ.ncard ≤ 1 := by
    have := Set.ncard_add_ncard_compl D
    omega
  obtain ⟨z, hz⟩ : ∃ z, Dᶜ ⊆ {z} := by
    rcases Set.eq_empty_or_nonempty Dᶜ with h | ⟨z, hz⟩
    · exact ⟨0, by simp [h]⟩
    · exact ⟨z, fun y hy =>
        Set.mem_singleton_iff.mpr ((Set.ncard_le_one (Set.toFinite _)).mp hc y hy z hz)⟩
  have hs0 : s ≠ 0 := fun h => h0 (h ▸ hsS)
  obtain ⟨x, hx⟩ : ∃ x, x ∉ ({z, z - s} : Set A) := by
    by_contra h
    push_neg at h
    have : Nat.card A ≤ 2 := by
      calc Nat.card A = (Set.univ : Set A).ncard := (Set.ncard_univ A).symm
        _ ≤ ({z, z - s} : Set A).ncard := Set.ncard_le_ncard (fun x _ => h x)
        _ ≤ 2 := (Set.ncard_insert_le _ _).trans (by simp)
    omega
  have mem : ∀ y, y ≠ z → y ∈ D := fun y hy => by
    by_contra h; exact hy (hz h)
  have hxD : x ∈ D := mem x (fun h => hx (Or.inl h))
  have hxs : x + s ∈ D := mem _ (fun h => hx (Or.inr (eq_sub_of_add_eq h)))
  have claim : ∀ y y', y ∈ D → y' ∈ D → y' - y ∈ S → ∀ w,
      sh w (insert 0 S) ∩ D = {y} → w = z := by
    intro y y' hy hy' hyy' w hw
    by_contra hwz
    have h1 : w ∈ sh w (insert 0 S) ∩ D := ⟨by simp, mem w hwz⟩
    rw [hw, Set.mem_singleton_iff] at h1
    subst h1
    have h2 : y' ∈ sh w (insert 0 S) ∩ D := ⟨Or.inr hyy', hy'⟩
    rw [hw, Set.mem_singleton_iff] at h2
    subst h2
    simp [h0] at hyy'
  obtain ⟨w1, hw1⟩ := hD x hxD
  obtain ⟨w2, hw2⟩ := hD (x + s) hxs
  have e1 := claim x (x + s) hxD hxs (by simpa using hsS) w1 hw1
  have e2 := claim (x + s) x hxs hxD (by simpa using (hs s).mp hsS) w2 hw2
  subst e1 e2
  rw [hw1] at hw2
  have := Set.singleton_eq_singleton_iff.mp hw2
  exact hs0 (by simpa using this.symm)

end Bounds

/-! ## Lemma 4 -/

section L4

variable {A : Type*} [AddCommGroup A] [Finite A]

lemma loss_symm (D : Set A) (g : A) : (sh g D \ D).ncard = (D \ sh g D).ncard := by
  have a := Set.ncard_inter_add_ncard_sdiff_eq_ncard D (sh g D)
  have b := Set.ncard_inter_add_ncard_sdiff_eq_ncard (sh g D) D
  rw [Set.inter_comm, ncard_sh] at b
  omega

lemma eq_of_ncard_one {X : Set A} (h : X.ncard = 1) {x y : A} (hx : x ∈ X) (hy : y ∈ X) :
    x = y := by
  obtain ⟨a, rfl⟩ := Set.ncard_eq_one.mp h
  rw [Set.mem_singleton_iff] at hx hy
  rw [hx, hy]

lemma two_le_ncard_of {X : Set A} {x y : A} (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y) :
    2 ≤ X.ncard := by
  rw [← Set.ncard_pair hxy]
  exact Set.ncard_le_ncard (Set.insert_subset hx (Set.singleton_subset_iff.mpr hy))

lemma exists_nsmul (t y : A) (hy : y ∈ AddSubgroup.zmultiples t) :
    ∃ i < addOrderOf t, i • t = y := by
  classical
  have := (isOfFinAddOrder_of_finite t).mem_zmultiples_iff_mem_range_addOrderOf.mp hy
  simpa using this

/-- Step 1 of Lemma 4: every `t ∈ T` generates `A`. -/
lemma l4_gen (D T : Set A) (hT : AddSubgroup.closure T = ⊤) (hsym : ∀ t, t ∈ T ↔ -t ∈ T)
    (hloss : ∀ t ∈ T, (D \ sh t D).ncard = 1) (hk2 : 2 ≤ D.ncard)
    (hkn : D.ncard + 2 ≤ Nat.card A) {t : A} (ht : t ∈ T) :
    ∀ x : A, x ∈ AddSubgroup.zmultiples t := by
  by_contra hM
  push_neg at hM
  set M := AddSubgroup.zmultiples t with hMdef
  have hl := hloss t ht
  have hl' : (sh t D \ D).ncard = 1 := (loss_symm D t).trans hl
  obtain ⟨x0, hx0⟩ := Set.ncard_eq_one.mp hl
  obtain ⟨z0, hz0⟩ := Set.ncard_eq_one.mp hl'
  have hx0D : x0 ∈ D := by
    have : x0 ∈ D \ sh t D := by rw [hx0]; rfl
    exact this.1
  have hx0t : x0 - t ∉ D := by
    have : x0 ∈ D \ sh t D := by rw [hx0]; rfl
    exact this.2
  have hz0D : z0 ∉ D := by
    have : z0 ∈ sh t D \ D := by rw [hz0]; rfl
    exact this.2
  have hz0t : z0 - t ∈ D := by
    have : z0 ∈ sh t D \ D := by rw [hz0]; rfl
    exact this.1
  have P1 : ∀ x ∈ D, x ≠ x0 → x - t ∈ D := by
    intro x hx hne
    by_contra h
    have : x ∈ D \ sh t D := ⟨hx, h⟩
    rw [hx0] at this
    exact hne this
  have P3 : ∀ x ∉ D, x ≠ z0 → x - t ∉ D := by
    intro x hx hne h
    have : x ∈ sh t D \ D := ⟨h, hx⟩
    rw [hz0] at this
    exact hne this
  have ht0 : t ≠ 0 := by
    rintro rfl
    have : D \ sh 0 D = ∅ := by ext x; simp
    rw [this, Set.ncard_empty] at hl
    exact absurd hl (by norm_num)
  let C0 : A → Prop := fun x => x - x0 ∈ M
  have hC0x0 : C0 x0 := by simp [C0]
  have C0_add : ∀ x m, m ∈ M → (C0 (x + m) ↔ C0 x) := by
    intro x m hm
    simp only [C0]
    rw [show x + m - x0 = (x - x0) + m by abel]
    exact ⟨fun h => by simpa using sub_mem h hm, fun h => add_mem h hm⟩
  have htM : t ∈ M := AddSubgroup.mem_zmultiples t
  -- backwards steps off `C0` stay in `D`
  have back : ∀ x, ¬ C0 x → x ∈ D → ∀ k : ℕ, x - k • t ∈ D := by
    intro x hx hxD k
    induction k with
    | zero => simpa using hxD
    | succ k ih =>
      have hC : ¬ C0 (x - k • t) := by
        rw [sub_eq_add_neg, C0_add _ _ (neg_mem (AddSubgroup.nsmul_mem _ htM k))]; exact hx
      have := P1 _ ih (fun h => hC (h ▸ hC0x0))
      rwa [sub_sub, ← succ_nsmul] at this
  have negmul : ∀ m ∈ M, ∃ k : ℕ, m = -(k • t) := by
    intro m hm
    obtain ⟨k, -, hk⟩ := exists_nsmul t (-m) (neg_mem hm)
    exact ⟨k, by rw [hk, neg_neg]⟩
  have hz0C : C0 z0 := by
    by_contra h
    have h' : ¬ C0 (z0 - t) := by
      rw [sub_eq_add_neg, C0_add _ _ (neg_mem htM)]; exact h
    obtain ⟨k, hk⟩ := negmul t htM
    have h1 := back _ h' hz0t k
    have h2 : t + k • t = 0 := eq_neg_iff_add_eq_zero.mp hk
    rw [sub_sub, h2, sub_zero] at h1
    exact hz0D h1
  have step : ∀ x, ¬ C0 x → (x - t ∈ D ↔ x ∈ D) := by
    intro x hx
    constructor
    · intro h
      by_contra hxD
      exact P3 x hxD (fun e => hx (e ▸ hz0C)) h
    · intro h
      exact P1 x h (fun e => hx (e ▸ hC0x0))
  have coset_const : ∀ x, ¬ C0 x → ∀ m ∈ M, (x + m ∈ D ↔ x ∈ D) := by
    intro x hx m hm
    obtain ⟨k, rfl⟩ := negmul m hm
    induction k with
    | zero => simp
    | succ k ih =>
      have hC : ¬ C0 (x + -(k • t)) := by
        rw [C0_add _ _ (neg_mem (AddSubgroup.nsmul_mem _ htM k))]; exact hx
      rw [← ih (neg_mem (AddSubgroup.nsmul_mem _ htM k)), ← step _ hC]
      rw [succ_nsmul, neg_add, ← add_assoc, ← sub_eq_add_neg]
  -- a translation in `T` outside `M`
  obtain ⟨t', ht', ht'M⟩ : ∃ t' ∈ T, t' ∉ M := by
    by_contra h
    push_neg at h
    have : AddSubgroup.closure T ≤ M := (AddSubgroup.closure_le M).mpr h
    rw [hT] at this
    obtain ⟨x, hx⟩ := hM
    exact hx (this (AddSubgroup.mem_top x))
  have notC0 : ∀ g, g ∉ M → ∀ x, C0 x → ¬ C0 (x + g) := by
    intro g hg x hx hxg
    apply hg
    have := sub_mem hxg hx
    rwa [show x + g - x0 - (x - x0) = g by abel] at this
  -- membership is preserved by `g ∈ T \ M` between cosets other than `C0`
  have F : ∀ g ∈ T, g ∉ M → ∀ x, ¬ C0 x → ¬ C0 (x + g) → (x + g ∈ D ↔ x ∈ D) := by
    intro g hg hgM x hx hxg
    have l1 := hloss g hg
    have l2 : (sh g D \ D).ncard = 1 := (loss_symm D g).trans l1
    have tD : ∀ y, ¬ C0 y → (y + t ∈ D ↔ y ∈ D) := fun y hy => coset_const y hy t htM
    constructor
    · intro h
      by_contra hxD
      have e := eq_of_ncard_one l1 (x := x + g) (y := x + g + t)
        ⟨h, by simpa using hxD⟩ ⟨(tD _ hxg).mpr h, by
          simp only [mem_sh]; rw [show x + g + t - g = x + t by abel, tD _ hx]; exact hxD⟩
      exact ht0 (by simpa using e.symm)
    · intro hxD
      by_contra h
      have e := eq_of_ncard_one l2 (x := x + g) (y := x + g + t)
        ⟨by simpa using hxD, h⟩ ⟨by
          simp only [mem_sh]; rw [show x + g + t - g = x + t by abel, tD _ hx]; exact hxD,
          fun h' => h ((tD _ hxg).mp h')⟩
      exact ht0 (by simpa using e.symm)
  -- the two neighbouring cosets of `C0` along `g` agree
  have F5 : ∀ g ∈ T, g ∉ M → (x0 + g ∈ D ↔ x0 - g ∈ D) := by
    intro g hg hgM
    have l1 := hloss g hg
    have l2 : (sh g D \ D).ncard = 1 := (loss_symm D g).trans l1
    have hp : ¬ C0 (x0 + g) := notC0 g hgM x0 hC0x0
    have hm : ¬ C0 (x0 - g) := by
      rw [sub_eq_add_neg]; exact notC0 (-g) (fun h => hgM (by simpa using neg_mem h)) x0 hC0x0
    constructor
    · intro hpD
      by_contra hmD
      have e := eq_of_ncard_one l1 (x := x0) (y := x0 + g - t)
        ⟨hx0D, hmD⟩ ⟨by rw [sub_eq_add_neg, coset_const _ hp _ (neg_mem htM)]; exact hpD, by
          simp only [mem_sh]; rw [show x0 + g - t - g = x0 - t by abel]; exact hx0t⟩
      have : g - t = 0 := by rw [show g - t = (x0 + g - t) - x0 by abel, ← e, sub_self]
      exact hgM (by rw [sub_eq_zero.mp this]; exact htM)
    · intro hmD
      by_contra hpD
      have e := eq_of_ncard_one l2 (x := x0 - t) (y := x0 + g)
        ⟨by
          simp only [mem_sh]
          rw [show x0 - t - g = (x0 - g) + -t by abel, coset_const _ hm _ (neg_mem htM)]
          exact hmD, hx0t⟩ ⟨by simpa using hx0D, hpD⟩
      have : g - -t = 0 := by rw [show g - -t = (x0 + g) - (x0 - t) by abel, ← e, sub_self]
      exact hgM (by rw [sub_eq_zero.mp this]; exact neg_mem htM)
  -- the class of the neighbours of `C0` does not depend on `g`
  have F6 : ∀ g1 ∈ T, g1 ∉ M → ∀ g2 ∈ T, g2 ∉ M → x0 + g1 ∈ D → x0 + g2 ∈ D := by
    intro g1 hg1 hg1M g2 hg2 hg2M h1
    by_contra h2
    have hsum : g1 + g2 ∈ M := by
      by_contra hs
      have c1 : ¬ C0 (x0 + g1) := notC0 g1 hg1M x0 hC0x0
      have c2 : ¬ C0 (x0 + g2) := notC0 g2 hg2M x0 hC0x0
      have c12 : ¬ C0 (x0 + g1 + g2) := by rw [add_assoc]; exact notC0 _ hs x0 hC0x0
      have e1 := F g2 hg2 hg2M _ c1 c12
      have e2 := F g1 hg1 hg1M _ c2 (by rwa [add_right_comm])
      rw [add_right_comm] at e2
      exact h2 (e2.mp (e1.mpr h1))
    have hm : ¬ C0 (x0 - g2) := by
      rw [sub_eq_add_neg]
      exact notC0 (-g2) (fun h => hg2M (by simpa using neg_mem h)) x0 hC0x0
    have := coset_const _ hm _ hsum
    rw [show x0 - g2 + (g1 + g2) = x0 + g1 by abel] at this
    exact h2 ((F5 g2 hg2 hg2M).mpr (this.mp h1))
  let V : A → Prop := fun x => C0 x ∨ (x ∈ D ↔ x0 + t' ∈ D)
  have stepV : ∀ g ∈ T, ∀ x, V x → V (x + g) := by
    intro g hg x hx
    by_cases hc : C0 x
    · by_cases hgM : g ∈ M
      · exact Or.inl ((C0_add x g hgM).mpr hc)
      · by_cases hcg : C0 (x + g)
        · exact Or.inl hcg
        · right
          have e := coset_const (x0 + g) (notC0 g hgM x0 hC0x0) (x - x0) hc
          rw [show x0 + g + (x - x0) = x + g by abel] at e
          rw [e]
          exact ⟨F6 g hg hgM t' ht' ht'M, F6 t' ht' ht'M g hg hgM⟩
    · have hx' := hx.resolve_left hc
      by_cases hgM : g ∈ M
      · right
        rw [coset_const x hc g hgM]
        exact hx'
      · by_cases hcg : C0 (x + g)
        · exact Or.inl hcg
        · right
          rw [F g hg hgM x hc hcg]
          exact hx'
  let K : AddSubgroup A :=
    { carrier := {a | ∀ x, V x ↔ V (x + a)}
      add_mem' := fun {a b} ha hb x => by
        rw [ha x, hb (x + a), add_assoc]
      zero_mem' := fun x => by simp
      neg_mem' := fun {a} ha x => by
        rw [ha (x + -a)]
        simp }
  have hTK : T ⊆ K := fun g hg x =>
    ⟨stepV g hg x, fun h => by
      have := stepV (-g) ((hsym g).mp hg) _ h
      simpa using this⟩
  have hK : K = ⊤ := top_unique (hT ▸ (AddSubgroup.closure_le K).mpr hTK)
  have allV : ∀ x, V x := fun x => by
    have hx : x - x0 ∈ K := hK ▸ AddSubgroup.mem_top _
    have := (hx x0).mp (Or.inl hC0x0)
    simpa using this
  have hnegM : -t' ∉ M := fun h => ht'M (by simpa using neg_mem h)
  have hsub : ∀ x, C0 x → ¬ C0 (x - t') := fun x hx => by
    rw [sub_eq_add_neg]; exact notC0 _ hnegM x hx
  have l1 := hloss t' ht'
  have l2 := (loss_symm D t').trans l1
  by_cases hε : x0 + t' ∈ D
  · have sub : Dᶜ ⊆ sh t' D \ D := by
      intro x hx
      have hc : C0 x := by
        by_contra hc
        exact hx (((allV x).resolve_left hc).mpr hε)
      exact ⟨((allV _).resolve_left (hsub x hc)).mpr hε, hx⟩
    have h1 := Set.ncard_le_ncard sub
    have h2 := Set.ncard_add_ncard_compl D
    omega
  · have sub : D ⊆ D \ sh t' D := by
      intro x hx
      have hc : C0 x := by
        by_contra hc
        exact hε (((allV x).resolve_left hc).mp hx)
      exact ⟨hx, fun h => hε (((allV _).resolve_left (hsub x hc)).mp h)⟩
    have h1 := Set.ncard_le_ncard sub
    omega

/-- Lemma 4. -/
lemma lemma4 (D T : Set A) (hT : AddSubgroup.closure T = ⊤) (hsym : ∀ t, t ∈ T ↔ -t ∈ T)
    (hloss : ∀ t ∈ T, (D \ sh t D).ncard = 1) (hk2 : 2 ≤ D.ncard)
    (hkn : D.ncard + 2 ≤ Nat.card A) :
    ∃ t, T = {t, -t} ∧ ∀ x : A, x ∈ AddSubgroup.zmultiples t := by
  classical
  have hn4 : 4 ≤ Nat.card A := by omega
  obtain ⟨t, ht⟩ : T.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, AddSubgroup.closure_empty] at hT
    have : Nat.card A = 1 := by
      rw [← AddSubgroup.card_top (G := A), ← hT, AddSubgroup.card_bot]
    omega
  have hgen := l4_gen D T hT hsym hloss hk2 hkn ht
  set n := Nat.card A with hndef
  have hord : addOrderOf t = n := addOrderOf_eq_card_of_forall_mem_zmultiples hgen
  have hnt : n • t = 0 := hord ▸ addOrderOf_nsmul_eq_zero t
  obtain ⟨x0, hx0⟩ := Set.ncard_eq_one.mp (hloss t ht)
  have P1 : ∀ x ∈ D, x ≠ x0 → x - t ∈ D := by
    intro x hx hne
    by_contra h
    have : x ∈ D \ sh t D := ⟨hx, h⟩
    rw [hx0] at this
    exact hne this
  have inj : ∀ i j, i < n → j < n → i • t = j • t → i = j := by
    intro i j hi hj h
    have := (nsmul_eq_nsmul_iff_modEq).mp h
    rw [hord] at this
    unfold Nat.ModEq at this
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
  have repr : ∀ x : A, ∃ i < n, x = x0 + i • t := by
    intro x
    obtain ⟨i, hi, h⟩ := exists_nsmul t (x - x0) (hgen _)
    exact ⟨i, hord ▸ hi, by rw [h]; abel⟩
  have down : ∀ i, i + 1 < n → x0 + (i + 1) • t ∈ D → x0 + i • t ∈ D := by
    intro i hi h
    have hne : x0 + (i + 1) • t ≠ x0 := by
      intro e
      have : (i + 1) • t = 0 • t := by simpa using e
      exact absurd (inj _ _ hi (by omega) this) (by omega)
    have := P1 _ h hne
    rwa [succ_nsmul, ← add_assoc, add_sub_cancel_right] at this
  have downd : ∀ d i, i + d < n → x0 + (i + d) • t ∈ D → x0 + i • t ∈ D := by
    intro d
    induction d with
    | zero => intro i _ h; simpa using h
    | succ d ih =>
      intro i hi h
      exact ih i (by omega) (down (i + d) (by omega) (by rwa [← add_assoc] at h))
  have downk : ∀ i j, j ≤ i → i < n → x0 + i • t ∈ D → x0 + j • t ∈ D := by
    intro i j hji hi h
    exact downd (i - j) j (by omega) (by rwa [Nat.add_sub_cancel' hji])
  let J := (Finset.range n).filter (fun i => x0 + i • t ∈ D)
  have hDJ : D.ncard = J.card := by
    have hD : D = ((J.image (fun i => x0 + i • t) : Finset A) : Set A) := by
      rw [Finset.coe_image]
      ext x
      simp only [Set.mem_image, Finset.mem_coe, J, Finset.mem_filter, Finset.mem_range]
      constructor
      · intro hx
        obtain ⟨i, hi, rfl⟩ := repr x
        exact ⟨i, ⟨hi, hx⟩, rfl⟩
      · rintro ⟨i, ⟨-, hi⟩, rfl⟩
        exact hi
    rw [hD, Set.ncard_coe_finset, Finset.card_image_of_injOn]
    intro i hi j hj h
    exact inj i j (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).1) (add_left_cancel h)
  set k := D.ncard with hkdef
  have memk : ∀ i < n, (x0 + i • t ∈ D ↔ i < k) := by
    intro i hi
    constructor
    · intro h
      have hsub : Finset.range (i + 1) ⊆ J := by
        intro j hj
        rw [Finset.mem_range] at hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          downk i j (by omega) hi h⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_range] at this
      omega
    · intro hik
      by_contra h
      have hsub : J ⊆ Finset.range i := by
        intro j hj
        obtain ⟨hjn, hjD⟩ := Finset.mem_filter.mp hj
        rw [Finset.mem_range] at hjn ⊢
        by_contra hji
        exact h (downk j i (by omega) hjn hjD)
      have := Finset.card_le_card hsub
      rw [Finset.card_range] at this
      omega
  have bigloss : ∀ j, 2 ≤ j → j + 2 ≤ n → 2 ≤ (D \ sh (j • t) D).ncard := by
    intro j hj2 hjn
    have mem : ∀ i, k + j - n ≤ i → i < j → i < k → x0 + i • t ∈ D \ sh (j • t) D := by
      intro i h1 h2 h3
      refine ⟨(memk i (by omega)).mpr h3, ?_⟩
      simp only [mem_sh]
      have e : x0 + i • t - j • t = x0 + (i + n - j) • t := by
        have h' : (i + n - j) • t + j • t = i • t := by
          rw [← add_nsmul, show i + n - j + j = i + n by omega, add_nsmul, hnt, add_zero]
        rw [← h']
        abel
      rw [e, memk _ (by omega)]
      omega
    apply two_le_ncard_of (mem (k + j - n) le_rfl (by omega) (by omega))
      (mem (k + j - n + 1) (by omega) (by omega) (by omega))
    intro e
    have := inj _ _ (by omega) (by omega) (add_left_cancel e)
    omega
  have hTsub : ∀ g ∈ T, g = t ∨ g = -t := by
    intro g hg
    obtain ⟨j, hj, rfl⟩ := exists_nsmul t g (hgen g)
    rw [hord] at hj
    have l := hloss _ hg
    by_cases hj0 : j = 0
    · subst hj0
      have : D \ sh (0 • t) D = ∅ := by ext x; simp
      rw [this, Set.ncard_empty] at l
      exact absurd l (by norm_num)
    by_cases hj1 : j = 1
    · left; simp [hj1]
    by_cases hjn : j = n - 1
    · right
      rw [hjn]
      have : (n - 1) • t + t = 0 := by
        rw [← succ_nsmul, Nat.sub_add_cancel (by omega), hnt]
      exact eq_neg_of_add_eq_zero_left this
    · have := bigloss j (by omega) (by omega)
      omega
  refine ⟨t, ?_, hgen⟩
  ext g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · exact hTsub g
  · rintro (rfl | rfl)
    · exact ht
    · exact (hsym t).mp ht

end L4

/-! ## The main steps -/

section Steps

variable {A : Type*} [AddCommGroup A] [Finite A] {S : Set A}

/-! ### Lemmas 1–2, in the form used here

If some IR-set has trivial translation stabiliser, its `n` translates exhaust the `n` IR-sets.
Otherwise every IR-set has a slide neighbour, and the exchange argument of Lemma 1 shows all
stabilisers have order two and there are exactly two translation orbits, with stabilisers
`{0, h}` and `{0, b}`. Each IR-set then has exactly two slide neighbours, so `S = {s, s'}` with
`s = h + b`, both involutions. This makes every component a four-cycle (Lemma 2); concretely,
exchanging one point of an IR-set produces an irredundant set of the same size invariant under
`s ∉ {0, h, b}`, which contradicts the two-orbit description. -/

lemma sh_comm (a b : A) (X : Set A) : sh a (sh b X) = sh b (sh a X) := by
  rw [sh_sh, sh_sh, add_comm]

lemma stab_add {X : Set A} {a : A} (h : sh a X = X) (x : A) : x + a ∈ X ↔ x ∈ X := by
  have := Set.ext_iff.mp h (x + a)
  simp only [mem_sh, add_sub_cancel_right] at this
  exact this.symm

lemma stab_neg {X : Set A} {a : A} (h : sh a X = X) : sh (-a) X = X := by
  have := sh_neg_sh a X
  rwa [h] at this

lemma stab_sh_iff {X : Set A} (a t : A) : sh t (sh a X) = sh a X ↔ sh t X = X := by
  rw [sh_comm]; exact (sh_injective a).eq_iff

lemma mem_diff_of {X Y : Set A} {u : A} (h : X \ Y = {u}) : u ∈ X ∧ u ∉ Y := by
  have : u ∈ X \ Y := by rw [h]; rfl
  exact this

lemma eq_of_diff {X Y : Set A} {u x : A} (h : X \ Y = {u}) (hx : x ∈ X) (hy : x ∉ Y) :
    x = u := by
  have : x ∈ X \ Y := ⟨hx, hy⟩
  rwa [h] at this

lemma slide_mem {X Y : Set A} {u v : A} (h1 : X \ Y = {u}) (h2 : Y \ X = {v}) (x : A) :
    x ∈ Y ↔ (x ∈ X ∧ x ≠ u) ∨ x = v := by
  constructor
  · intro hx
    by_cases hxX : x ∈ X
    · exact Or.inl ⟨hxX, fun e => (mem_diff_of h1).2 (e ▸ hx)⟩
    · exact Or.inr (eq_of_diff h2 hx hxX)
  · rintro (⟨hxX, hxu⟩ | rfl)
    · by_contra hxY; exact hxu (eq_of_diff h1 hxX hxY)
    · exact (mem_diff_of h2).1

lemma slide_eq {X Y Y' : Set A} {u v : A} (h1 : X \ Y = {u}) (h2 : Y \ X = {v})
    (h1' : X \ Y' = {u}) (h2' : Y' \ X = {v}) : Y = Y' := by
  ext x; rw [slide_mem h1 h2, slide_mem h1' h2']

lemma add_not_mem {X Y : Set A} {u b : A} (h1 : X \ Y = {u}) (hb : sh b Y = Y) (hb0 : b ≠ 0) :
    u + b ∉ X := by
  intro hub
  have hY : u + b ∉ Y := fun h' => (mem_diff_of h1).2 ((stab_add hb u).mp h')
  have := eq_of_diff h1 hub hY
  exact hb0 (by simpa using this)

/-- The exchange step of Lemma 1. -/
lemma pair_facts {X Y : Set A} {u v h b : A} (h1 : X \ Y = {u}) (h2 : Y \ X = {v})
    (hh : sh h X = X) (hb : sh b Y = Y) (hh0 : h ≠ 0) (hb0 : b ≠ 0) : v = u + h + b := by
  have huX := (mem_diff_of h1).1
  have uh : u + h ∈ X := (stab_add hh u).mpr huX
  have uhY : u + h ∈ Y := by
    by_contra hc
    have := eq_of_diff h1 uh hc
    exact hh0 (by simpa using this)
  have uhbY : u + h + b ∈ Y := (stab_add hb _).mpr uhY
  have uhbX : u + h + b ∉ X := by
    intro hc
    rw [add_right_comm] at hc
    exact add_not_mem h1 hb hb0 ((stab_add hh _).mp hc)
  exact (eq_of_diff h2 uhbY uhbX).symm

lemma x_of {x w c : A} (h : x - w = c) : x = w + c := by subst h; abel

lemma w_of {x w c : A} (h : x - w = c) : w = x - c := by subst h; abel

/-- the translation stabiliser of a set -/
def stabG (X : Set A) : AddSubgroup A where
  carrier := {a | sh a X = X}
  zero_mem' := sh_zero X
  add_mem' := by
    intro a b (ha : sh a X = X) (hb : sh b X = X)
    change sh (a + b) X = X
    rw [← sh_sh, hb, ha]
  neg_mem' := by
    intro a (ha : sh a X = X)
    exact stab_neg ha

lemma mem_stabG {X : Set A} {a : A} : a ∈ stabG X ↔ sh a X = X := Iff.rfl

/-- Orbit counting: two orbits with stabilisers of order two exhaust `n` IR-sets. -/
lemma two_orbits {X Y : Set A} (hX : IR S X) (hY : IR S Y)
    (cX : Nat.card (stabG X) = 2) (cY : Nat.card (stabG Y) = 2)
    (hdisj : ∀ a c : A, sh a X ≠ sh c Y)
    (hcard : Nat.card {D : Set A // IR S D} = Nat.card A) :
    ∀ E, IR S E → ∃ a, E = sh a X ∨ E = sh a Y := by
  classical
  let f : (A ⧸ stabG X) ⊕ (A ⧸ stabG Y) → {D : Set A // IR S D} :=
    Sum.elim (fun q => ⟨sh q.out X, IR_sh hX _⟩) (fun q => ⟨sh q.out Y, IR_sh hY _⟩)
  have key : ∀ (Z : Set A) (q q' : A ⧸ stabG Z), sh q.out Z = sh q'.out Z → q = q' := by
    intro Z q q' h
    rw [← QuotientAddGroup.out_eq' q, ← QuotientAddGroup.out_eq' q', QuotientAddGroup.eq]
    change sh (-q.out + q'.out) Z = Z
    rw [← sh_sh, ← h, sh_neg_sh]
  have inj : Function.Injective f := by
    rintro (q | q) (q' | q') h
    · exact congrArg Sum.inl (key X q q' (congrArg Subtype.val h))
    · exact absurd (congrArg Subtype.val h) (hdisj _ _)
    · exact absurd (congrArg Subtype.val h).symm (hdisj _ _)
    · exact congrArg Sum.inr (key Y q q' (congrArg Subtype.val h))
  have eX := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (stabG X)
  have eY := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (stabG Y)
  rw [cX] at eX
  rw [cY] at eY
  have hbij := (Nat.bijective_iff_injective_and_card f).mpr ⟨inj, by
    rw [Nat.card_sum, hcard]; omega⟩
  intro E hE
  obtain ⟨q | q, hq⟩ := hbij.2 ⟨E, hE⟩
  · exact ⟨q.out, Or.inl (congrArg Subtype.val hq).symm⟩
  · exact ⟨q.out, Or.inr (congrArg Subtype.val hq).symm⟩

/-- Lemmas 1–2: a fixed point cannot have all IR-stabilisers nontrivial. -/
lemma no_free (h0 : (0 : A) ∉ S) (hs : ∀ a : A, a ∈ S ↔ -a ∈ S) (hF : FP S)
    (hS : S.Nonempty) (hnf : ∀ D, IR S D → ∃ a, sh a D = D ∧ a ≠ 0) : False := by
  classical
  have nbr : ∀ X, IR S X → ∃ Y, IR S Y ∧ Slide S X Y := by
    intro X hX
    have hpos : 0 < S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr hS
    rw [← hF.deg X hX] at hpos
    obtain ⟨⟨Y, hY⟩⟩ := (Nat.card_pos_iff.mp hpos).1
    exact ⟨Y, hY⟩
  obtain ⟨⟨X, hX⟩⟩ : Nonempty {D : Set A // IR S D} := by
    have : 0 < Nat.card {D : Set A // IR S D} := by rw [hF.card]; exact Nat.card_pos
    exact (Nat.card_pos_iff.mp this).1
  obtain ⟨Y, hY, u, v, h1, h2, huv⟩ := nbr X hX
  obtain ⟨h, hh, hh0⟩ := hnf X hX
  obtain ⟨b, hb, hb0⟩ := hnf Y hY
  have hv : v = u + h + b := pair_facts h1 h2 hh hb hh0 hb0
  have huX := (mem_diff_of h1).1
  have huY := (mem_diff_of h1).2
  have hvX := (mem_diff_of h2).2
  -- the stabilisers are `{0, h}` and `{0, b}`
  have stX : ∀ a, sh a X = X → a = 0 ∨ a = h := by
    intro a ha
    by_cases ha0 : a = 0
    · exact Or.inl ha0
    · right
      have := pair_facts h1 h2 ha hb ha0 hb0
      rw [hv] at this
      exact (add_left_cancel (add_right_cancel this)).symm
  have stY : ∀ a, sh a Y = Y → a = 0 ∨ a = b := by
    intro a ha
    by_cases ha0 : a = 0
    · exact Or.inl ha0
    · right
      have := pair_facts h1 h2 hh ha hh0 ha0
      rw [hv] at this
      exact (add_left_cancel this).symm
  have hnh : -h = h := (stX _ (stab_neg hh)).resolve_left (neg_ne_zero.mpr hh0)
  have hnb : -b = b := (stY _ (stab_neg hb)).resolve_left (neg_ne_zero.mpr hb0)
  have hhh : h + h = 0 := by nth_rewrite 1 [← hnh]; exact neg_add_cancel h
  have hhb : h ≠ b := by
    rintro rfl
    apply hvX
    rw [hv, add_assoc, hhh, add_zero]
    exact huX
  obtain ⟨s, hsdef⟩ : ∃ s, s = h + b := ⟨_, rfl⟩
  have hs_mem : s ∈ S := by
    have := huv
    rw [hv] at this
    rwa [show u + h + b - u = s by rw [hsdef]; abel] at this
  have hns : -s = s := by rw [hsdef, neg_add, hnh, hnb]
  have hss : s + s = 0 := by nth_rewrite 1 [← hns]; exact neg_add_cancel s
  have hs0 : s ≠ 0 := fun e => h0 (e ▸ hs_mem)
  have hsh : s ≠ h := by
    intro e; rw [hsdef] at e; exact hb0 (by simpa using e)
  have hsb : s ≠ b := by
    intro e; rw [hsdef] at e; exact hh0 (by simpa using e)
  -- two orbits
  have cX : Nat.card (stabG X) = 2 := by
    have e : (stabG X : Set A) = {0, h} := by
      ext a
      simp only [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff, mem_stabG]
      exact ⟨stX a, by rintro (rfl | rfl); exacts [sh_zero X, hh]⟩
    change Nat.card (↥(stabG X : Set A)) = 2
    rw [Nat.card_coe_set_eq, e, Set.ncard_pair (Ne.symm hh0)]
  have cY : Nat.card (stabG Y) = 2 := by
    have e : (stabG Y : Set A) = {0, b} := by
      ext a
      simp only [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff, mem_stabG]
      exact ⟨stY a, by rintro (rfl | rfl); exacts [sh_zero Y, hb]⟩
    change Nat.card (↥(stabG Y : Set A)) = 2
    rw [Nat.card_coe_set_eq, e, Set.ncard_pair (Ne.symm hb0)]
  have hdisj : ∀ a c : A, sh a X ≠ sh c Y := by
    intro a c e
    have h3 : sh h (sh c Y) = sh c Y := by rw [← e]; exact (stab_sh_iff a h).mpr hh
    rcases stY h ((stab_sh_iff c h).mp h3) with e' | e'
    · exact hh0 e'
    · exact hhb e'
  have every := two_orbits hX hY cX cY hdisj hF.card
  have stE : ∀ E, IR S E → ∀ t, sh t E = E → t = 0 ∨ t = h ∨ t = b := by
    intro E hE t ht
    obtain ⟨a, rfl | rfl⟩ := every E hE
    · rcases stX t ((stab_sh_iff a t).mp ht) with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
    · rcases stY t ((stab_sh_iff a t).mp ht) with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inr e)
  -- the slide neighbours of `X` are exactly `Y` and `Y + h`
  have nbX : ∀ Y' : Set A, IR S Y' → Slide S X Y' → Y' = Y ∨ Y' = sh h Y := by
    rintro Y' hY' ⟨u', v', h1', h2', -⟩
    obtain ⟨b', hb', hb'0⟩ := hnf Y' hY'
    have hu'X := (mem_diff_of h1').1
    have hv'X := (mem_diff_of h2').2
    have hbb : sh b Y' = Y' := by
      rcases stE Y' hY' b' hb' with e | e | e
      · exact absurd e hb'0
      · exfalso
        rw [e] at hb'
        have := pair_facts h1' h2' hh hb' hh0 hh0
        rw [add_assoc, hhh, add_zero] at this
        exact hv'X (this ▸ hu'X)
      · rw [← e]; exact hb'
    have hv' := pair_facts h1' h2' hh hbb hh0 hb0
    by_cases hu' : u' = u
    · rw [hu'] at h1' hv'
      left
      exact (slide_eq h1 h2 h1' (by rw [hv', ← hv] at h2'; exact h2')).symm
    · right
      have hu'Y : u' ∈ Y := by
        by_contra hc; exact hu' (eq_of_diff h1 hu'X hc)
      have e3 := eq_of_diff h2 ((stab_add hb u').mpr hu'Y) (add_not_mem h1' hbb hb0)
      rw [hv] at e3
      have e4 : u' = u + h := add_right_cancel e3
      have hv'' : v' = u + b := by rw [hv', e4, add_assoc u h h, hhh, add_zero]
      have k1 : X \ sh h Y = {u + h} := by
        conv_lhs => rw [← hh]
        rw [← sh_diff, h1, sh_singleton]
      have k2 : sh h Y \ X = {u + b} := by
        conv_lhs => rw [← hh]
        rw [← sh_diff, h2, sh_singleton, hv, add_right_comm (u + h) b h, add_assoc u h h, hhh,
          add_zero]
      rw [e4] at h1'
      rw [hv''] at h2'
      exact (slide_eq k1 k2 h1' h2').symm
  -- hence `|S| = 2`
  have degX := hF.deg X hX
  have hYne : Y ≠ sh h Y := by
    intro e
    have uhY : u + h ∈ Y := by
      by_contra hc
      have := eq_of_diff h1 ((stab_add hh u).mpr huX) hc
      exact hh0 (by simpa using this)
    rw [e] at uhY
    exact huY (by simpa using uhY)
  have hle : S.ncard ≤ 2 := by
    rw [← degX]
    let g : {Y' : Set A // IR S Y' ∧ Slide S X Y'} → Bool := fun Y' => decide (Y'.1 = Y)
    have ginj : Function.Injective g := by
      intro Y1 Y2 e
      apply Subtype.ext
      simp only [g] at e
      rcases nbX Y1.1 Y1.2.1 Y1.2.2 with e1 | e1 <;>
        rcases nbX Y2.1 Y2.2.1 Y2.2.2 with e2 | e2
      · rw [e1, e2]
      · rw [e1, e2] at e; simp [hYne.symm] at e
      · rw [e1, e2] at e; simp [hYne.symm] at e
      · rw [e1, e2]
    have := Nat.card_le_card_of_injective g ginj
    simpa using this
  have hge : 2 ≤ S.ncard := by
    rw [← degX]
    have hne : (⟨Y, hY, ⟨u, v, h1, h2, huv⟩⟩ : {Y' : Set A // IR S Y' ∧ Slide S X Y'}) ≠
        ⟨sh h Y, IR_sh hY h, by
          have := slide_sh ⟨u, v, h1, h2, huv⟩ h
          rwa [hh] at this⟩ := by
      intro e; exact hYne (congrArg Subtype.val e)
    have : 1 < Nat.card {Y' : Set A // IR S Y' ∧ Slide S X Y'} :=
      Finite.one_lt_card_iff_nontrivial.mpr ⟨⟨_, _, hne⟩⟩
    omega
  obtain ⟨x1, x2, hx12, hSx⟩ := Set.ncard_eq_two.mp (le_antisymm hle hge)
  obtain ⟨s', hs's, hSeq⟩ : ∃ s', s' ≠ s ∧ S = {s, s'} := by
    have : s ∈ ({x1, x2} : Set A) := hSx ▸ hs_mem
    rcases this with e | e
    · exact ⟨x2, by rw [e]; exact hx12.symm, by rw [hSx, e]⟩
    · have e' : s = x2 := e
      exact ⟨x1, by rw [e']; exact hx12, by rw [hSx, e', Set.pair_comm]⟩
  have hs'S : s' ∈ S := by rw [hSeq]; exact Or.inr rfl
  have hs'0 : s' ≠ 0 := fun e => h0 (e ▸ hs'S)
  have hns' : -s' = s' := by
    have : -s' ∈ S := (hs s').mp hs'S
    rw [hSeq] at this
    rcases this with e | e
    · exfalso; apply hs's; rw [← neg_neg s', e, hns]
    · exact e
  have hss' : s + s' ≠ 0 := by
    intro e; apply hs's
    have := eq_neg_of_add_eq_zero_right e
    rw [this, hns]
  have hN : ∀ x w : A, x ∈ sh w (insert 0 S) ↔ x - w = 0 ∨ x - w = s ∨ x - w = s' := by
    intro x w
    rw [hSeq]
    simp only [mem_sh, Set.mem_insert_iff, Set.mem_singleton_iff]
  -- the exchanged set `D' = X - (u + h) + (u + s)`
  have hub : u + b ∉ X := add_not_mem h1 hb hb0
  have Pinv : ∀ x ∈ X, x ≠ u → x ≠ u + h → x + s ∈ X ∧ x + s ≠ u + h := by
    intro x hx hxu hxuh
    have a1 : x + h ∈ X := (stab_add hh x).mpr hx
    have a2 : x + h ≠ u := by
      intro e; apply hxuh; rw [← e, add_assoc, hhh, add_zero]
    have a3 : x + h ∈ Y := by by_contra hc; exact a2 (eq_of_diff h1 a1 hc)
    have a4 : x + h + b ∈ Y := (stab_add hb _).mpr a3
    have a5 : x + h + b ≠ v := by
      intro e; rw [hv] at e; exact hxu (add_right_cancel (add_right_cancel e))
    have a6 : x + h + b ∈ X := by by_contra hc; exact a5 (eq_of_diff h2 a4 hc)
    have e7 : x + s = x + h + b := by rw [hsdef, add_assoc]
    refine ⟨e7 ▸ a6, ?_⟩
    intro e
    apply hub
    have : x = u + b := by rw [eq_sub_of_add_eq e, hsdef]; clear * - hnb; grind
    exact this ▸ hx
  set D' : Set A := insert (u + s) (X \ {u + h}) with hD'def
  have memD' : ∀ x, x ∈ D' ↔ x = u + s ∨ (x ∈ X ∧ x ≠ u + h) := by
    intro x; simp only [hD'def, Set.mem_insert_iff, Set.mem_diff, Set.mem_singleton_iff]
  have hvs : v = u + s := by rw [hv, hsdef, add_assoc]
  have husX : u + s ∉ X := hvs ▸ hvX
  have huh : u ≠ u + h := fun e => hh0 (by simpa using e.symm)
  -- `u + s'` is not an untouched member of `X`
  have cl : ∀ x, x ∈ X → x ≠ u + h → x ≠ u + s' := by
    intro x hx hxuh e
    rw [e] at hx hxuh
    have hu1 : u + s' ≠ u := fun e' => hs'0 (by simpa using e')
    obtain ⟨hA, -⟩ := Pinv _ hx hu1 hxuh
    obtain ⟨w, hw⟩ := hX.1 (u + s') hx
    have hin : ∀ y, y ∈ X → y ∈ sh w (insert 0 S) → y = u + s' := by
      intro y hy hyw
      have : y ∈ sh w (insert 0 S) ∩ X := ⟨hyw, hy⟩
      rwa [hw] at this
    have hself : u + s' ∈ sh w (insert 0 S) := by
      have : u + s' ∈ sh w (insert 0 S) ∩ X := by rw [hw]; rfl
      exact this.1
    rcases (hN _ _).mp hself with e1 | e1 | e1
    · have ew := w_of e1
      have := hin u huX ((hN _ _).mpr (Or.inr (Or.inr (by rw [ew]; clear * - hns hns'; grind))))
      exact hu1 this.symm
    · have ew := w_of e1
      have := hin _ hA ((hN _ _).mpr (Or.inl (by rw [ew]; clear * - hns hns'; grind)))
      exact hs0 (by simpa using this)
    · have ew := w_of e1
      have := hin u huX ((hN _ _).mpr (Or.inl (by rw [ew]; clear * - hns hns'; grind)))
      exact hu1 this.symm
  have hnot1 : u + s' ∉ D' := by
    rw [memD']
    rintro (e | ⟨hx, hxh⟩)
    · exact hs's (add_left_cancel e)
    · exact cl _ hx hxh rfl
  have hnot2 : u + s + s' ∉ D' := by
    rw [memD']
    rintro (e | ⟨hx, hxh⟩)
    · exact hs'0 (by simpa using e)
    · have hne : u + s + s' ≠ u := by
        intro e; apply hss'; rw [add_assoc] at e; simpa using e
      obtain ⟨hA, hB⟩ := Pinv _ hx hne hxh
      have : u + s + s' + s = u + s' := by clear * - hns hns'; grind
      rw [this] at hA hB
      exact cl _ hA hB rfl
  have huD : u ∈ D' := (memD' u).mpr (Or.inr ⟨huX, huh⟩)
  have husD : u + s ∈ D' := (memD' _).mpr (Or.inl rfl)
  have hD'irr : Irr S D' := by
    intro x hx
    rcases (memD' x).mp hx with rfl | ⟨hxX, hxh⟩
    · refine ⟨u + s + s', ?_⟩
      ext y
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hy1, hy2⟩
        rcases (hN _ _).mp hy1 with e | e | e <;> rw [x_of e] at hy2 ⊢
        · rw [add_zero] at hy2; exact absurd hy2 hnot2
        · rw [show u + s + s' + s = u + s' by clear * - hns hns'; grind] at hy2; exact absurd hy2 hnot1
        · clear * - hns hns'; grind
      · rintro rfl
        exact ⟨(hN _ _).mpr (Or.inr (Or.inr (by clear * - hns hns'; grind))), husD⟩
    · by_cases hxu : x = u
      · rw [hxu]
        refine ⟨u + s', ?_⟩
        ext y
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hy1, hy2⟩
          rcases (hN _ _).mp hy1 with e | e | e <;> rw [x_of e] at hy2 ⊢
          · rw [add_zero] at hy2; exact absurd hy2 hnot1
          · rw [show u + s' + s = u + s + s' by clear * - hns hns'; grind] at hy2; exact absurd hy2 hnot2
          · clear * - hns hns'; grind
        · rintro rfl
          exact ⟨(hN _ _).mpr (Or.inr (Or.inr (by clear * - hns hns'; grind))), huD⟩
      · obtain ⟨w, hw⟩ := hX.1 x hxX
        have hxw : x ∈ sh w (insert 0 S) := by
          have : x ∈ sh w (insert 0 S) ∩ X := by rw [hw]; rfl
          exact this.1
        have hxD : x ∈ D' := (memD' x).mpr (Or.inr ⟨hxX, hxh⟩)
        have fin : ∀ z, (z = u ∨ z = u + s ∨ z = u + s' ∨ z = u + s + s') → x = z → False := by
          rintro z (rfl | rfl | rfl | rfl) e
          · exact hxu e
          · exact husX (e ▸ hxX)
          · exact cl x hxX hxh e
          · exact hnot2 (e ▸ hxD)
        refine ⟨w, ?_⟩
        ext y
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hy1, hy2⟩
          rcases (memD' y).mp hy2 with rfl | ⟨hyX, -⟩
          · exfalso
            rcases (hN _ _).mp hxw with a | a | a <;> rcases (hN _ _).mp hy1 with c | c | c <;>
            first
              | exact fin u (Or.inl rfl) (by rw [x_of a, w_of c]; clear * - hns hns'; grind)
              | exact fin (u + s) (Or.inr (Or.inl rfl)) (by rw [x_of a, w_of c]; clear * - hns hns'; grind)
              | exact fin (u + s') (Or.inr (Or.inr (Or.inl rfl))) (by rw [x_of a, w_of c]; clear * - hns hns'; grind)
              | exact fin (u + s + s') (Or.inr (Or.inr (Or.inr rfl)))
                  (by rw [x_of a, w_of c]; clear * - hns hns'; grind)
          · have : y ∈ sh w (insert 0 S) ∩ X := ⟨hy1, hyX⟩
            rwa [hw] at this
        · rintro rfl
          exact ⟨hxw, hxD⟩
  have hD'card : D'.ncard = X.ncard := by
    have hnm : u + s ∉ X \ {u + h} := fun h' => husX h'.1
    rw [hD'def, Set.ncard_insert_of_notMem hnm,
      Set.ncard_diff_singleton_of_mem ((stab_add hh u).mpr huX)]
    have : 0 < X.ncard := (Set.ncard_pos (Set.toFinite X)).mpr ⟨u, huX⟩
    omega
  have hD'IR : IR S D' := ⟨hD'irr, fun E hE => hD'card ▸ hX.2 E hE⟩
  have fwd : ∀ y, y ∈ D' → y + s ∈ D' := by
    intro y hy
    rcases (memD' y).mp hy with rfl | ⟨hyX, hyh⟩
    · rw [add_assoc, hss, add_zero]; exact huD
    · by_cases hyu : y = u
      · rw [hyu]; exact husD
      · obtain ⟨hA, hB⟩ := Pinv y hyX hyu hyh
        exact (memD' _).mpr (Or.inr ⟨hA, hB⟩)
  have hD's : sh s D' = D' := by
    ext x
    simp only [mem_sh]
    rw [sub_eq_add_neg, hns]
    constructor
    · intro h'
      have := fwd _ h'
      rwa [add_assoc, hss, add_zero] at this
    · exact fwd x
  rcases stE D' hD'IR s hD's with e | e | e
  · exact hs0 e
  · exact hsh e
  · exact hsb e

/-- Lemmas 1–2: the IR-sets form a single free translation orbit. -/
lemma free_orbit (h0 : (0 : A) ∉ S) (hs : ∀ a : A, a ∈ S ↔ -a ∈ S) (hF : FP S)
    (hS : S.Nonempty) :
    ∃ D, IR S D ∧ (∀ a, sh a D = D → a = 0) ∧ ∀ E, IR S E → ∃ a, E = sh a D := by
  classical
  by_cases hex : ∃ D, IR S D ∧ ∀ a, sh a D = D → a = 0
  · obtain ⟨D, hD, hfr⟩ := hex
    refine ⟨D, hD, hfr, fun E hE => ?_⟩
    let f : A → {D : Set A // IR S D} := fun a => ⟨sh a D, IR_sh hD a⟩
    have finj : Function.Injective f := by
      intro a c e
      have e' : sh a D = sh c D := congrArg Subtype.val e
      have := congrArg (sh (-c)) e'
      rw [sh_neg_sh, sh_sh] at this
      exact (neg_add_eq_zero.mp (hfr _ this)).symm
    have fbij := (Nat.bijective_iff_injective_and_card f).mpr ⟨finj, hF.card.symm⟩
    obtain ⟨a, ha⟩ := fbij.2 ⟨E, hE⟩
    exact ⟨a, (congrArg Subtype.val ha).symm⟩
  · exfalso
    push_neg at hex
    exact no_free h0 hs hF hS hex

/-- Lemma 3: the graph is connected. -/
lemma closure_eq_top (h0 : (0 : A) ∉ S) (hs : ∀ a : A, a ∈ S ↔ -a ∈ S) (hF : FP S)
    (hS : S.Nonempty) {D : Set A} (hD : IR S D) (hfree : ∀ a, sh a D = D → a = 0)
    (hall : ∀ E, IR S E → ∃ a, E = sh a D) : AddSubgroup.closure S = ⊤ := by
  classical
  by_contra hLtop
  set L := AddSubgroup.closure S with hLdef
  haveI : Fintype A := Fintype.ofFinite A
  haveI : Fintype (A ⧸ L) := Fintype.ofFinite _
  let mk : A → A ⧸ L := QuotientAddGroup.mk
  have hmk : ∀ x y : A, mk x = mk y ↔ x - y ∈ L := by
    intro x y
    rw [QuotientAddGroup.eq, ← neg_mem_iff, neg_add, neg_neg, ← sub_eq_add_neg]
  have hmkL : ∀ x l, l ∈ L → mk (x + l) = mk x := fun x l hl =>
    (hmk _ _).mpr (by simpa using hl)
  have nb : ∀ x w, x ∈ sh w (insert 0 S) → mk x = mk w := by
    intro x w hx
    rw [hmk]
    rcases hx with h | h
    · rw [h]; exact zero_mem _
    · exact AddSubgroup.subset_closure h
  -- piecewise translates of irredundant sets are irredundant
  have piece : ∀ (τ : A ⧸ L → A) (X : Set A), Irr S X → Irr S {x | x + τ (mk x) ∈ X} := by
    intro τ X hX v hv
    obtain ⟨w, hw⟩ := hX _ hv
    have hp : v + τ (mk v) ∈ sh w (insert 0 S) := by
      have : v + τ (mk v) ∈ sh w (insert 0 S) ∩ X := by rw [hw]; rfl
      exact this.1
    refine ⟨w - τ (mk v), ?_⟩
    have key : ∀ x, x ∈ sh (w - τ (mk v)) (insert 0 S) → mk x = mk v := by
      intro x hx
      have h1 := (hmk _ _).mp (nb _ _ hx)
      have h2 := (hmk _ _).mp (nb _ _ hp)
      rw [hmk]
      have := sub_mem h1 h2
      rwa [show x - (w - τ (mk v)) - (v + τ (mk v) - w) = x - v by abel] at this
    ext x
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx1, hx2⟩
      have hk := key x hx1
      rw [hk] at hx2
      have : x + τ (mk v) ∈ sh w (insert 0 S) ∩ X :=
        ⟨by simp only [mem_sh] at hx1 ⊢; rwa [show x + τ (mk v) - w = x - (w - τ (mk v)) by abel],
          hx2⟩
      rw [hw, Set.mem_singleton_iff] at this
      exact add_right_cancel this
    · rintro rfl
      refine ⟨?_, hv⟩
      simp only [mem_sh] at hp ⊢
      rwa [show x - (w - τ (mk x)) = x + τ (mk x) - w by abel]
  have IR_of : ∀ X, Irr S X → X.ncard = D.ncard → IR S X := fun X hX hc =>
    ⟨hX, fun E hE => hc ▸ hD.2 E hE⟩
  -- fibres
  have fiber_sum : ∀ X : Set A, X.ncard = ∑ c : A ⧸ L, {x | x ∈ X ∧ mk x = c}.ncard := by
    intro X
    rw [Set.ncard_eq_toFinset_card' X,
      Finset.card_eq_sum_card_fiberwise (f := mk) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext x
    simp
  let o : A ⧸ L → A := fun c => c.out
  have ho : ∀ c, mk (o c) = c := fun c => QuotientAddGroup.out_eq' c
  have mkf : ∀ x a b : A, mk (x - (a - b)) = mk x - mk a + mk b := by
    intro x a b
    simp only [mk, QuotientAddGroup.mk_sub]
    abel
  -- the count of `D` in every coset is the maximum `m`
  obtain ⟨cs, -, hcs⟩ := Finset.exists_max_image Finset.univ
    (fun c : A ⧸ L => {x | x ∈ D ∧ mk x = c}.ncard) Finset.univ_nonempty
  set m := {x | x ∈ D ∧ mk x = cs}.ncard with hm
  -- copying the piece of `D` in coset `c` to every coset
  let R : A ⧸ L → Set A := fun c => {x | x + (o c - o (mk x)) ∈ D}
  have Rfib : ∀ c d, {x | x ∈ R c ∧ mk x = d}.ncard = {x | x ∈ D ∧ mk x = c}.ncard := by
    intro c d
    have : {x | x ∈ R c ∧ mk x = d} = sh (o d - o c) {x | x ∈ D ∧ mk x = c} := by
      ext x
      simp only [R, Set.mem_setOf_eq, mem_sh]
      constructor
      · rintro ⟨h1, rfl⟩
        refine ⟨by rwa [show x - (o (mk x) - o c) = x + (o c - o (mk x)) by abel], ?_⟩
        rw [mkf, ho, ho]
        abel
      · rintro ⟨h1, h2⟩
        rw [mkf, ho, ho, add_eq_right, sub_eq_zero] at h2
        refine ⟨?_, h2⟩
        rw [h2]
        rwa [show x + (o c - o d) = x - (o d - o c) by abel]
    rw [this, ncard_sh]
  have mk_add' : ∀ a b : A, mk (a + b) = mk a + mk b := fun a b => QuotientAddGroup.mk_add L a b
  have mk_neg' : ∀ a : A, mk (-a) = -mk a := fun a => QuotientAddGroup.mk_neg L a
  have mkL0 : ∀ l ∈ L, mk l = 0 := fun l hl => by
    have := hmkL 0 l hl
    simpa [mk] using this
  -- fibres of a piecewise translate
  have pfib : ∀ (τ : A ⧸ L → A) (X : Set A) (d : A ⧸ L),
      {x | x ∈ {x | x + τ (mk x) ∈ X} ∧ mk x = d}.ncard =
        {y | y ∈ X ∧ mk y = d + mk (τ d)}.ncard := by
    intro τ X d
    have : {x | x ∈ {x | x + τ (mk x) ∈ X} ∧ mk x = d} =
        sh (-τ d) {y | y ∈ X ∧ mk y = d + mk (τ d)} := by
      ext x
      simp only [Set.mem_setOf_eq, mem_sh, sub_neg_eq_add]
      constructor
      · rintro ⟨h1, rfl⟩
        exact ⟨h1, mk_add' _ _⟩
      · rintro ⟨h1, h2⟩
        rw [mk_add'] at h2
        have h3 : mk x = d := add_right_cancel h2
        rw [h3]
        exact ⟨h1, rfl⟩
    rw [this, ncard_sh]
  have psum : ∀ (τ : A ⧸ L → A) (X : Set A), {x | x + τ (mk x) ∈ X}.ncard =
      ∑ d : A ⧸ L, {y | y ∈ X ∧ mk y = d + mk (τ d)}.ncard := by
    intro τ X
    rw [fiber_sum]
    exact Finset.sum_congr rfl (fun d _ => pfib τ X d)
  -- the count of `D` in every coset is the maximum `m`
  have allm : ∀ c, {x | x ∈ D ∧ mk x = c}.ncard = m := by
    intro c
    apply le_antisymm (hcs c (Finset.mem_univ _))
    by_contra hlt
    push_neg at hlt
    let τ : A ⧸ L → A := fun d => if d = c then o cs - o c else 0
    have hD' := piece τ D hD.1
    have hlt' : D.ncard < {x | x + τ (mk x) ∈ D}.ncard := by
      rw [psum, fiber_sum D]
      apply Finset.sum_lt_sum
      · intro d _
        by_cases hdc : d = c
        · subst hdc
          simp only [τ, if_true, mk_add', mk_neg', sub_eq_add_neg, ho]
          rw [show d + (cs + -d) = cs by abel]
          exact hcs d (Finset.mem_univ _)
        · simp only [τ, hdc, if_false]
          simp [mk]
      · refine ⟨c, Finset.mem_univ _, ?_⟩
        simp only [τ, if_true, sub_eq_add_neg, mk_add', mk_neg', ho]
        rw [show c + (cs + -c) = cs by abel]
        exact hlt
    exact absurd (hD.2 _ hD') (not_le.mpr hlt')
  have sumD : D.ncard = Nat.card (A ⧸ L) * m := by
    rw [fiber_sum D, Finset.sum_congr rfl (fun c _ => allm c), Finset.sum_const,
      Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  -- the stabiliser in `L` of each piece is trivial
  have stab : ∀ c, ∀ l ∈ L, (∀ y, mk y = c → (y + l ∈ D ↔ y ∈ D)) → l = 0 := by
    intro c l hl hst
    let τ : A ⧸ L → A := fun d => o c - o d
    let R := {x | x + τ (mk x) ∈ D}
    have hRc : R.ncard = D.ncard := by
      rw [psum, sumD, Nat.card_eq_fintype_card, ← Finset.card_univ, ← smul_eq_mul,
        ← Finset.sum_const]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      simp only [τ, sub_eq_add_neg, mk_add', mk_neg', ho]
      rw [show d + (c + -d) = c by abel]
      exact allm c
    obtain ⟨a, ha⟩ := hall R (IR_of R (piece τ D hD.1) hRc)
    have hRl : sh l R = R := by
      ext x
      simp only [R, mem_sh, Set.mem_setOf_eq]
      have e : mk (x - l) = mk x := by rw [sub_eq_add_neg]; exact hmkL x (-l) (neg_mem hl)
      rw [e]
      have hy : mk (x - l + τ (mk x)) = c := by
        simp only [τ, sub_eq_add_neg, mk_add', mk_neg', ho, mkL0 l hl]
        abel
      rw [← hst _ hy, show x - l + τ (mk x) + l = x + τ (mk x) by abel]
    rw [ha] at hRl
    have := congrArg (sh (-a)) hRl
    rw [sh_neg_sh, sh_sh, sh_sh, show -a + l + a = l by abel] at this
    exact hfree l this
  -- independent shifts of the pieces give distinct IR-sets
  let Z : (A ⧸ L → L) → Set A := fun φ => {x | x + -((φ (mk x) : L) : A) ∈ D}
  have hZ : ∀ φ, IR S (Z φ) := fun φ =>
    IR_of _ (piece (fun d => -((φ d : L) : A)) D hD.1) (by
    rw [show (Z φ).ncard = _ from psum (fun d => -((φ d : L) : A)) D, sumD,
      Nat.card_eq_fintype_card, ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    simp only [mkL0 _ (neg_mem (φ d).2), add_zero]
    exact allm d)
  have Zinj : Function.Injective (fun φ => (⟨Z φ, hZ φ⟩ : {E // IR S E})) := by
    intro φ ψ h
    have h' : Z φ = Z ψ := congrArg Subtype.val h
    funext c
    apply Subtype.ext
    have := stab c ((φ c : A) - ψ c) (sub_mem (φ c).2 (ψ c).2) (fun y hy => by
      have hx : mk (y + (φ c : A)) = c := by rw [hmkL _ _ (φ c).2, hy]
      have e := Set.ext_iff.mp h' (y + φ c)
      simp only [Z, Set.mem_setOf_eq, hx] at e
      rw [show y + (φ c : A) + -(φ c : A) = y by abel,
        show y + (φ c : A) + -(ψ c : A) = y + ((φ c : A) - ψ c) by abel] at e
      exact e.symm)
    exact sub_eq_zero.mp this
  have hcard := Nat.card_le_card_of_injective _ Zinj
  rw [hF.card, Nat.card_fun] at hcard
  have hAQ : Nat.card A = Nat.card (A ⧸ L) * Nat.card L :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup L
  obtain ⟨s, hsS⟩ := hS
  have hs0 : s ≠ 0 := fun h => h0 (h ▸ hsS)
  have hsL : s ∈ L := AddSubgroup.subset_closure hsS
  have hL2 : 2 ≤ Nat.card L := by
    have : Nontrivial L := ⟨⟨⟨0, zero_mem _⟩, ⟨s, hsL⟩, fun h => hs0 (by
      have := congrArg Subtype.val h; exact this.symm)⟩⟩
    exact Finite.one_lt_card
  have hQ2 : 2 ≤ Nat.card (A ⧸ L) := by
    have h1 : Nat.card (A ⧸ L) ≠ 1 := by
      intro h
      apply hLtop
      rw [← AddSubgroup.index_eq_one]
      exact h
    have h2 : 0 < Nat.card (A ⧸ L) := Nat.card_pos
    omega
  -- the counting forces two cosets of order two
  have key : ∀ q l : ℕ, 2 ≤ l → 3 ≤ q → q * l < l ^ q := by
    intro q l hl hq
    induction q, hq using Nat.le_induction with
    | base =>
      have : l ^ 3 = l * l * l := by ring
      rw [this]
      nlinarith
    | succ q hq ih =>
      rw [pow_succ]
      have h1 : l ≤ l ^ q := Nat.le_self_pow (by omega) l
      nlinarith
  set N := Nat.card (A ⧸ L) with hN
  set l := Nat.card L with hl
  have hN2 : N = 2 := by
    by_contra h
    have := key N l hL2 (by omega)
    rw [hAQ] at hcard
    omega
  have hl2 : l = 2 := by
    rw [hN2, hAQ, hN2] at hcard
    nlinarith
  -- the 2K2 case: `|S| = 1` but `D` has two slide neighbours
  have Lmem : ∀ y ∈ L, y = 0 ∨ y = s := by
    intro y hy
    by_contra h
    push_neg at h
    have h3 : ({0, s, y} : Set A).ncard = 3 :=
      Set.ncard_eq_three.mpr ⟨0, s, y, hs0.symm, h.1.symm, fun e => h.2 e.symm, rfl⟩
    have hsub : ({0, s, y} : Set A) ⊆ (L : Set A) := by
      intro z hz
      rcases hz with rfl | rfl | rfl
      · exact zero_mem _
      · exact hsL
      · exact hy
    have := Set.ncard_le_ncard hsub
    rw [h3, ← Nat.card_coe_set_eq] at this
    change 3 ≤ Nat.card L at this
    omega
  have hS1 : S.ncard = 1 := by
    rw [Set.ncard_eq_one]
    refine ⟨s, Set.eq_singleton_iff_unique_mem.mpr ⟨hsS, fun y hy => ?_⟩⟩
    rcases Lmem y (AddSubgroup.subset_closure hy) with rfl | h
    · exact absurd hy h0
    · exact h
  have hm1 : m = 1 := by
    have hD1 : 1 ≤ D.ncard := by
      have : Irr S ({0} : Set A) := by
        intro v hv
        rw [Set.mem_singleton_iff] at hv
        subst hv
        refine ⟨0, ?_⟩
        ext x
        simp only [Set.mem_inter_iff, mem_sh, Set.mem_singleton_iff, sub_zero]
        constructor
        · exact fun h => h.2
        · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
      have := hD.2 _ this
      rwa [Set.ncard_singleton] at this
    have hm2 : m < 2 := by
      by_contra hm2
      push_neg at hm2
      have cos : ∀ z, mk z = cs → z = o cs ∨ z = o cs + s := by
        intro z hz
        rcases Lmem _ ((hmk _ _).mp (hz.trans (ho cs).symm)) with h | h
        · left; exact sub_eq_zero.mp h
        · right; rw [← h]; abel
      have hsub : {x | x ∈ D ∧ mk x = cs} ⊆ ({o cs, o cs + s} : Set A) :=
        fun x hx => cos x hx.2
      have heq := Set.eq_of_subset_of_ncard_le hsub (by
        refine (Set.ncard_insert_le _ _).trans ?_
        rw [Set.ncard_singleton]
        omega)
      have both : ∀ z, mk z = cs → z ∈ D := by
        intro z hz
        have hz' : z ∈ ({o cs, o cs + s} : Set A) := cos z hz
        rw [← heq] at hz'
        exact hz'.1
      exact hs0 (stab cs s hsL (fun y hy =>
        ⟨fun _ => both y hy, fun _ => both _ (by rw [hmkL _ _ hsL, hy])⟩))
    have : 1 ≤ m := by
      rw [sumD] at hD1
      by_contra h
      push_neg at h
      have : m = 0 := by omega
      rw [this, mul_zero] at hD1
      omega
    omega
  -- slides obtained by shifting one piece by `s`
  let ψ : A ⧸ L → (A ⧸ L → L) := fun c d => if d = c then ⟨s, hsL⟩ else 0
  have slide_of : ∀ c : A ⧸ L, Slide S D (Z (ψ c)) := by
    intro c
    obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp ((allm c).trans hm1)
    have hxD : x ∈ D := by
      have : x ∈ {y | y ∈ D ∧ mk y = c} := by rw [hx]; rfl
      exact this.1
    have hxc : mk x = c := by
      have : x ∈ {y | y ∈ D ∧ mk y = c} := by rw [hx]; rfl
      exact this.2
    have fib : ∀ y, y ∈ D → mk y = c → y = x := by
      intro y hy hyc
      have : y ∈ {y | y ∈ D ∧ mk y = c} := ⟨hy, hyc⟩
      rwa [hx] at this
    have memZ : ∀ y, y ∈ Z (ψ c) ↔
        (mk y = c ∧ y - s ∈ D) ∨ (mk y ≠ c ∧ y ∈ D) := by
      intro y
      simp only [Z, ψ, Set.mem_setOf_eq]
      by_cases hyc : mk y = c
      · simp [hyc, sub_eq_add_neg]
      · simp [hyc]
    have hxs : x + s ∉ D := fun h => hs0 (by
      have := fib _ h (by rw [hmkL _ _ hsL, hxc]); simpa using this)
    refine ⟨x, x + s, ?_, ?_, by simpa using hsS⟩
    · ext y
      simp only [Set.mem_diff, memZ, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hy, hyZ⟩
        by_cases hyc : mk y = c
        · exact fib y hy hyc
        · exact absurd (Or.inr ⟨hyc, hy⟩) hyZ
      · rintro rfl
        refine ⟨hxD, ?_⟩
        rintro (⟨-, h⟩ | ⟨h, -⟩)
        · exact hs0 (by
            have := fib _ h (by rw [sub_eq_add_neg, hmkL _ _ (neg_mem hsL), hxc])
            simpa using this)
        · exact h hxc
    · ext y
      simp only [Set.mem_diff, memZ, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hyZ, hy⟩
        rcases hyZ with ⟨hyc, h⟩ | ⟨-, h⟩
        · have := fib _ h (by rw [sub_eq_add_neg, hmkL _ _ (neg_mem hsL), hyc])
          rw [← this]; abel
        · exact absurd h hy
      · rintro rfl
        exact ⟨Or.inl ⟨by rw [hmkL _ _ hsL, hxc], by simpa using hxD⟩, hxs⟩
  have hNt : Nontrivial (A ⧸ L) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨c1, c2, hc12⟩ := exists_pair_ne (A ⧸ L)
  have hdeg := hF.deg D hD
  rw [hS1] at hdeg
  have hne : (⟨Z (ψ c1), hZ (ψ c1), slide_of c1⟩ : {Y // IR S Y ∧ Slide S D Y}) ≠
      ⟨Z (ψ c2), hZ (ψ c2), slide_of c2⟩ := by
    intro h
    have h' : Z (ψ c1) = Z (ψ c2) := congrArg Subtype.val h
    have := @Zinj (ψ c1) (ψ c2) (Subtype.ext h')
    have := congrFun this c1
    simp only [ψ, if_true, hc12, if_false] at this
    exact hs0 (congrArg Subtype.val this)
  have : 1 < Nat.card {Y // IR S Y ∧ Slide S D Y} :=
    Finite.one_lt_card_iff_nontrivial.mpr ⟨⟨_, _, hne⟩⟩
  omega

end Steps

/-! ## Lemma 5: cycles -/

section Cycle

variable {n : ℕ} [NeZero n]

/-- the connection set of the standard cycle -/
abbrev C (n : ℕ) : Set (ZMod n) := {1, -1}

lemma val_eq (x y : ZMod n) : x = y ↔ x.val = y.val := (ZMod.val_injective n).eq_iff.symm

lemma succ_iff (hn : 2 ≤ n) (x y : ZMod n) :
    y = x + 1 ↔ (x.val + 1 < n ∧ y.val = x.val + 1) ∨ (x.val + 1 = n ∧ y.val = 0) := by
  rw [val_eq, ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < n)]
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  rcases Nat.lt_or_ge (x.val + 1) n with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · have h' : x.val + 1 = n := by omega
    rw [h', Nat.mod_self]; omega

lemma mem_nbhd (x w : ZMod n) :
    x ∈ sh w (insert 0 (C n)) ↔ x = w ∨ x = w + 1 ∨ w = x + 1 := by
  simp only [C, mem_sh, Set.mem_insert_iff, Set.mem_singleton_iff, sub_eq_zero]
  have e1 : x - w = 1 ↔ x = w + 1 :=
    ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  have e2 : x - w = -1 ↔ w = x + 1 :=
    ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩
  rw [e1, e2]

lemma mem_nbhd_val (hn : 2 ≤ n) (x w : ZMod n) :
    x ∈ sh w (insert 0 (C n)) ↔ x.val = w.val ∨
      ((w.val + 1 < n ∧ x.val = w.val + 1) ∨ (w.val + 1 = n ∧ x.val = 0)) ∨
      ((x.val + 1 < n ∧ w.val = x.val + 1) ∨ (x.val + 1 = n ∧ w.val = 0)) := by
  rw [mem_nbhd, succ_iff hn w x, succ_iff hn x w, val_eq]

lemma exists_val (k : ℕ) (hk : k < 2 * n) :
    ∃ z : ZMod n, (k < n ∧ z.val = k) ∨ (n ≤ k ∧ z.val + n = k) := by
  refine ⟨(k : ZMod n), ?_⟩
  rw [ZMod.val_natCast]
  rcases Nat.lt_or_ge k n with h | h
  · left; exact ⟨h, Nat.mod_eq_of_lt h⟩
  · right
    refine ⟨h, ?_⟩
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    omega

/-- independence in the cycle -/
def Ind (X : Set (ZMod n)) : Prop := ∀ x ∈ X, x + 1 ∉ X

lemma ind_sh {X : Set (ZMod n)} (h : Ind X) (a : ZMod n) : Ind (sh a X) := by
  intro x hx hx1
  apply h _ hx
  simp only [mem_sh] at hx1 ⊢
  rwa [sub_add_eq_add_sub]

lemma irr_of_ind {X : Set (ZMod n)} (h : Ind X) : Irr (C n) X := by
  intro v hv
  refine ⟨v, Set.Subset.antisymm ?_ ?_⟩
  · rintro x ⟨hx1, hx2⟩
    rcases (mem_nbhd x v).mp hx1 with h1 | h1 | h1
    · exact h1
    · exact absurd (by rw [← h1]; exact hx2) (h v hv)
    · exact absurd (by rw [← h1]; exact hv) (h x hx2)
  · rintro x rfl
    exact ⟨(mem_nbhd x x).mpr (Or.inl rfl), hv⟩

lemma one_ne_zero' (hn : 2 ≤ n) : (1 : ZMod n) ≠ 0 := by
  intro h
  have := congrArg ZMod.val h
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at this
  omega

lemma val_two (hn : 3 ≤ n) : (2 : ZMod n).val = 2 := by
  rw [show (2 : ZMod n) = ((2 : ℕ) : ZMod n) by simp, ZMod.val_cast_of_lt (by omega)]

lemma val_one' (hn : 2 ≤ n) : (1 : ZMod n).val = 1 := by
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]

lemma two_ne_zero' (hn : 3 ≤ n) : (2 : ZMod n) ≠ 0 := by
  intro h
  have := congrArg ZMod.val h
  rw [val_two hn, ZMod.val_zero] at this
  omega

/-- Every irredundant set of the cycle has at most `n / 2` elements. -/
lemma cyc_bound (hn : 3 ≤ n) {D : Set (ZMod n)} (hD : Irr (C n) D) : 2 * D.ncard ≤ n := by
  classical
  have h1 := one_ne_zero' (n := n) (by omega)
  have h2 := two_ne_zero' (n := n) hn
  have claim : ∀ v ∈ D, v + 1 ∈ D → v - 1 ∉ D ∧ v - 2 ∉ D := by
    intro v hv hv1
    obtain ⟨w, hw⟩ := hD v hv
    have hmem : ∀ x, x ∈ D → (x = w ∨ x = w + 1 ∨ w = x + 1) → x = v := by
      intro x hx hxw
      have : x ∈ sh w (insert 0 (C n)) ∩ D := ⟨(mem_nbhd x w).mpr hxw, hx⟩
      rw [hw] at this
      exact this
    have hvw : v = w ∨ v = w + 1 ∨ w = v + 1 := by
      have : v ∈ sh w (insert 0 (C n)) ∩ D := by rw [hw]; rfl
      exact (mem_nbhd v w).mp this.1
    rcases hvw with rfl | rfl | rfl
    · have := hmem (v + 1) hv1 (Or.inr (Or.inl rfl))
      exact absurd (by linear_combination this) h1
    · refine ⟨fun hw' => ?_, fun hw' => ?_⟩
      · have := hmem _ hw' (Or.inl (by ring))
        exact h1 (by linear_combination -this)
      · have := hmem _ hw' (Or.inr (Or.inr (by ring)))
        exact h2 (by linear_combination -this)
    · have := hmem (v + 1) hv1 (Or.inl rfl)
      exact absurd (by linear_combination this) h1
  let φ : ZMod n → ZMod n := fun v => if v + 1 ∈ D then v - 1 else v + 1
  have hmaps : ∀ v ∈ D, φ v ∈ Dᶜ := by
    intro v hv
    simp only [φ]
    split_ifs with h
    · exact (claim v hv h).1
    · exact h
  have hinj : Set.InjOn φ D := by
    intro v hv v' hv' he
    simp only [φ] at he
    split_ifs at he with ha hb hb
    · linear_combination he
    · exfalso
      apply (claim v hv ha).2
      have : v' = v - 2 := by linear_combination -he
      rw [← this]; exact hv'
    · exfalso
      apply (claim v' hv' hb).2
      have : v = v' - 2 := by linear_combination he
      rw [← this]; exact hv
    · linear_combination he
  have hle := Set.ncard_le_ncard_of_injOn φ hmaps hinj
  have hsum := Set.ncard_add_ncard_compl D
  rw [Nat.card_zmod] at hsum
  omega

lemma ncard_val (P : ℕ → Prop) [DecidablePred P] :
    ({x : ZMod n | P x.val} : Set (ZMod n)).ncard = ((Finset.range n).filter P).card := by
  rw [← Set.ncard_image_of_injective _ (ZMod.val_injective n), ← Set.ncard_coe_finset]
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_range]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨ZMod.val_lt x, hx⟩
  · rintro ⟨hv, hP⟩
    exact ⟨v, by rwa [ZMod.val_cast_of_lt hv], ZMod.val_cast_of_lt hv⟩

end Cycle

/-- Lemma 5: cycles of order at least four are not fixed points. -/
lemma cycle_not_fixed (n : ℕ) [NeZero n] (hn : 4 ≤ n) :
    ¬ FixedPoint (SimpleGraph.addCayley ({1, -1} : Set (ZMod n))) := by
  rintro ⟨e⟩
  have h1 := one_ne_zero' (n := n) (by omega)
  have v1 := val_one' (n := n) (by omega)
  have v2 := val_two (n := n) (by omega)
  have hneg : (-1 : ZMod n) ≠ 0 := neg_ne_zero.mpr h1
  have h0 : (0 : ZMod n) ∉ C n := by
    simp only [C, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h1.symm, hneg.symm⟩
  have hs : ∀ a : ZMod n, a ∈ C n ↔ -a ∈ C n := by
    intro a
    simp only [C, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl) <;> simp
    · rintro (h | h)
      · right; linear_combination -h
      · left; linear_combination -h
  have hF := fp_of_fixed h0 hs e
  have hS : (C n).Nonempty := ⟨1, by simp [C]⟩
  obtain ⟨D, hD, -, hall⟩ := free_orbit h0 hs hF hS
  set I : Set (ZMod n) := {x | x.val % 2 = 0 ∧ x.val + 1 < n} with hIdef
  have hIcard : I.ncard = n / 2 := by
    rw [hIdef, ncard_val (fun v => v % 2 = 0 ∧ v + 1 < n)]
    have : (Finset.range n).filter (fun v => v % 2 = 0 ∧ v + 1 < n) =
        (Finset.range (n / 2)).image (fun j => 2 * j) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨-, h2, h3⟩
        exact ⟨v / 2, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩
        omega
    rw [this, Finset.card_image_of_injective _ (fun a b h => by simpa using h), Finset.card_range]
  have hIind : Ind I := by
    intro x hx hx1
    simp only [hIdef, Set.mem_setOf_eq] at hx hx1
    have := (succ_iff (by omega) x (x + 1)).mp rfl
    omega
  have hbound : ∀ E, Irr (C n) E → E.ncard ≤ n / 2 := fun E hE => by
    have := cyc_bound (by omega) hE
    omega
  have hIIR : IR (C n) I := ⟨irr_of_ind hIind, fun E hE => hIcard ▸ hbound E hE⟩
  have hDind : Ind D := by
    obtain ⟨a, ha⟩ := hall I hIIR
    have := ind_sh hIind (-a)
    rwa [ha, sh_neg_sh] at this
  have allind : ∀ E, IR (C n) E → Ind E := by
    intro E hE
    obtain ⟨a, rfl⟩ := hall E hE
    exact ind_sh hDind a
  rcases (show (n % 2 = 1 ∨ n = 4) ∨ (n % 2 = 0 ∧ 6 ≤ n) by omega) with hA | hB
  · -- odd order, or order four: a non-independent IR-set
    set E : Set (ZMod n) := insert 1 (I \ {2}) with hEdef
    have memE : ∀ x : ZMod n,
        x ∈ E ↔ x.val = 1 ∨ (x.val % 2 = 0 ∧ x.val + 1 < n ∧ x.val ≠ 2) := by
      intro x
      simp only [hEdef, hIdef, Set.mem_insert_iff, Set.mem_diff, Set.mem_singleton_iff,
        Set.mem_setOf_eq, val_eq x 1, val_eq x 2, v1, v2]
      constructor
      · rintro (h | ⟨⟨h1, h2⟩, h3⟩)
        · exact Or.inl h
        · exact Or.inr ⟨h1, h2, h3⟩
      · rintro (h | ⟨h1, h2, h3⟩)
        · exact Or.inl h
        · exact Or.inr ⟨⟨h1, h2⟩, h3⟩
    have hEcard : E.ncard = n / 2 := by
      have h1I : (1 : ZMod n) ∉ I \ {2} := by
        simp only [hIdef, Set.mem_diff, Set.mem_setOf_eq, v1]
        omega
      have h2I : (2 : ZMod n) ∈ I := by
        show (2 : ZMod n).val % 2 = 0 ∧ (2 : ZMod n).val + 1 < n
        rw [v2]; omega
      rw [Set.ncard_insert_of_notMem h1I, Set.ncard_diff_singleton_of_mem h2I, hIcard]
      omega
    have hEirr : Irr (C n) E := by
      intro v hv
      rw [memE] at hv
      obtain ⟨w, hw⟩ : ∃ w : ZMod n, (v.val = 1 → w.val = 2) ∧ (v.val = 0 → w.val = n - 1) ∧
          (2 ≤ v.val → w.val = v.val) := by
        by_cases hv1 : v.val = 1
        · exact ⟨2, fun _ => v2, by omega, by omega⟩
        · by_cases hv0 : v.val = 0
          · exact ⟨((n - 1 : ℕ) : ZMod n), by omega,
              fun _ => ZMod.val_cast_of_lt (by omega), by omega⟩
          · exact ⟨v, by omega, by omega, fun _ => rfl⟩
      refine ⟨w, ?_⟩
      ext x
      rw [Set.mem_inter_iff, mem_nbhd_val (by omega), memE, Set.mem_singleton_iff, val_eq x v]
      have := ZMod.val_lt x
      have := ZMod.val_lt w
      have := ZMod.val_lt v
      constructor
      · rintro ⟨hxw, hxE⟩
        rcases hxE with hxE | ⟨hxE1, hxE2, hxE3⟩ <;>
        rcases hxw with hxw | (⟨hxw1, hxw2⟩ | ⟨hxw1, hxw2⟩) | (⟨hxw1, hxw2⟩ | ⟨hxw1, hxw2⟩) <;>
        omega
      · intro hxv
        rcases hv with hv | ⟨hv1, hv2, hv3⟩
        · refine ⟨?_, Or.inl (by omega)⟩
          right; right; left; omega
        · refine ⟨?_, Or.inr ⟨by omega, by omega, by omega⟩⟩
          by_cases hv0 : v.val = 0
          · right; left; right; omega
          · left; omega
    have hEIR : IR (C n) E := ⟨hEirr, fun F hF => hEcard ▸ hbound F hF⟩
    apply allind E hEIR 0
    · rw [memE, ZMod.val_zero]; omega
    · rw [zero_add, memE]; left; exact v1
  · -- even order at least six: the alternating set has no slide
    have hC2 : (C n).ncard = 2 := by
      apply Set.ncard_pair
      intro h
      have : (2 : ZMod n) = 0 := by linear_combination h
      exact two_ne_zero' (by omega) this
    have hdeg := hF.deg I hIIR
    rw [hC2] at hdeg
    obtain ⟨⟨Y, hY, hslide⟩⟩ : Nonempty {Y // IR (C n) Y ∧ Slide (C n) I Y} :=
      (Nat.card_pos_iff.mp (by omega)).1
    obtain ⟨u, v, hu, hv, huv⟩ := hslide
    have memY : ∀ x, x ∈ Y ↔ (x ∈ I ∧ x ≠ u) ∨ x = v := by
      intro x
      constructor
      · intro hx
        by_cases hxI : x ∈ I
        · refine Or.inl ⟨hxI, ?_⟩
          rintro rfl
          have : x ∈ I \ Y := by rw [hu]; rfl
          exact this.2 hx
        · right
          have : x ∈ Y \ I := ⟨hx, hxI⟩
          rwa [hv] at this
      · rintro (⟨hxI, hxu⟩ | rfl)
        · by_contra hxY
          have : x ∈ I \ Y := ⟨hxI, hxY⟩
          rw [hu] at this
          exact hxu this
        · have : x ∈ Y \ I := by rw [hv]; rfl
          exact this.1
    have uI : u ∈ I := by
      have : u ∈ I \ Y := by rw [hu]; rfl
      exact this.1
    have vI : v ∉ I := by
      have : v ∈ Y \ I := by rw [hv]; rfl
      exact this.2
    have hYirr := hY.1
    have h2 := two_ne_zero' (n := n) (by omega)
    have h4 : (4 : ZMod n) ≠ 0 := by
      intro h
      have := congrArg ZMod.val h
      rw [show (4 : ZMod n) = ((4 : ℕ) : ZMod n) by simp, ZMod.val_cast_of_lt (by omega),
        ZMod.val_zero] at this
      omega
    have I2 : ∀ x : ZMod n, x + 2 ∈ I ↔ x ∈ I := by
      intro x
      simp only [hIdef, Set.mem_setOf_eq]
      rw [ZMod.val_add, v2]
      have hx := ZMod.val_lt x
      rcases Nat.lt_or_ge (x.val + 2) n with h | h
      · rw [Nat.mod_eq_of_lt h]; omega
      · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (show x.val + 2 - n < n by omega)]; omega
    have huv' : v = u + 1 ∨ u = v + 1 := by
      simp only [C, Set.mem_insert_iff, Set.mem_singleton_iff] at huv
      rcases huv with h | h
      · left; linear_combination h
      · right; linear_combination -h
    have hvY : v ∈ Y := (memY v).mpr (Or.inr rfl)
    -- a member of `Y` with no witness
    have nowit : ∀ z, z ∈ Y → (∀ w, z ∈ sh w (insert 0 (C n)) →
        ∃ x, x ∈ Y ∧ x ∈ sh w (insert 0 (C n)) ∧ x ≠ z) → False := by
      intro z hz hwit
      obtain ⟨w, hw⟩ := hYirr z hz
      have hzw : z ∈ sh w (insert 0 (C n)) := by
        have : z ∈ sh w (insert 0 (C n)) ∩ Y := by rw [hw]; rfl
        exact this.1
      obtain ⟨x, hxY, hxw, hxz⟩ := hwit w hzw
      have : x ∈ sh w (insert 0 (C n)) ∩ Y := ⟨hxw, hxY⟩
      rw [hw] at this
      exact hxz this
    rcases huv' with rfl | rfl
    · -- `v = u + 1`: the member `u + 2` has no witness
      have hzY : u + 2 ∈ Y := (memY _).mpr (Or.inl ⟨(I2 u).mpr uI, fun h => h2 (by
        linear_combination h)⟩)
      have hyY : u + 4 ∈ Y := (memY _).mpr (Or.inl ⟨by
        have := (I2 (u + 2)).mpr ((I2 u).mpr uI)
        rwa [show u + 2 + 2 = u + 4 by ring] at this, fun h => h4 (by linear_combination h)⟩)
      apply nowit _ hzY
      intro w hw
      rcases (mem_nbhd _ w).mp hw with h | h | h
      · exact ⟨u + 1, hvY, (mem_nbhd _ w).mpr (Or.inr (Or.inr (by linear_combination -h))),
          fun e => h1 (by linear_combination -e)⟩
      · exact ⟨u + 1, hvY, (mem_nbhd _ w).mpr (Or.inl (by linear_combination h)),
          fun e => h1 (by linear_combination -e)⟩
      · exact ⟨u + 4, hyY, (mem_nbhd _ w).mpr (Or.inr (Or.inl (by linear_combination -h))),
          fun e => h2 (by linear_combination e)⟩
    · -- `u = v + 1`: the member `v - 1` has no witness
      have hzY : v - 1 ∈ Y := (memY _).mpr (Or.inl ⟨(I2 _).mp (by
        rw [show v - 1 + 2 = v + 1 by ring]; exact uI), fun h => h2 (by
        linear_combination -h)⟩)
      have hyY : v - 3 ∈ Y := (memY _).mpr (Or.inl ⟨(I2 _).mp (by
        rw [show v - 3 + 2 = v - 1 by ring]; exact (I2 _).mp (by
          rw [show v - 1 + 2 = v + 1 by ring]; exact uI)), fun h => h4 (by
        linear_combination -h)⟩)
      apply nowit _ hzY
      intro w hw
      rcases (mem_nbhd _ w).mp hw with h | h | h
      · exact ⟨v, hvY, (mem_nbhd _ w).mpr (Or.inr (Or.inl (by linear_combination h))),
          fun e => h1 (by linear_combination e)⟩
      · exact ⟨v - 3, hyY, (mem_nbhd _ w).mpr (Or.inr (Or.inr (by linear_combination -h))),
          fun e => h2 (by linear_combination -e)⟩
      · exact ⟨v, hvY, (mem_nbhd _ w).mpr (Or.inl (by linear_combination -h)),
          fun e => h1 (by linear_combination e)⟩

/-- A Cayley graph `Cay(A, {t, -t})` with `t` generating `A` is the standard cycle. -/
lemma cyclic_iso {A : Type*} [AddCommGroup A] [Finite A] (t : A)
    (ht : ∀ x : A, x ∈ AddSubgroup.zmultiples t) :
    Nonempty (SimpleGraph.addCayley ({1, -1} : Set (ZMod (Nat.card A))) ≃g
      SimpleGraph.addCayley ({t, -t} : Set A)) := by
  set n := Nat.card A with hn
  have hpos : 0 < n := Nat.card_pos
  haveI : NeZero n := ⟨hpos.ne'⟩
  have hord : addOrderOf t = n := addOrderOf_eq_card_of_forall_mem_zmultiples ht
  let f : {f : ℤ →+ A // f n = 0} :=
    ⟨zmultiplesHom A t, by simp [← hord, addOrderOf_nsmul_eq_zero]⟩
  let ψ : ZMod n →+ A := ZMod.lift n f
  have hψnat : ∀ k : ℕ, ψ k = k • t := by
    intro k
    have := ZMod.lift_coe n f (k : ℤ)
    simpa [f] using this
  have hψ1 : ψ 1 = t := by simpa using hψnat 1
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rw [← ZMod.natCast_zmod_val x, hψnat] at hx
    have hd : addOrderOf t ∣ x.val := addOrderOf_dvd_of_nsmul_eq_zero hx
    rw [hord] at hd
    have hlt : x.val < n := ZMod.val_lt x
    have : x.val = 0 := Nat.eq_zero_of_dvd_of_lt hd hlt
    exact (ZMod.val_eq_zero x).mp this
  have hbij : Function.Bijective ψ :=
    (Nat.bijective_iff_injective_and_card ψ).mpr ⟨hinj, by simp [n]⟩
  have hmem : ∀ z : ZMod n, ψ z ∈ ({t, -t} : Set A) ↔ z ∈ ({1, -1} : Set (ZMod n)) := by
    intro z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [← hψ1, ← map_neg, hinj.eq_iff, hinj.eq_iff]
  refine ⟨{ toEquiv := Equiv.ofBijective ψ hbij, map_rel_iff' := ?_ }⟩
  intro x y
  simp only [Equiv.ofBijective_apply, SimpleGraph.addCayley_adj]
  rw [← map_neg, ← map_add, ← map_neg, ← map_add, hmem, hmem, hinj.ne_iff]

/-- **Forward direction of the partial theorem.** -/
theorem main_forward {A : Type*} [Finite A] [AddCommGroup A] (S : Set A)
    (h0 : 0 ∉ S) (hs : ∀ a : A, a ∈ S ↔ -a ∈ S)
    (hfix : FixedPoint (SimpleGraph.addCayley S)) : SimpleGraph.addCayley S = ⊤ := by
  by_contra hne
  obtain ⟨e⟩ := id hfix
  have hF := fp_of_fixed h0 hs e
  obtain ⟨c, hc0, hcS⟩ : ∃ c : A, c ≠ 0 ∧ c ∉ S := by
    by_contra hcon
    push_neg at hcon
    apply hne
    ext x y
    rw [cayley_adj_iff S h0 hs, SimpleGraph.top_adj]
    constructor
    · rintro h rfl; simp [h0] at h
    · intro hxy; exact hcon _ (sub_ne_zero.mpr (Ne.symm hxy))
  have hS : S.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hS
    have hirr : ∀ D : Set A, Irr S D := by
      intro D v hv
      refine ⟨v, ?_⟩
      ext x
      simp only [hS, Set.mem_inter_iff, mem_sh, Set.mem_insert_iff, sub_eq_zero,
        Set.mem_empty_iff_false, or_false, Set.mem_singleton_iff]
      constructor
      · exact fun h => h.1
      · rintro rfl; exact ⟨rfl, hv⟩
    have hIR : ∀ D, IR S D ↔ D = Set.univ := by
      intro D
      constructor
      · intro h
        exact Set.eq_of_subset_of_ncard_le (Set.subset_univ D) (h.2 _ (hirr _))
      · rintro rfl
        exact ⟨hirr _, fun E _ => Set.ncard_le_ncard (Set.subset_univ E)⟩
    have h1 : Nat.card {D : Set A // IR S D} = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun X Y => Subtype.ext (((hIR _).mp X.2).trans ((hIR _).mp Y.2).symm)⟩,
        ⟨⟨_, (hIR _).mpr rfl⟩⟩⟩
    rw [hF.card] at h1
    have : Subsingleton A := (Nat.card_eq_one_iff_unique.mp h1).1
    exact hc0 (Subsingleton.elim _ _)
  obtain ⟨s, hsS⟩ := hS
  obtain ⟨D, hD, hfree, hall⟩ := free_orbit h0 hs hF ⟨s, hsS⟩
  have hcl := closure_eq_top h0 hs hF ⟨s, hsS⟩ hD hfree hall
  -- the translations realising slides out of `D`
  set T : Set A := {t | Slide S D (sh t D)} with hTdef
  have hT0 : (0 : A) ∉ T := by
    rintro ⟨u, v, h1, -, -⟩
    rw [sh_zero, Set.diff_self] at h1
    exact (Set.singleton_nonempty u).ne_empty h1.symm
  have slide_shift : ∀ a b : A, Slide S (sh a D) (sh b D) ↔ b - a ∈ T := by
    intro a b
    constructor
    · intro h
      have := slide_sh h (-a)
      rwa [sh_neg_sh, sh_sh, neg_add_eq_sub] at this
    · intro h
      have := slide_sh h a
      rwa [sh_sh, add_sub_cancel] at this
  have hTs : ∀ t, t ∈ T ↔ -t ∈ T := by
    have key : ∀ t, t ∈ T → -t ∈ T := by
      intro t ht
      have h1 : Slide S (sh 0 D) (sh t D) := by rw [sh_zero]; exact ht
      have := (slide_shift t 0).mp (slide_symm h0 hs h1)
      simpa using this
    exact fun t => ⟨key t, fun h => by simpa using key _ h⟩
  let f : A → {X : Set A // IsIRSet (SimpleGraph.addCayley S) X} :=
    fun a => ⟨sh a D, (isIR_iff h0 hs _).mpr (IR_sh hD a)⟩
  have hfbij : Function.Bijective f := by
    constructor
    · intro a b hab
      have h1 : sh a D = sh b D := congrArg Subtype.val hab
      have h2 := congrArg (sh (-b)) h1
      rw [sh_neg_sh, sh_sh] at h2
      have h3 := hfree _ h2
      rwa [neg_add_eq_sub, sub_eq_zero] at h3
    · intro X
      obtain ⟨a, ha⟩ := hall X.1 ((isIR_iff h0 hs _).mp X.2)
      exact ⟨a, Subtype.ext ha.symm⟩
  let φ : SimpleGraph.addCayley T ≃g irGraph (SimpleGraph.addCayley S) :=
    { toEquiv := Equiv.ofBijective f hfbij
      map_rel_iff' := by
        intro a b
        simp only [Equiv.ofBijective_apply]
        rw [irAdj_iff h0 hs, cayley_adj_iff T hT0 hTs]
        exact slide_shift a b }
  let ψ : SimpleGraph.addCayley S ≃g SimpleGraph.addCayley T := e.trans φ.symm
  have hTcl : AddSubgroup.closure T = ⊤ := by
    rw [← cay_connected_iff hT0 hTs, ← ψ.connected_iff, cay_connected_iff h0 hs]
    exact hcl
  have hloss : ∀ t ∈ T, (D \ sh t D).ncard = 1 := by
    rintro t ⟨u, v, h1, -, -⟩
    rw [h1, Set.ncard_singleton]
  have hn3 : 3 ≤ Nat.card A := by
    have hs0 : s ≠ 0 := fun h => h0 (h ▸ hsS)
    have hcs : c ≠ s := fun h => hcS (h ▸ hsS)
    have h3 : ({0, c, s} : Set A).ncard = 3 :=
      Set.ncard_eq_three.mpr ⟨0, c, s, hc0.symm, hs0.symm, hcs, rfl⟩
    rw [← h3]
    exact (Set.ncard_le_ncard (Set.subset_univ _)).trans (Set.ncard_univ A).le
  have hk2 := two_le_ncard hs hc0 hcS hD
  have hkn := ncard_add_two_le h0 hs hsS hn3 hD.1
  obtain ⟨t, hTt, hgen⟩ := lemma4 D T hTcl hTs hloss hk2 hkn
  have hn4 : 4 ≤ Nat.card A := by omega
  haveI : NeZero (Nat.card A) := ⟨by omega⟩
  obtain ⟨χ⟩ := cyclic_iso t hgen
  have χ' : SimpleGraph.addCayley ({1, -1} : Set (ZMod (Nat.card A))) ≃g
      SimpleGraph.addCayley T := by
    rw [hTt]; exact χ
  exact cycle_not_fixed _ hn4 (fixed_of_iso (ψ.trans χ'.symm) ⟨e⟩)



variable {G}

lemma top_ir [Nonempty V] (D : Set V) :
    IsIRSet ⊤ D ↔ D.ncard = 1 := by
  have single (E : Set V) : Irredundant ⊤ E ↔ ∀ x ∈ E, E = {x} := by
    have closed (w : V) : insert w ((⊤ : SimpleGraph V).neighborSet w) = Set.univ := by
      ext x
      simp [eq_comm, or_not]
    simp only [Irredundant, closed, Set.univ_inter]
    simp
  have bound (E : Set V) (h : Irredundant ⊤ E) : E.ncard ≤ 1 := by
    rcases E.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · simp
    rw [(single E).mp h x hx]
    simp
  constructor
  · intro h
    obtain ⟨x⟩ := ‹Nonempty V›
    exact le_antisymm (bound D h.1) (by simpa using h.2 {x} ((single _).mpr (by simp)))
  · intro h
    obtain ⟨x,rfl⟩ := Set.ncard_eq_one.mp h
    exact ⟨(single _).mpr (by simp), by simpa using bound⟩

lemma top_fixed [Nonempty V] : FixedPoint (⊤ : SimpleGraph V) := by
  let f : V → {D : Set V // IsIRSet ⊤ D} := fun x => ⟨{x}, (top_ir _).mpr (by simp)⟩
  have bij : Function.Bijective f := by
    constructor
    · intro x y h
      simpa [f] using congrArg Subtype.val h
    · rintro ⟨D,h⟩
      obtain ⟨x,rfl⟩ := Set.ncard_eq_one.mp ((top_ir D).mp h)
      exact ⟨x,rfl⟩
  refine ⟨⟨Equiv.ofBijective f bij, ?_⟩⟩
  intro x y
  change (irGraph ⊤).Adj (f x) (f y) ↔ x ≠ y
  refine ⟨fun h e => h.ne (congrArg f e), fun h => ⟨x,y,?_,?_,h⟩⟩
  · change ({x} : Set V) \ {y} = {x}
    ext z
    simp
    grind
  · change ({y} : Set V) \ {x} = {y}
    ext z
    simp
    grind

lemma bottom_card : Nat.card {D : Set V // IsIRSet ⊥ D} = 1 := by
  have hu : IsIRSet (⊥ : SimpleGraph V) Set.univ := by
    refine ⟨fun v _ => ⟨v, by simp⟩, fun E _ => Set.ncard_le_ncard (Set.subset_univ E)⟩
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨fun x y => ?_⟩, ⟨⟨_,hu⟩⟩⟩
  have full (z : {D : Set V // IsIRSet ⊥ D}) : z.val = Set.univ :=
    Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (z.property.2 _ hu.1)
  exact Subtype.ext ((full x).trans (full y).symm)

/-- **Partial result** (proof.md). Let `A` be a finite abelian group and `S ⊆ A \ {0}` with
`S = -S`; the Cayley graph `addCayley S` has `x ~ y` iff `y - x ∈ S`. Then it is isomorphic to
its IR-graph if and only if it is complete.

Covered: every finite abelian Cayley graph (hence every circulant), connected or not.
Not covered: graphs that are not Cayley graphs of a finite abelian group (e.g. non-vertex-
transitive graphs, or Cayley graphs only of nonabelian groups). For those, Mynhardt–Roux
Problem 5 remains open. -/
theorem main_theorem {A : Type*} [Finite A] [AddCommGroup A] (S : Set A)
    (h0 : 0 ∉ S) (hs : ∀ a : A, a ∈ S ↔ -a ∈ S) :
    FixedPoint (SimpleGraph.addCayley S) ↔ SimpleGraph.addCayley S = ⊤ := by
  constructor
  · intro h
    exact main_forward S h0 hs h
  · intro h
    rw [h]
    exact top_fixed

/-! ## Sanity lemmas -/

/-- (a) The hypotheses are satisfiable by a noncomplete graph: the 4-cycle `C₄ = Cay(ℤ/4, {±1})`. -/
lemma hypotheses_satisfiable :
    (0 : ZMod 4) ∉ ({1, 3} : Set (ZMod 4)) ∧
      (∀ a : ZMod 4, a ∈ ({1, 3} : Set (ZMod 4)) ↔ -a ∈ ({1, 3} : Set (ZMod 4))) ∧
      SimpleGraph.addCayley ({1, 3} : Set (ZMod 4)) ≠ ⊤ := by
  refine ⟨by decide, by decide, fun h => ?_⟩
  have ha := (cayley_adj_iff ({1,3} : Set (ZMod 4)) (by decide) (by decide) 0 2)
  rw [h] at ha
  exact (by decide : (2 : ZMod 4) - 0 ∉ ({1,3} : Set _)) (ha.mp (by exact show (0 : ZMod 4) ≠ 2 by decide))

/-- (a) The hypotheses are also satisfiable by a complete graph: `K₃ = Cay(ℤ/3, {1, 2})`. -/
lemma hypotheses_satisfiable_complete :
    (0 : ZMod 3) ∉ ({1, 2} : Set (ZMod 3)) ∧
      (∀ a : ZMod 3, a ∈ ({1, 2} : Set (ZMod 3)) ↔ -a ∈ ({1, 2} : Set (ZMod 3))) ∧
      SimpleGraph.addCayley ({1, 2} : Set (ZMod 3)) = ⊤ := by
  refine ⟨by decide, by decide, ?_⟩
  ext x y
  rw [cayley_adj_iff _ (by decide) (by decide), SimpleGraph.top_adj]
  revert x y
  decide

/-- (b) results.md, order 0: the only IR-set is `∅`, so the IR-graph has one vertex. -/
lemma empty_order :
    Nat.card {D : Set (Fin 0) // IsIRSet ⊥ D} = 1 := bottom_card

/-- (b) results.md, order 0: the empty graph is not a fixed point. -/
lemma empty_not_fixed : ¬ FixedPoint (⊥ : SimpleGraph (Fin 0)) := by
  rintro ⟨e⟩
  have h := Nat.card_congr e.toEquiv
  rw [empty_order] at h
  simp at h

/-- (b) results.md: complete graphs are fixed points, with singleton IR-sets (order 2). -/
lemma complete_two :
    FixedPoint (⊤ : SimpleGraph (Fin 2)) ∧
      ∀ D : Set (Fin 2), IsIRSet ⊤ D ↔ D.ncard = 1 := ⟨top_fixed, top_ir⟩

/-- (b) results.md: complete graphs of every positive order are fixed points. -/
lemma complete_fixed (n : ℕ) (hn : 0 < n) : FixedPoint (⊤ : SimpleGraph (Fin n)) := by
  let : NeZero n := ⟨hn.ne'⟩
  exact top_fixed

/-- (b) results.md, order 2: the unique noncomplete graph is not a fixed point. -/
lemma edgeless_two : ¬ FixedPoint (⊥ : SimpleGraph (Fin 2)) := by
  rintro ⟨e⟩
  have h := Nat.card_congr e.toEquiv
  rw [bottom_card] at h
  simp at h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
lemma four_bound (D : Set (ZMod 4)) :
    Irredundant (SimpleGraph.addCayley ({1, 3} : Set (ZMod 4))) D ↔ D.ncard ≤ 2 := by
  let P := fun (F : Finset (ZMod 4)) =>
    ∀ v ∈ F, ∃ w : ZMod 4, ∀ x : ZMod 4,
      ((x = w ∨ x - w ∈ ({1,3} : Set (ZMod 4))) ∧ x ∈ F ↔ x = v)
  have check : ∀ F ∈ (Finset.univ : Finset (ZMod 4)).powerset, P F ↔ F.card ≤ 2 := by
    unfold P
    decide +kernel
  classical
  have h := check D.toFinset (Finset.mem_powerset.mpr (Finset.subset_univ _))
  rw [← Set.ncard_eq_toFinset_card'] at h
  simp only [P, Set.mem_toFinset] at h
  simpa only [Irredundant, Set.ext_iff, Set.mem_inter_iff, Set.mem_insert_iff,
    SimpleGraph.mem_neighborSet,
    cayley_adj_iff ({1, 3} : Set (ZMod 4)) (by decide) (by decide),
    Set.mem_singleton_iff] using h

/-- (b) proof.md Lemma 2 / results.md order 4: `C₄` has exactly six IR-sets (all pairs). -/
lemma c4_irSets :
    Nat.card {D : Set (ZMod 4) // IsIRSet (SimpleGraph.addCayley ({1, 3} : Set (ZMod 4))) D}
      = 6 := by
  classical
  let U := (Finset.univ : Finset (ZMod 4)).powersetCard 2
  have mem (D : Set (ZMod 4)) :
      IsIRSet (SimpleGraph.addCayley ({1,3} : Set (ZMod 4))) D ↔ D.ncard = 2 := by
    simp only [IsIRSet, four_bound]
    constructor
    · intro h
      have hp := Set.ncard_pair (show (0 : ZMod 4) ≠ 1 by decide)
      exact le_antisymm h.1 (hp.ge.trans (h.2 {0, 1} hp.le))
    · intro h
      rw [h]
      exact ⟨le_rfl, fun _ hE => hE⟩
  have hu (F : Finset (ZMod 4)) : F ∈ U ↔ F.card = 2 := by
    simp [U]
  let e : {D : Set (ZMod 4) // IsIRSet (SimpleGraph.addCayley ({1,3} : Set (ZMod 4))) D} ≃
      {F // F ∈ U} :=
    { toFun := fun D => ⟨D.val.toFinset, (hu _).mpr (by
        rw [← Set.ncard_eq_toFinset_card']; exact (mem _).mp D.property)⟩
      invFun := fun F => ⟨↑F.val, (mem _).mpr (by
        rw [Set.ncard_coe_finset]; exact (hu _).mp F.property)⟩
      left_inv := fun D => Subtype.ext (by simp)
      right_inv := fun F => Subtype.ext (by simp) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard]
  simp [ZMod.card]
  decide

/-- (b) results.md order 4: `C₄` is not a fixed point. -/
lemma c4_not_fixed :
    ¬ FixedPoint (SimpleGraph.addCayley ({1, 3} : Set (ZMod 4))) := by
  rw [main_theorem _ (by decide) (by decide)]
  exact hypotheses_satisfiable.2.2

/-- (b) results.md order 5 / proof.md Lemma 5: `C₅` is not a fixed point. -/
lemma c5_not_fixed :
    ¬ FixedPoint (SimpleGraph.addCayley ({1, 4} : Set (ZMod 5))) := by
  rw [main_theorem _ (by decide) (by decide)]
  intro h
  have ha := cayley_adj_iff ({1,4} : Set (ZMod 5)) (by decide) (by decide) 0 2
  rw [h, SimpleGraph.top_adj] at ha
  revert ha
  decide

end P041
