import HardyGM.FlexTicket

namespace SCG.Hardy
open scoped Classical
noncomputable section
open Upper Buchholz GraphMinor GraphMinor.GM04 GraphMinor.GM18
open SCG.GMT TreesOf Costs GraphMinor.Surface
namespace Flex
open PaintCost.Wallet

variable {j k c i m n d : ℕ} {P : Frame j} {Q : Frame k}
  {I J α β Ω Φ : Type} [Preorder Ω] [Preorder Φ]
  {F G : Fare} {w : Lane} {A : Motion Ω} {V : Motion Φ}
  {D : Family P I} {M : P.Pt → ℕ} {time z L : I → ℕ}
  {Y U : Family P (Stamped Ω)} {value h : Stamped Ω → ℕ}
  {s : P.Pt} {a : O} {q : Ω} {x : I}

open Halls Halls.Marked Set
variable {r b e : ℕ} {𝓕 𝓗 𝓚 : ℕ → Set (Form α β)}
    {H : I → Patchwork Ω α β} {J₀ : I → Set β}
    {T : Stock P A} {T' : Stock P V}

open GraphMinor.GM20 GraphMinor.GM10 Hypergraph

def listAt (x : Stamped (GM20.Bag Ω m)) (v : EdgeCode m) : Stamped (List Ω) :=
  (x.1,x.2 v)

def weightAt (value : Stamped Ω → ℕ) (x : Stamped (GM20.Bag Ω m)) (v : EdgeCode m) :=
  wordPrice value (Stamped.word (listAt x v))

def wordMax (value : Stamped Ω → ℕ) (x : Stamped (GM20.Bag Ω m)) :=
  (finite_univ (α := EdgeCode m)).toFinset.sup (weightAt value x)

def collected (Y : Family P (Stamped Ω)) (m : ℕ) : Family P (Stamped (GM20.Bag Ω m)) where
  on s x := ∀ v, ∀ a ∈ x.2 v, Y.on s (x.1,a)
  grow e u := fun _ _ k => Y.grow e (u _ _ k)

def bagComp (v : EdgeCode m) (x y : Stamped (GM20.Bag Ω m)) :=
  List.SublistForall₂ (· ≤ ·) (x.2 v) (y.2 v)

theorem bag_paid (v : Shown P M w.start c) (l : j+1 ≤ w.top) (p : 1 ≤ c)
    (b : codeCount m ≤ k) (y : Posted w c Y (Stamped.rel (· ≤ ·)) M i value) :
    Posted w c (collected Y m) (Stamped.rel (· ≤ ·)) M (i+(3+k))
      (fun x => wordMax value x+8*k) := by
  have a := Posted.words v l p y
  have u (e : EdgeCode m) :
      Posted w c (collected Y m) (Records (bagComp e) Prod.fst) M (i+3) (wordMax value) := by
    refine a.rename (fun x => Stamped.word (listAt x e)) ?_ ?_ ?_
    · intro s x d z r
      obtain ⟨_,m,rfl⟩ := List.mem_map.mp r
      exact d e _ m
    · intro s x _
      exact Finset.le_sup (f := weightAt value x) (b := e) (by simp)
    intro s x y _ _ z
    exact Or.imp Halls.subseq id (Stamped.words (listAt x e) (listAt y e) z)
  rw [← Nat.add_assoc]
  exact Posted.meet_all v ((Nat.le_succ _).trans l)
    (u (True,∅,∅,∅)) u ((code_card _).le.trans b) (fun _ _ _ a => a)

def bagAt (Y : Family P (Stamped Ω)) (value : Stamped Ω → ℕ) (t l z m : ℕ) :
    Family P (GM20.Bag Ω m) where
  on s x := (bagSupply (permit Y value t l) m).on s x ∧ ∀ e, (x e).length ≤ z
  grow h u := ⟨(bagSupply _ _).grow h u.1,u.2⟩

theorem bag_entry {v t l : ℕ} {H : Patchwork Ω α β} (m : ℕ)
    (r : uses (permit Y value t l) s H) (p : H.G.edgeSet.ncard ≤ v) :
    (bagAt Y value t l v m).on s (GM20.bag m H) := by
  refine ⟨bag_on m r,?_⟩
  intro e
  simp only [GM20.bag,edgesOfCode,List.length_map,Finset.length_toList]
  exact (Finset.card_filter_le ..).trans
    ((Set.ncard_eq_toFinset_card _ H.G.edgeSet_finite).ge.trans p)

theorem bag_charge {v t l : ℕ} {x : GM20.Bag Ω m}
    (a : (bagAt Y value t l v m).on s x) (u : 0 < l) (b : k ≤ v) :
    (collected Y m).on s (t,x) ∧
      (wordMax value (t,x)+8*k)+5 ≤ weight v*l := by
  refine ⟨fun e y g => (a.1 _ _ g).1,?_⟩
  have upper : wordMax value (t,x) ≤ 3^v*(l+3*v+21) := by
    apply Finset.sup_le
    intro e _
    have len : (Stamped.word (listAt (t,x) e)).length ≤ v := by
      simp only [Stamped.word,listAt,List.length_map]
      exact a.2 _
    refine (word_weight (f := value) len (d := l) ?_).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) len))
    intro z h
    obtain ⟨y,q,rfl⟩ := List.mem_map.mp h
    exact (a.1 _ _ q).2
  have r : l+3*v+21 ≤ (3*v+22)*l := by
    have := Nat.le_mul_of_pos_right (3*v+21) u
    rw [show 3*v+22 = 3*v+21+1 by omega,Nat.add_mul,one_mul]
    omega
  refine le_trans ?_ (Nat.mul_le_mul_right l (weight_bound v))
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc]
  have h := Nat.mul_le_mul_left (3^v) r
  have i := Nat.le_mul_of_pos_right (8*v) u
  omega

#print axioms bag_paid
#print axioms bag_charge

end Flex
end
end SCG.Hardy
