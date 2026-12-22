import HardyGM.FlexMany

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

def reserve (M : P.Pt → ℕ) : P.Pt → ℕ := fun s => M s+1

def push (x : Stamped Ω) : Stamped (WithBot Ω) := (x.1,↑x.2)

def padded (U : Family P (Stamped Ω)) : Family P (Stamped (WithBot Ω)) where
  on s x := ∀ a : Ω, ↑a = x.2 → U.on s (x.1,a)
  grow e u := fun _ l => U.grow e (u _ l)

def padPrice (h : Stamped Ω → ℕ) (z : Stamped (WithBot Ω)) : ℕ :=
  z.2.elim' 0 fun x => h (z.1,x)

theorem after_bottom {s : P.Pt} {l : List (Stamped (WithBot Ω))} {t : ℕ} (d : ℕ) :
    Sized (padded U) (Stamped.rel (· ≤ ·)) Λ M (padPrice h) s ((t,⊥)::l) 0 d := by
  refine Sized.mk Hull.zero (Short.zero _) ?_
  intro s' x e m r
  exact (r _ (List.mem_cons_self ..) (Or.inl bot_le)).elim

theorem pad_size {s : P.Pt} {a : O} {d : ℕ} {l : List (Stamped Ω)}
    (b : Sized U (Stamped.rel (· ≤ ·)) Λ M h s l a d) :
    Sized (padded U) (Stamped.rel (· ≤ ·)) Λ (reserve M) (padPrice h)
      s (l.map push) (1+a) (d+1) := by
  refine Sized.mk ((Hull.one (Ω_pos _)).add b.name)
    ((Short.unit _).add b.size) ?_
  rintro s' ⟨t,y⟩ e m r
  cases y with
  | bot => exact ⟨0,zero_lt_one.trans_le le_self_add,after_bottom _⟩
  | coe y =>
    have p : Fresh (Stamped.rel (· ≤ ·)) l (t,y) := by
      intro x u q
      exact r _ (List.mem_map_of_mem u)
        (Or.imp (fun g => WithBot.coe_le_coe.mpr g) id q)
    obtain ⟨a',v,z⟩ := b.step e (m y rfl) p
    refine ⟨1+a',add_lt_add_right v _,(pad_size z).more ?_⟩
    change max d (M s') + h (t,y)+1 ≤ max (d+1) (M s'+1)+h (t,y)
    omega
termination_by a
decreasing_by exact v

theorem padded_meter (u : Metered U (Stamped.rel (· ≤ ·)) M 0 h a) :
    Metered (padded U) (Stamped.rel (· ≤ ·)) (reserve M) 0 (padPrice h) (1+a) :=
  ⟨Ω_principal _ (one_lt_k _) u.small,fun s => pad_size (u.rate s)⟩

theorem small_add (v : a ≤ Ω₃) : 1+a ≤ Ω₃ :=
  (add_le_add_right v _).trans ((Ω_principal _).add_eq_right (one_lt_k 2)).le

variable {R : I → I → Prop} {f : I → ℕ} {l : List I} {γ : O}

theorem unreserve {s : P.Pt} {l : List I} {a : O} {d : ℕ} (p : Sized D R γ (reserve M) f s l a d) :
    Sized D R γ M (fun x => f x+1) s l a d := by
  refine Sized.mk p.name p.size ?_
  intro s' x t m e
  obtain ⟨b,v,r⟩ := p.step t m e
  exact ⟨b,v,(unreserve r).more (by unfold reserve;omega)⟩
termination_by a
decreasing_by exact v

theorem unpost (g : j ≤ w.top) (p : Posted w c D R (reserve M) i f) :
    Posted w c D R M (i+1) (fun x => f x+1) := by
  intro s
  obtain ⟨a,v,b⟩ := p s
  refine ⟨a,v,(unreserve b).relax ?_ (w.monotone (Nat.le_succ _))
    (fun _ => le_rfl) (fun _ => le_rfl)⟩
  have := w.setup_next c i g
  unfold reserve
  omega

#print axioms padded_meter
#print axioms unpost

end Flex
end
end SCG.Hardy
