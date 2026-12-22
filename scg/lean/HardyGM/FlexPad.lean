import HardyGM.FlexBottom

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

def Stock.padded (T : Stock P A) : Stock P (Marked.above A) where
  main := Flex.padded T.main
  hot := Flex.padded T.hot
  price x := padPrice T.price x+9
  toll := padPrice T.toll

theorem pad_paid (y : Posted w c Y (Stamped.rel (· ≤ ·)) M i value)
    (v : Shown P M w.start c) (l : j ≤ w.top) (d : 1 ≤ c) :
    Posted w c (padded Y) (Stamped.rel (· ≤ ·)) M (i+2)
      (fun x => padPrice value x + 9) := by
  have u := Posted.finite (i := i) v l (by simpa using d : Fintype.card Unit ≤ c)
    (allOf P Unit) Eq (fun _ => rfl)
  have z := Posted.sum v l (Posted.up y (Nat.le_succ _)) u
  refine z.represent (fun x a => Sum.elim push (fun _ => (x.1,⊥)) a = x) ?_ ?_
  · rintro s ⟨t,x⟩ e
    cases x with
    | bot => exact ⟨.inr (),trivial,rfl,le_rfl⟩
    | coe x => exact ⟨.inl (t,x),e _ rfl,rfl,
        Nat.add_le_add_left (by decide : 5 ≤ 9) _⟩
  rintro x y _ _ p q (b|b)
  · change push _ = x at p
    change push _ = y at q
    rw [← p,← q]
    exact Or.imp (fun u => WithBot.coe_le_coe.mpr u) id b
  have e : (⊥ : WithBot Ω) = x.2 := congrArg Prod.snd p
  exact .inl (show x.2 ≤ y.2 from e ▸ bot_le)

theorem pad_in {t r : ℕ} {x : WithBot Ω} :
    (permit (padded U) (padPrice h) t r).on s x ↔
      (permit U h t r).bottom.on s x := by
  cases x with
  | bot =>
    exact ⟨fun _ _ e => False.elim (WithBot.coe_ne_bot e),
      fun _ => ⟨fun _ e => False.elim (WithBot.coe_ne_bot e),Nat.zero_le _⟩⟩
  | coe x =>
    constructor
    · intro b y e
      cases WithBot.coe_inj.mp e
      exact ⟨b.1 _ rfl,b.2⟩
    intro b
    exact ⟨fun y e => (b y e).1,(b x rfl).2⟩

theorem Funds.padded (u : Funds T w c M i) (v : Shown P M w.start c) (l : j ≤ w.top)
    (d : 1 ≤ c) : Funds T.padded w c (reserve M) (i+2) := by
  obtain ⟨a,b,r⟩ := u.meter
  refine ⟨u.stage.trans (w.monotone (Nat.le_add_right ..)),above_compat u.compat,
    (pad_paid u.paid v l d).relax le_rfl le_rfl (fun _ => Nat.le_succ _) (fun _ => le_rfl),
    ⟨1+a,small_add b,padded_meter r⟩,fun _ _ _ _ _ => trivial,?_⟩
  intro t k s x b
  have y := pad_in.mp b
  cases x with
  | bot =>
    exact ⟨Equiv.swap 0 1,Or.inl rfl,pad_in.mpr (fun _ e => False.elim (WithBot.coe_ne_bot e))⟩
  | coe x =>
    obtain ⟨p,g,h⟩ := u.flip _ _ _ _ (y x rfl)
    refine ⟨p,g,pad_in.mpr (fun z e => ?_)⟩
    have q : z = A.act p x := WithBot.coe_inj.mp e
    exact q.symm ▸ h

theorem reserved (v : Ready F P M w c) : Ready F P (reserve M) w c :=
  ⟨⟨v.seen.ctrl,fun s => (v.seen.short s).more (Nat.add_le_add_right (Nat.le_succ _) _)⟩,
    v.room,v.start,v.seed⟩

#print axioms Funds.padded

end Flex
end
end SCG.Hardy
