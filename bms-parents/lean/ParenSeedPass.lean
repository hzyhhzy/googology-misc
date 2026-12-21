import ParenPlantAt
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


theorem Sown.watched (v : Sown P 0) : Watched P id :=
  ⟨fun _ _ h => .start _ h,fun _ _ _ h _ => h,fun _ p h => (v p h).watch⟩

variable [R : Rank h]

theorem seedPass_spec (v : Sown P a) (mp : P.Marked) :
    let Q := seedPass a P
    Q.Marked ∧ P ≈ʳ Q ∧ Q.n=P.n+P.surplus a ∧ Sown Q 0 := by
  induction a generalizing P with
  | zero => exact ⟨mp,.refl _,rfl,v⟩
  | succ a ih =>
    obtain ⟨m,e,l,u,c⟩ := plantAt_spec v mp (Nat.succ_pos a) _ rfl
    rw [Nat.add_sub_cancel] at u
    obtain ⟨my,r,n,s⟩ := ih u m
    have eq := surplus_congr (a:=a) (fun _ p h => c p (by omega))
    rw [seedPass]
    exact ⟨my,e.trans r,by rw [n,l,eq,surplus];omega,s⟩

theorem Marked.seed_spec (mp : P.Marked) :
    P.seed.Marked ∧ P ≈ʳ P.seed ∧ P.seed.n=P.n+P.surplus (P.n-1) ∧ Sown P.seed 0 := by
  apply seedPass_spec _ mp
  intro i hi n
  left;intro j _ h l;omega

theorem Marked.seed_size (mp : P.Marked) :
    P.seed.n≤P.n+(P.n-1)*(h-1) ∧ (0<h → P.seed.n-1≤(P.n-1)*h) := by
  rw [mp.seed_spec.2.2.1]
  have q := P.surplus_le (P.n-1)
  refine ⟨by omega,?_⟩
  intro hh
  have e := Nat.mul_sub (P.n-1) h 1
  rw [Nat.mul_one] at e
  have l := Nat.mul_le_mul_left (P.n-1) (show 1≤h from hh)
  rw [Nat.mul_one] at l;omega

theorem Marked.seed_watch (mp : P.Marked) : Watched P.seed id := mp.seed_spec.2.2.2.watched

end BM.Table
