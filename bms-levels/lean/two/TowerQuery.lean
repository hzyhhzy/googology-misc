import TowerSegment
namespace BM.Table.Tower
set_option autoImplicit false
variable {a b c d i j k l n p q r s t u v x y z : Nat} {P Q D E A B X Y Z : Table 2}

/-- offset, incoming parent, incoming level, width, one-based local index. -/
abbrev Reader := Nat → Nat → Nat → Nat → Nat → Cell

def seed : Reader := fun off a d _ i =>
  if i=1 then low a d else high (off+1) (d+1)

def quad (read : Reader) : Reader := fun off a d w i =>
  let b := (w-1)/4
  let t := (i-1)/b
  let u := anchor off a b t
  if t=4 then low u (d+t)
  else read (off+t*b) u (d+t) b (i-t*b)

def frame (read : Reader) : Reader := fun off a d w i =>
  if i≤2 then seed off a d w i
  else read (off+2) (off+2) (d+2) (w-2) (i-2)

def stages : Nat → Reader
  | 0 => seed
  | k+1 => frame (quad (stages k))

def Plan.column (C : Plan) (i : Nat) : Cell :=
  let pass := quad (stages C.k)
  (if C.outer then pass else frame pass) 0 0 0 C.width i

def Reads (f : Reader) (P : Table 2) : Prop :=
  ∀ ⦃i⦄, 0<i → i≤P.n → ∀ off a d, view P off a d i=f off a d P.n i

theorem one_high (z : P.p i r=1) : P.depth i r=1 := by
  rw [depth_next (show P.p i r≠0 by omega),z,depth_zero (lone P _)]

theorem seed_ok (h : ∀ ⦃i r⦄, 1<i → i≤P.n → 0<r → r≤2 → P.p i r=1) :
    Reads seed P := by
  intro i hi hi' off a d
  by_cases eq : i=1
  · rw [eq,root];simp [seed]
  have f := h (by omega : 1<i) hi' Nat.one_pos (by decide)
  have g := h (by omega : 1<i) hi' (by decide : 0<2) (by decide)
  rw [view,seed,if_neg eq,if_neg eq,one_high f,one_high g,f,g,
    move_ge Nat.one_pos,Nat.add_comm 1 off,Nat.add_comm 1 d]
  rfl

theorem quad_ok {f : Reader} (p : Tree P) (u : Reads f P) :
    Reads (quad f) (blocks P 4) := by
  intro i hi hi' off a d
  rw [lookup p hi hi',quad,blocks_n,Nat.add_sub_cancel,
    Nat.mul_div_cancel_left _ (by decide : 0<4)]
  rw [blocks_n] at hi'
  obtain ⟨_,hp,le,_,_⟩ := partition p.pos hi hi'
  rw [u hp le]

theorem frame_ok {f : Reader} (p : Tree P) (u : Reads f P) :
    Reads (frame f) (glue pair P 2) := by
  intro i hi hi' off a d
  rw [glue_n,pair_n] at hi'
  rw [frame]
  by_cases le : i≤2
  · rw [if_pos le,left _ _ _ _ (show i≤pair.n from le)]
    have z : Reads seed pair := by
      apply seed_ok
      intro j r hj hj' _ hr
      rw [pair_n] at hj'
      rw [show j=2 by omega]
      unfold pair
      rw [diag_p (by decide) hr]
    exact z hi le _ _ _
  have hp : 0<i-2 := by omega
  have l : i-2≤P.n := by omega
  have step := right p (by decide : 0<2) (by decide : 2≤pair.n) hp l off a d
  have second : pair.depth 2 1=1 := one_high (by decide)
  rw [pair_n,show 2+(i-2)=i by omega,second,u hp l] at step
  rw [if_neg le,glue_n,pair_n,Nat.add_sub_cancel_left]
  exact step

theorem stages_ok (l : 2≤b) (k : Nat) : Reads (stages k) (dst b k) := by
  induction k with
  | zero => exact seed_ok (fun _ _ h t v w => star_at h t v w)
  | succ k ih =>
    have p := (dst_crown l k).tree
    exact frame_ok (blocks_tree p 4) (quad_ok p ih)

theorem column_ok {C : Plan} (w : C.Valid) (hi : 0<i) (le : i≤C.width) :
    C.column i =
    ⟨C.output.p i 1,C.output.p i 2,C.output.depth i 1,C.output.depth i 2⟩ := by
  rw [←standalone,Plan.column,←Plan.output_n]
  rw [←Plan.output_n] at le
  have p := (dst_crown w C.k).tree
  have pass := quad_ok p (stages_ok w C.k)
  unfold Plan.output at le ⊢
  split <;> rename_i e
  · rw [if_pos e] at le
    exact (pass hi le _ _ _).symm
  rw [if_neg e] at le
  exact (frame_ok (blocks_tree p 4) pass hi le _ _ _).symm

end BM.Table.Tower
