import ParenClamp
/-!
A change of background with the index map continued by
a translation even past the current last column. This lets
the same map act on prefixes of different lengths.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

structure Chart (X U : Table h) (a k : Nat) (f : Nat → Nat) : Prop
    extends Rebase X U a (a+k) f where
  shift : ∀ ⦃i⦄, a<i → f i=i+k

theorem Rebase.chart (w : Rebase X U a (a+k) f) : Chart X U a k (retarget a (a+k) f) := by
  have eq : ∀ j, j≤X.n → retarget a (a+k) f j=f j := by
    intro j hj
    by_cases h : j≤a
    · exact retarget_old h _ _
    rw [retarget_new (by omega : a<j),w.place (by omega) hj]
  refine ⟨⟨w.toEmb.congr eq,w.source,by rw [eq _ w.source];exact w.front,w.length,?_,?_⟩,?_⟩
  · intro i hi _;exact retarget_new hi _ _
  · intro i hi hu r hr;rw [eq _ hu,w.exact hi hu _ hr,eq _ (Nat.le_trans (X.le _ _) hu)]
  intro i hi;rw [retarget_new hi];omega

namespace Chart
theorem len (w : Chart X U a k f) : U.n=X.n+k := by have := w.length;omega
theorem outside (w : Chart X U a k f) (hi : a<i) (hu : i≤X.n) (hr : 0<r) :
    U.p (i+k) r=f (X.p i r) := by rw [←w.shift hi,w.exact hi hu _ hr]
theorem root (w : Chart X U a k f) (l : X.Live) (ha : a<X.root) :
    U.root=X.root+k := by rw [←w.root_eq (Nat.lt_trans ha l.lt) l,w.shift ha]
theorem width (w : Chart X U a k f) (l : X.Live) (ha : a<X.root) :
    U.w=X.w := by unfold Table.w;rw [w.len,w.root l ha];omega

theorem through (w : Chart X U a k f) (hi : a≤i) (hu : i ≤ X.n) :
    Rebase X U i (i+k) f := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_right_comm a u k]
  exact w.toRebase.advance hu

theorem frontAt (w : Chart X U a k f) (hi : a≤i) (hu : i ≤ X.n) :
    Chart (X.take i) (U.take (i+k)) a k f := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_right_comm a u k]
  exact ⟨w.toRebase.cut hu,fun _ hi => w.shift hi⟩

theorem common (w : Chart X U a k f) (v : Chart Y V a k f)
    (bg : U.take (a+k)=V.take (a+k)) (old : X.take i=Y.take i)
    (lo : a≤i) (hi : i ≤ X.n) (hu : i ≤ Y.n) :
    U.take (i+k)=V.take (i+k) := by
  have x := (w.frontAt lo hi).toRebase
  have y := (v.frontAt lo hu).toRebase
  rw [old] at x
  apply x.unique y _ (fun _ _ => rfl)
  rw [take_take,take_take,Nat.min_eq_right (by omega : a+k ≤ i+k),bg]

theorem agree (w : Chart X U a k f) (v : Chart Y V a k f)
    (bg : U.take (a+k)=V.take (a+k)) (hi : i ≤ X.n) (hu : i ≤ Y.n)
    (eq : X.p i r=Y.p i r) : U.p (i+k) r=V.p (i+k) r := by
  by_cases lo : i≤a
  · exact common_initial bg (by omega) _
  by_cases zero : r=0
  · rw [zero,base,base]
  rw [w.outside (by omega) hi (by omega),v.outside (by omega) hu (by omega),eq]

theorem past (w : Chart X U a k f) (v : Chart Y V a k f)
    (bg : U.take (a+k)=V.take (a+k)) (hi : i < U.n) (le : X.n≤Y.n)
    (old : ∀ ⦃j⦄, j<X.n → ∀ r, X.p j r=Y.p j r) (r : Nat) :
    U.p i r=V.p i r := by
  by_cases lo : i≤a+k
  · exact common_initial bg lo _
  have s := w.len
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : k≤i)
  rw [Nat.add_comm k j]
  exact w.agree v bg (by omega) (by omega) (old (by omega) _)

theorem mask (w : Chart X U a k f) (hi : a<X.n) (s : Nat) : Mask X U s f :=
  ⟨w.toEmb,w.last hi,fun _ h => w.last_p hi (by omega)⟩

theorem freshWith (w : Chart X U a k f) (e : X.take a=Y.take a) (hy : a≤Y.n) :
    ∃ V, Chart Y V a k f ∧ U.take (a+k)=V.take (a+k) := by
  obtain ⟨V,g,z,h,b⟩ := w.fresh e hy
  have eq : retarget a (a+k) g=f := by
    funext i
    by_cases l : i ≤ a
    · rw [retarget_old l,b i l]
    rw [retarget_new (by omega : a<i),w.shift (by omega)];omega
  refine ⟨V,?_,h⟩
  rw [←eq];exact z.chart

end Chart
end BM.Table
