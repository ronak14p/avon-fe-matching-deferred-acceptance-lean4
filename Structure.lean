import Market
namespace FE
variable {P S : Type} {m : Market P S} {x y : Pay P S} {i : P} {s : S}

def Market.rev (m : Market P S) : Market S P := ⟨m.b,m.a,m.right,m.left⟩
def Pay.rev (x : Pay P S) : Pay S P := ⟨x.v,x.u⟩
theorem Pair.rev (h : Pair m x i s) : Pair m.rev x.rev s i :=
  ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩
theorem Stable.rev (h : Stable m x) : Stable m.rev x.rev :=
  ⟨⟨fun s hs => (h.1.2 s hs).imp fun _ p => p.rev,
    fun i hi => (h.1.1 i hi).imp fun _ p => p.rev⟩,
    fun s i b => h.2 i s ⟨b.2,b.1⟩⟩

theorem Pair.same (p : Pair m x i s) (hy : IR m y) (e : x.u i = y.u i) :
    Pair m y i s := by
  obtain ⟨t,q⟩ := hy.1 i (e ▸ p.up)
  have := m.left i s t p.1 (p.2.2.1.trans (e.trans q.2.2.1.symm))
  exact this.symm ▸ q

theorem worse (p : Pair m x i s) (hy : Stable m y) (e : y.u i < x.u i) :
    x.v s < y.v s := by
  rcases lt_trichotomy (x.v s) (y.v s) with lt|eq|gt
  · exact lt
  · exact (e.ne ((p.rev.same hy.rev.1 eq).2.2.2.symm.trans p.2.2.1)).elim
  · exact (hy.2 i s ⟨e.trans_eq p.2.2.1.symm,gt.trans_eq p.2.2.2.symm⟩).elim

section
variable [Finite P]
theorem cycle (hx : Stable m x) (hy : Stable m y) (win : y.u i < x.u i) :
    ∃ s, Pair m y i s ∧ x.v s < y.v s := by
  have go (j : P) (h : y.u j < x.u j) :
      ∃ t, Pair m x j t ∧ ∃ k, y.u k < x.u k ∧ Pair m y k t := by
    obtain ⟨t,p⟩ := hx.1.1 j (Nat.zero_lt_of_lt h)
    have w := worse p hy h
    obtain ⟨k,q⟩ := hy.1.2 t (Nat.zero_lt_of_lt w)
    exact ⟨t,p,k,worse q.rev hx.rev w,q⟩
  obtain ⟨d,t,h,p,q⟩ := cover (D := fun j => y.u j < x.u j)
    (R := Pair m x) (T := fun t j => Pair m y j t)
    (fun _ _ _ a b => a.agent b) (fun _ _ _ a b => a.slot b) go win
  exact ⟨t,q,worse p hy h⟩

theorem loneWolf (hx : Stable m x) (hy : Stable m y) (i : P) :
    0 < x.u i ↔ 0 < y.u i := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨_,p,_⟩ := cycle hx hy (lt_of_le_of_lt (Nat.not_lt.mp hn) h)
    exact hn p.up
  · intro h
    by_contra hn
    obtain ⟨_,p,_⟩ := cycle hy hx (lt_of_le_of_lt (Nat.not_lt.mp hn) h)
    exact hn p.up

theorem opposition (hx : Stable m x) (hy : Stable m y) (p : Pair m x i s) :
    x.u i ≤ y.u i ↔ y.v s ≤ x.v s := by
  constructor
  · intro h
    rcases h.eq_or_lt with e|l
    · exact ((p.same hy.1 e).2.2.2.symm.trans p.2.2.2).le
    obtain ⟨_,q,w⟩ := cycle hy hx l
    exact (q.slot p) ▸ w.le
  · exact fun h => le_of_not_gt fun l => (worse p hy l).not_ge h

end
variable [Finite P] [Finite S]
omit [Finite P] [Finite S] in
theorem reversal (hx : Stable m x) (hy : Stable m y) :
    (∀ i, x.u i ≤ y.u i) ↔ ∀ s, y.v s ≤ x.v s := by
  constructor
  · intro h t
    by_contra! e
    obtain ⟨j,p⟩ := hy.1.2 t (Nat.zero_lt_of_lt e)
    exact (worse p.rev hx.rev e).not_ge (h j)
  · intro h j
    by_contra! e
    obtain ⟨t,p⟩ := hx.1.1 j (Nat.zero_lt_of_lt e)
    exact (worse p hy e).not_ge (h t)

def join (x y : Pay P S) : Pay P S :=
  ⟨fun j => max (x.u j) (y.u j), fun t => min (x.v t) (y.v t)⟩
def meet (x y : Pay P S) := (join x.rev y.rev).rev

omit [Finite P] in
theorem joinStable (hx : Stable m x) (hy : Stable m y) : Stable m (join x y) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j hj
    change 0 < max _ _ at hj
    rcases le_total (y.u j) (x.u j) with l|l
    · rw [max_eq_left l] at hj
      obtain ⟨t,p⟩ := hx.1.1 j hj
      have h := (opposition hx.rev hy.rev p.rev).mpr l
      exact ⟨t,p.1,p.2.1,p.2.2.1.trans (max_eq_left l).symm,p.2.2.2.trans (min_eq_left h).symm⟩
    · rw [max_eq_right l] at hj
      obtain ⟨t,p⟩ := hy.1.1 j hj
      have h := (opposition hy.rev hx.rev p.rev).mpr l
      exact ⟨t,p.1,p.2.1,p.2.2.1.trans (max_eq_right l).symm,p.2.2.2.trans (min_eq_right h).symm⟩
  · intro t ht
    change 0 < min _ _ at ht
    rcases le_total (x.v t) (y.v t) with l|l
    · obtain ⟨j,p⟩ := hx.1.2 t (lt_min_iff.mp ht).1
      have h := (opposition hx.rev hy.rev p.rev).mp l
      exact ⟨j,p.1,p.2.1,p.2.2.1.trans (max_eq_left h).symm,p.2.2.2.trans (min_eq_left l).symm⟩
    · obtain ⟨j,p⟩ := hy.1.2 t (lt_min_iff.mp ht).2
      have h := (opposition hy.rev hx.rev p.rev).mp l
      exact ⟨j,p.1,p.2.1,p.2.2.1.trans (max_eq_right h).symm,p.2.2.2.trans (min_eq_right l).symm⟩
  · rintro j t ⟨a,b⟩
    rcases min_lt_iff.mp b with l|l
    · exact hx.2 j t ⟨(max_lt_iff.mp a).1,l⟩
    · exact hy.2 j t ⟨(max_lt_iff.mp a).2,l⟩

omit [Finite S] in
theorem meetStable (hx : Stable m x) (hy : Stable m y) : Stable m (meet x y) :=
  (joinStable hx.rev hy.rev).rev

def Dominates (x y : Pay P S) := ∀ i, y.u i ≤ x.u i
omit [Finite P] [Finite S] in
theorem lattice (x y z : Pay P S) :
    (Dominates z (join x y) ↔ Dominates z x ∧ Dominates z y) ∧
    (Dominates (meet x y) z ↔ Dominates x z ∧ Dominates y z) := by
  simp [Dominates,join,meet,Pay.rev,forall_and]

omit [Finite P] [Finite S] in
theorem unique (hx : Stable m x) (hy : Stable m y)
    (h : Dominates x y) (k : Dominates y x) : x = y := by
  have u := funext fun j => le_antisymm (k j) (h j)
  have v := funext fun t => le_antisymm ((reversal hy hx).mp h t) ((reversal hx hy).mp k t)
  cases x; cases y; congr
end FE
