import Structure
namespace FE
variable {P S : Type} {m : Market P S} {x y : Pay P S}
def Target (m : Market P S) (x y : Pay P S) (s : S) :=
  ∃ i, x.u i < y.u i ∧ Pair m y i s

variable [Fintype S] {f : S → ℕ}
theorem outsideBlock (hy : IR m y) {c : S → ℕ} (le : ∀ t, c t ≤ f t)
    {i : P} {s : S} (p : Pair m (state m c) i s) (l : y.v s < c s)
    (out : y.u i ≤ (state m f).u i) : Block m y i s := by
  have h := out.trans ((bestDown le i).trans p.2.2.1.ge)
  have e : y.v s < m.b s i := l.trans_eq p.2.2.2.symm
  refine ⟨h.lt_of_ne ?_,e⟩
  intro eq
  exact e.ne (p.same hy (p.2.2.1.symm.trans eq.symm)).2.2.2.symm

variable [Finite P]
theorem blocking (da : DA m x) (hy : IR m y) (win : ∃ i, x.u i < y.u i) :
    ∃ i s, y.u i ≤ x.u i ∧ Target m x y s ∧ Block m y i s := by
  obtain ⟨n,f,r,stop,rfl⟩ := da
  let z := state m f
  have hz : Stable m z := r.stable stop
  by_contra! no
  have go (i : P) (w : z.u i < y.u i) :
      ∃ s, Pair m y i s ∧ ∃ j, z.u j < y.u j ∧ Pair m z j s := by
    obtain ⟨s,p⟩ := hy.1 i (Nat.zero_lt_of_lt w)
    have l := worse p hz w
    obtain ⟨j,q⟩ := hz.1.2 s (Nat.zero_lt_of_lt l)
    refine ⟨s,p,j,lt_of_not_ge (fun le => ?_),q⟩
    exact no j s le ⟨i,w,p⟩ (outsideBlock hy (fun _ => le_rfl) q l le)
  have full (i : P) (w : z.u i < y.u i) : ∃ s, Target m z y s ∧ Pair m z i s := by
    obtain ⟨d,t,h,p,q⟩ := cover (D := fun j => z.u j < y.u j)
      (R := Pair m y) (T := fun t j => Pair m z j t)
      (fun _ _ _ a b => a.agent b) (fun _ _ _ a b => a.slot b) go w
    exact ⟨t,⟨d,h,p⟩,q⟩
  have impossible {k : ℕ} {d : S → ℕ} (run : Run m k d) (le : ∀ t, d t ≤ f t)
      (done : ∀ t, Target m z y t → d t = f t) : False := by
    induction run with
    | start =>
      obtain ⟨i,w⟩ := win
      obtain ⟨s,h,p⟩ := full i w
      exact p.vp.ne (done s h)
    | @next k c d a s prev st ih =>
      have cf (t : S) := (st.mono t).trans (le t)
      by_cases target : Target m z y s
      · have back (i : P) (w : z.u i < y.u i) (diff : m.b s i ≠ f s) :
            ∃ t, t ≠ s ∧ Pair m (state m c) i t ∧ (state m c).u i = z.u i := by
          obtain ⟨t,h,q⟩ := full i w
          have ne : t ≠ s := by rintro rfl; exact diff q.2.2.2
          have e : m.b t i = c t :=
            q.2.2.2.trans ((done t h).symm.trans (st.away t ne))
          obtain ⟨j,b⟩ := prev.held t (e ▸ q.2.1)
          have eq := m.right t i j q.2.1 (e.trans b.2.2.2.symm)
          subst j
          exact ⟨t,ne,b,b.2.2.1.symm.trans q.2.2.1⟩
        have high : y.v s < c s := by
          obtain ⟨i,w,p⟩ := target
          have diff : m.b s i ≠ f s := (p.2.2.2.trans_lt (worse p hz w)).ne
          obtain ⟨_,_,_,e⟩ := back i w diff
          exact lt_of_not_ge fun l =>
            w.not_ge (p.2.2.1.ge.trans ((eligible p.2.1 (l.trans p.2.2.2.ge)).trans e.le))
        obtain ⟨j,b⟩ := prev.held s (Nat.zero_lt_of_lt high)
        have out : y.u j ≤ z.u j := by
          apply le_of_not_gt
          intro w
          have low : c s < f s := (st.raise.trans_eq st.atSlot.symm).trans_le (le s)
          obtain ⟨_,ne,q,_⟩ := back j w (b.2.2.2.trans_lt low).ne
          exact ne (q.slot b)
        exact no j s out target (outsideBlock hy cf b high out)
      · apply ih cf
        intro t h
        exact (st.away t (fun e => target (e ▸ h))).symm.trans (done t h)
  exact impossible r (fun _ => le_rfl) (fun _ _ => rfl)

theorem optimal (da : DA m x) (hy : Stable m y) : Dominates x y := by
  intro i
  by_contra! h
  obtain ⟨j,s,_,_,b⟩ := blocking da hy.1 ⟨i,h⟩
  exact hy.2 j s b

theorem pessimal (da : DA m x) (hy : Stable m y) : ∀ s, x.v s ≤ y.v s :=
  (reversal hy da.stable).mp (optimal da hy)

theorem confluence (hx : DA m x) (hy : DA m y) : x = y :=
  unique hx.stable hy.stable (optimal hx hy.stable) (optimal hy hx.stable)

-- Stability after arbitrary changes to the proposers' rows.
theorem coalition {r : Market P S} (da : DA m x) (rep : Stable r y) (fixed : r.b = m.b)
    (C : P → Prop) (ne : ∃ i, C i) (same : ∀ i, ¬ C i → r.a i = m.a i) :
    ¬ ∀ i, C i → ∃ s, Pair r y i s ∧ x.u i < m.a i s := by
  classical
  intro gain
  let u (i : P) := if h : ∃ s, Pair r y i s then m.a i h.choose else 0
  let z : Pay P S := ⟨u,y.v⟩
  have val {i s} (p : Pair r y i s) : z.u i = m.a i s := by
    have h : ∃ t, Pair r y i t := ⟨s,p⟩
    change u i = _
    unfold u
    rw [dif_pos h,h.choose_spec.slot p]
  have outs (i : P) (h : ¬ C i) : z.u i = y.u i := by
    by_cases e : ∃ s, Pair r y i s
    · obtain ⟨s,p⟩ := e
      rw [val p, ← same i h,p.2.2.1]
    have l : y.u i = 0 := Nat.eq_zero_of_not_pos (fun a => e (rep.1.1 i a))
    simp [z,u,e,l]
  have wins (i : P) (h : C i) : x.u i < z.u i := by
    obtain ⟨s,p,w⟩ := gain i h
    exact w.trans_eq (val p).symm
  have pull {i s} (p : Pair r y i s) : Pair m z i s := by
    refine ⟨?_,fixed ▸ p.2.1,(val p).symm,?_⟩
    · by_cases h : C i
      · exact (Nat.zero_lt_of_lt (wins i h)).trans_eq (val p)
      rw [← same i h]; exact p.1
    · rw [← fixed]; exact p.2.2.2
  have ir : IR m z := by
    constructor
    · intro i h
      by_cases e : ∃ s, Pair r y i s
      · exact e.imp fun _ p => pull p
      simp [z,u,e] at h
    · exact fun s h => (rep.1.2 s h).imp fun _ p => pull p
  obtain ⟨i,s,l,_,a,b⟩ := blocking da ir (ne.imp wins)
  have out : ¬ C i := fun h => (wins i h).not_ge l
  exact rep.2 i s ⟨by rw [same i out,← outs i out]; exact a,by rw [fixed]; exact b⟩

theorem strategyProof {r : Market P S} (da : DA m x) (rep : Stable r y)
    (fixed : r.b = m.b) {i : P} (same : ∀ j, j ≠ i → r.a j = m.a j)
    {s : S} (p : Pair r y i s) : m.a i s ≤ x.u i := by
  by_contra! h
  apply coalition da rep fixed (· = i) ⟨i,rfl⟩ same
  rintro _ rfl
  exact ⟨s,p,h⟩
end FE
