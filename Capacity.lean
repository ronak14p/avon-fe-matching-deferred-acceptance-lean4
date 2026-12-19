import Structure
namespace FE
open Finset
variable {P S : Type} {m : Market P S} {x y : Pay P S} {H : S → Prop}

/-- One hospital's contiguous block of seats. Priorities can even vary by seat
provided acceptability is shared. -/
structure Group (m : Market P S) (H : S → Prop) : Prop where
  accept : ∀ i s t, H s → H t → 0 < m.b s i → 0 < m.b t i
  allOrNone : ∀ i s t, H s → H t → 0 < m.a i s → 0 < m.a i t
  interval : ∀ i s t r, H s → H t → ¬ H r → 0 < m.a i r →
    m.a i r < m.a i s → m.a i r < m.a i t

def InHouse (m : Market P S) (x : Pay P S) (H : S → Prop) (i : P) :=
  ∃ s, H s ∧ Pair m x i s

def Vacancy (x : Pay P S) (H : S → Prop) := ∃ t, H t ∧ x.v t = 0

theorem hospitalStable (hx : Stable m x) (H : S → Prop) (i : P)
    (wants : ∀ s, H s → x.u i < m.a i s) :
    ∀ t, H t → m.b t i ≤ x.v t :=
  fun t ht => le_of_not_gt fun l => hx.2 i t ⟨wants t ht,l⟩

theorem inclusion (g : Group m H) (_hx : Stable m x) (hy : Stable m y)
    (d : Dominates x y) (vac : Vacancy y H) :
    ∀ i, InHouse m x H i → InHouse m y H i := by
  rintro i ⟨s,hs,p⟩
  rcases (d i).eq_or_lt with eq|l
  · exact ⟨s,hs,p.same hy.1 eq.symm⟩
  obtain ⟨t,ht,e⟩ := vac
  by_contra out
  have better : y.u i < m.a i t := by
    rcases Nat.eq_zero_or_pos (y.u i) with z|pos
    · rw [z]; exact g.allOrNone i s t hs ht p.1
    obtain ⟨r,q⟩ := hy.1.1 i pos
    rw [← q.2.2.1]
    exact g.interval i s t r hs ht (fun h => out ⟨r,h,q⟩) q.1
      (q.2.2.1.trans_lt (l.trans_eq p.2.2.1.symm))
  exact hy.2 i t ⟨better,e.trans_lt (g.accept i s t hs ht p.2.1)⟩

variable [Finite S]
theorem rosterReverse (hx : Stable m x) (hy : Stable m y)
    (sub : ∀ i, InHouse m x H i → InHouse m y H i) :
    ∀ i, InHouse m y H i → InHouse m x H i := by
  rintro i ⟨s,h,p⟩
  let D (t : S) := H t ∧ 0 < x.v t
  have go (t : S) (a : D t) : ∃ j, Pair m x j t ∧ ∃ r, D r ∧ Pair m y j r := by
    obtain ⟨j,q⟩ := hx.1.2 t a.2
    obtain ⟨r,b,k⟩ := sub j ⟨t,a.1,q⟩
    exact ⟨j,q,r,⟨b,(loneWolf hy.rev hx.rev r).mp k.vp⟩,k⟩
  obtain ⟨t,j,d,q,r⟩ := cover (D := D) (R := fun t j => Pair m x j t)
    (T := Pair m y) (fun _ _ _ a b => a.slot b) (fun _ _ _ a b => a.agent b)
    go (a := s) ⟨h,(loneWolf hy.rev hx.rev s).mp p.vp⟩
  exact ⟨t,d.1,(r.agent p) ▸ q⟩

theorem rural (g : Group m H) (hx : Stable m x) (hy : Stable m y)
    (vac : Vacancy x H) (i : P) : InHouse m x H i ↔ InHouse m y H i := by
  have v : Vacancy y H := by
    obtain ⟨t,h,e⟩ := vac
    exact ⟨t,h,Nat.eq_zero_of_not_pos (fun a => e.not_gt ((loneWolf hy.rev hx.rev t).mp a))⟩
  have j := joinStable hx hy
  have a := inclusion g j hx (fun _ => le_max_left ..) vac
  have b := inclusion g j hy (fun _ => le_max_right ..) v
  exact ⟨fun h => b i (rosterReverse j hx a i h),fun h => a i (rosterReverse j hy b i h)⟩

theorem occupancy (hx : Stable m x) (hy : Stable m y) (seats : Finset S) :
    seats.filter (fun s => 0 < x.v s) = seats.filter (fun s => 0 < y.v s) := by
  ext t
  simp only [mem_filter]
  exact and_congr_right fun _ => loneWolf hx.rev hy.rev t
end FE

namespace FE
variable {P S H : Type} {m : Market P S} {x : Pay P S}
def Fibre (owner : S → H) (h : H) (t : S) := owner t = h

def Ordered (m : Market P S) (x : Pay P S) (owner : S → H) :=
  ∀ i s, InHouse m x (Fibre owner (owner s)) i → ¬ Block m x i s

def HospitalBlock (m : Market P S) (x : Pay P S) (owner : S → H) (i : P) (h : H) :=
  ¬ InHouse m x (Fibre owner h) i ∧
  (∃ t, owner t = h ∧ x.u i < m.a i t) ∧ ∃ s, owner s = h ∧ x.v s < m.b s i

theorem projection (owner : S → H) (g : ∀ h, Group m (Fibre owner h)) :
    Stable m x ↔ IR m x ∧ Ordered m x owner ∧ ∀ i h, ¬ HospitalBlock m x owner i h := by
  constructor
  · intro hx
    refine ⟨hx.1,fun i s _ => hx.2 i s,?_⟩
    rintro i h ⟨out,⟨t,ht,l⟩,s,hs,b⟩
    refine hx.2 i s ⟨?_,b⟩
    rcases Nat.eq_zero_or_pos (x.u i) with z|p
    · rw [z]; exact (g h).allOrNone i t s ht hs (Nat.zero_lt_of_lt l)
    obtain ⟨r,q⟩ := hx.1.1 i p
    rw [← q.2.2.1]
    exact (g h).interval i t s r ht hs (fun e => out ⟨r,e,q⟩)
      q.1 (q.2.2.1.trans_lt l)
  · rintro ⟨ir,o,no⟩
    refine ⟨ir,?_⟩
    intro i s b
    by_cases a : InHouse m x (Fibre owner (owner s)) i
    · exact o i s a b
    exact no i (owner s) ⟨a,⟨s,rfl,b.1⟩,s,rfl,b.2⟩

theorem quota [Fintype P] [Fintype S] [DecidableEq H]
    (owner : S → H) (h : H) (m : Market P S) (x : Pay P S)
    [DecidablePred (InHouse m x (Fibre owner h))] :
    (Finset.univ.filter (InHouse m x (Fibre owner h))).card ≤
      (Finset.univ.filter fun t => owner t = h).card := by
  classical
  let A := Finset.univ.filter (InHouse m x (Fibre owner h))
  have a (i : P) (hi : i ∈ A) : ∃ s, owner s = h ∧ Pair m x i s :=
    (Finset.mem_filter.mp hi).2
  choose f hf using a
  rw [← Finset.card_attach]
  apply Finset.card_le_card_of_injOn (fun i : {j // j ∈ A} => f i.val i.property)
  · intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hf i.val i.property).1⟩
  · intro i _ j _ e
    change f i.val i.property = f j.val j.property at e
    exact Subtype.ext ((hf i.val i.property).2.agent (e.symm ▸ (hf j.val j.property).2))
end FE
