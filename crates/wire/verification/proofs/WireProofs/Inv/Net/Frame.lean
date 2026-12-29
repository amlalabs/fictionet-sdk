module

public import WireProofs.Effect.Ranked.Ops
public import WireProofs.Record.Net

@[expose] public section

/-! # Frame lemmas for `NetModel.Inv`

A call keeps `Inv` in one of two ways: it writes only the port, the clock and
the counts (`frame_counts`), or it also changes one link's rows and ranks the
link by its new first due time (`frame_link`).
-/

open Aeneas Aeneas.Std
open fictionet_core NetBasic NetSetup NetHeap NetRanked NetModel WireRecord

namespace WireInvNet

/-- A link stands for the same rows in any state with the same rows at its
port. -/
theorem linkInv_same {s s' : NetworkSpec.State} {t : Nat} (h1 : dueOf s' t = dueOf s t)
    (h2 : NetworkSpec.occupancy s' t = NetworkSpec.occupancy s t) {l : Link}
    (h : LinkInv s t l) : LinkInv s' t l :=
  { heap := h.heap, rows := by rw [h1]; exact h.rows, count := by rw [h2]; exact h.count }

/-- Frame for `Inv` when no link and no row changes. -/
theorem frame_counts {c : NetworkSpec.Config} {m m' : Net} {s s' : NetworkSpec.State}
    (inv : Inv c m s) (hsame : NetSameExcept [.at_, .now, .taken, .drops] m m')
    (held : s'.held = s.held) (delivered : s'.delivered = s.delivered)
    (now : tval m'.now = s'.now) (taken : m'.taken.val = s'.taken)
    (drops : countsOf m'.drops = s'.drops) : Inv c m' s' := by
  have hl := hsame.links (by decide)
  exact
    { config := inv.config.of_fixed (by simp only [fixed, hl, hsame.routing (by decide)])
      ranking := hl ▸ hsame.ranked (by decide) ▸ inv.ranking
      now := now
      taken := taken
      delivered := by rw [← hsame.delivered (by decide), delivered]; exact inv.delivered
      drops := drops
      held := by rw [← hsame.held (by decide), held]; exact inv.held
      links := hl ▸ fun t ht => linkInv_same (by unfold dueOf; rw [held])
        (by unfold NetworkSpec.occupancy; rw [held]) (inv.links t ht)
      firsts := hl ▸ inv.firsts }

/-- The machine set to another port stands for the same model state. -/
theorem inv_at {c : NetworkSpec.Config} {m : Net} {s : NetworkSpec.State}
    (inv : Inv c m s) (port : Usize) : Inv c { m with «at» := port } s :=
  frame_counts inv (by intro p hp; cases p <;> simp_all [NetPart.Same]) rfl rfl inv.now inv.taken
    inv.drops

/-- Moving the clock keeps the machine standing for the model. -/
theorem inv_advance {c : NetworkSpec.Config} {m : Net} {s : NetworkSpec.State} (inv : Inv c m s)
    (now t : Time) (ht : tval t = max s.now (tval now)) :
    Inv c { m with now := t } (NetworkSpec.advance s (tval now)) :=
  frame_counts inv (by intro p hp; cases p <;> simp_all [NetPart.Same]) rfl rfl ht inv.taken
    inv.drops

/-- A dropped packet: the counts move and nothing else. -/
theorem inv_drop {c : NetworkSpec.Config} {m : Net} {s : NetworkSpec.State}
    (inv : Inv c m s) (taken : U64) (drops : fictionet_wire.Counts)
    (reason : NetworkSpec.DropReason) (ht : taken.val = s.taken + 1)
    (hd : countsOf drops = s.drops.add reason) :
    Inv c { m with taken := taken, drops := drops }
      { s with taken := s.taken + 1, drops := s.drops.add reason } :=
  frame_counts inv (by intro p hp; cases p <;> simp_all [NetPart.Same]) rfl rfl inv.now ht hd

/-- The link at `port` became `link`, whose rows alone changed, and was ranked
by its first due time. -/
structure Relinked (m : Net) (port : Usize) (link : Link) (m' : Net) : Prop where
  port_lt : port.val < m.links.val.length
  rank_eq : link.rank = m.links.val[port.val].rank
  fixed_eq : fixedLink link = fixedLink m.links.val[port.val]
  ranking : Ranking (m.links.set port link) port.val (firstOf link) m'.ranked m'.links

/-- Counting a packet first changes nothing about the link. -/
theorem Relinked.of_counts {m : Net} {held taken : U64} {port : Usize} {link : Link} {m' : Net}
    (h : Relinked { m with held := held, taken := taken } port link m') :
    Relinked m port link m' :=
  { port_lt := h.port_lt, rank_eq := h.rank_eq, fixed_eq := h.fixed_eq, ranking := h.ranking }

/-- What the links are once one of them changed. -/
structure LinksAfter (m : Net) (port : Usize) (link : Link) (m' : Net) : Prop where
  len : m'.links.val.length = m.links.val.length
  links : ∀ t (ht : t < m.links.val.length) (ht' : t < m'.links.val.length),
    m'.links.val[t] = { (if t = port.val then link else m.links.val[t]) with
      rank := m'.links.val[t].rank }
  times : ∀ t (ht : t < m.links.val.length) (ht' : t < m'.links.val.length),
    m'.links.val[t].rank.time =
      if t = port.val then firstOf link else m.links.val[t].rank.time

theorem Relinked.after {m : Net} {port : Usize} {link : Link} {m' : Net}
    (h : Relinked m port link m') : LinksAfter m port link m' := by
  have hlt := h.port_lt
  have hb := h.ranking.bodies
  have hlen := bodies_length hb
  have hk := h.ranking.keys
  rw [Slice.set_val_eq] at hb hlen hk
  rw [ranksOf_keep _ _ hlt _ h.rank_eq] at hk
  rw [List.length_set] at hlen
  refine { len := hlen, links := fun t ht ht' => ?_, times := fun t ht ht' => ?_ }
  · rw [bodies_at hb t (by simpa using ht) ht', List.getElem_set]
    simp only [eq_comm]
  · rw [time_eq _ _ ht', hk, time_eq _ _ ht]

/-- Changing a link's rows changes nothing the machine was made with. -/
theorem Relinked.fixed {m : Net} {port : Usize} {link : Link} {m' : Net}
    (h : Relinked m port link m') (hr : m'.routing = m.routing) :
    NetModel.fixed m' = NetModel.fixed m := by
  have a := h.after
  simp only [NetModel.fixed, hr, Prod.mk.injEq, and_true]
  apply List.ext_getElem (by simp [a.len])
  intro t ht ht'
  simp only [List.length_map] at ht ht'
  simp only [List.getElem_map]
  rw [a.links t ht' ht]
  split
  · rename_i e; subst e; exact h.fixed_eq
  · rfl

/-- Frame for `Inv` when one link's rows change, and with them the model's
rows at its port alone. -/
theorem frame_link {c : NetworkSpec.Config} {m m' : Net} {s s' : NetworkSpec.State}
    (inv : Inv c m s) (hsame : NetSameExcept [.links, .ranked, .held, .taken, .delivered] m m')
    {port : Usize} {link : Link} (h : Relinked m port link m') (hlink : LinkInv s' port.val link)
    (others : ∀ t, t ≠ port.val → dueOf s' t = dueOf s t ∧
      NetworkSpec.occupancy s' t = NetworkSpec.occupancy s t)
    (now : s'.now = s.now) (drops : s'.drops = s.drops) (held : m'.held.val = s'.held.length)
    (taken : m'.taken.val = s'.taken) (delivered : m'.delivered.val = s'.delivered) :
    Inv c m' s' := by
  have a := h.after
  refine
    { config := inv.config.of_fixed (h.fixed (hsame.routing (by decide)).symm)
      ranking := h.ranking.rinv
      now := by rw [← hsame.now (by decide), now]; exact inv.now
      taken := taken
      delivered := delivered
      drops := by rw [← hsame.drops (by decide), drops]; exact inv.drops
      held := held
      links := fun t ht => ?_
      firsts := fun t ht => ?_ }
  · have ht' : t < m.links.val.length := a.len ▸ ht
    rw [a.links t ht' ht]
    by_cases e : t = port.val
    · simp only [e, ↓reduceIte]
      exact { heap := hlink.heap, rows := hlink.rows, count := hlink.count }
    · have old := linkInv_same (others t e).1 (others t e).2 (inv.links t ht')
      simp only [e, ↓reduceIte]
      exact { heap := old.heap, rows := old.rows, count := old.count }
  · have ht' : t < m.links.val.length := a.len ▸ ht
    rw [a.times t ht' ht, a.links t ht' ht]
    by_cases e : t = port.val
    · simp only [e, ↓reduceIte]; rfl
    · simp only [e, ↓reduceIte]; exact inv.firsts t ht'

end WireInvNet
