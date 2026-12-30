import RfcFormTcpHost

import RfcFormTcpHost.Facts4
/-!
# `CookieOpensOk` after a cookie open

RFC 4987 §3.6: a record opens from a SYN cookie by three events in a row at
one time, for one pair (`HostForm.CookieOpensOk`): the rebuilt <SYN>, the
rebuilt <SYN,ACK>, and the <ACK> itself, with no TCB for the pair before
them and the record in LISTEN awaiting it.

`cookieOpensOk_append_open`: a host log that meets `CookieOpensOk`, extended
by one such open and then by events none of which is rebuilt, meets it again,
read with connection logs `cs'` that read every earlier prefix as `cs` did.
-/

set_option autoImplicit false

namespace TcpLayerCookieOpens

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.Lookup

variable {Message : Type}

/-- The three events of a cookie open of the record `nm` for the pair `p`:
the rebuilt <SYN> `r`, the rebuilt <SYN,ACK> `s`, the <ACK> `y`. -/
def openEvents (nm : Nat) (p : Pair Address) (r : Rx) (rm : RecvMore) (s : Tx) (sm : SendMore)
    (y : Rx) (ym : RecvMore) : List (HostEv Message) :=
  [.conn nm ⟨some p, none, .rebuilt (.received r rm)⟩,
    .conn nm ⟨some p, none, .rebuilt (.sent s sm)⟩,
    .conn nm ⟨some p, none, .entry (.received y ym)⟩]

/-- The host holds after a prefix of the earlier log what it held as read
with `cs`. -/
theorem held_take_congr {cs cs' : Nat → List (Inc Message)} {pre : List (HostEv Message)}
    (agree : ∀ i, i ≤ pre.length → ∀ nm, recordAt cs' (pre.take i) nm = recordAt cs (pre.take i) nm)
    {i : Nat} (le : i ≤ pre.length) : held cs' (pre.take i) = held cs (pre.take i) :=
  held_eq_of_recordAt fun nm _ => agree i le nm

theorem holds_take_congr {cs cs' : Nat → List (Inc Message)} {pre : List (HostEv Message)}
    (agree : ∀ i, i ≤ pre.length → ∀ nm, recordAt cs' (pre.take i) nm = recordAt cs (pre.take i) nm)
    {i : Nat} (le : i ≤ pre.length) (nm : Nat) (w : Went Address) :
    Holds cs' (pre.take i) nm w ↔ Holds cs (pre.take i) nm w := by
  cases w <;> simp only [Holds, agree i le nm]

/-- **`CookieOpensOk` after a cookie open.** The log `pre` meets
`CookieOpensOk` read with `cs`; `cs'` reads every prefix of `pre` as `cs`
does. The record `nm`, in LISTEN awaiting `l` after `pre` with no TCB of the
pair `p` held, opens from the <ACK> `y`, which confirms a cookie of `tag`: it
logs the rebuilt <SYN> `r` and <SYN,ACK> `s` the <ACK> determines and the
<ACK>, at its time; after them come events none of which is rebuilt. The
whole log meets `CookieOpensOk` read with `cs'`. -/
theorem cookieOpensOk_append_open {tag : Cookie.Tag} {pre rest : List (HostEv Message)}
    {cs cs' : Nat → List (Inc Message)} {nm : Nat} {p : Pair Address} {net : Network}
    {r : Rx} {rm : RecvMore} {s : Tx} {sm : SendMore} {y : Rx} {ym : RecvMore}
    {peerMss localMss : Nat} {l : Awaits Address}
    (old : CookieOpensOk (some tag) pre cs)
    (agree : ∀ i, i ≤ pre.length → ∀ nm, recordAt cs' (pre.take i) nm = recordAt cs (pre.take i) nm)
    (pairNet : network p = some net)
    (synAt : r.t = y.t) (synAckAt : s.t = y.t)
    {irs : UInt32} (confirms : Cookie.confirms tag net y.t y.seg = some (peerMss, irs))
    (noTcb : p ∉ (held cs' pre).tcbs)
    (listen : Holds cs' pre nm (.listen l)) (takes : l.takes p)
    (synSeg : r.seg = Cookie.rebuiltSyn net y.seg irs peerMss) (synTaken : r.d.action = .process)
    (opens : ListenOpens r.arrival)
    (synAckSeg : s.seg = Cookie.rebuiltSynAck net y.seg irs localMss)
    (arrivalEq : r.arrival = { y.arrival with segment := r.seg }) (moreEq : rm = ym)
    (unmapped : mappedSource p.remoteSocket.address = false)
    (fresh : ∀ e ∈ rest, ∀ nm x en, e = .conn nm x → x.ev ≠ .rebuilt en) :
    CookieOpensOk (some tag) (pre ++ openEvents nm p r rm s sm y ym ++ rest) cs' := by
  obtain ⟨oldOpens, oldElsewhere⟩ := old
  have takePre : ∀ i, i ≤ pre.length → (pre ++ openEvents nm p r rm s sm y ym ++ rest).take i =
      pre.take i := by
    intro i le
    rw [List.append_assoc, List.take_append_of_le_length le]
  have atPre : ∀ i, i < pre.length → (pre ++ openEvents nm p r rm s sm y ym ++ rest)[i]? = pre[i]? := by
    intro i lt
    rw [List.append_assoc, List.getElem?_append_left lt]
  have atOpen : ∀ k, k < 3 → (pre ++ openEvents nm p r rm s sm y ym ++ rest)[pre.length + k]? =
      (openEvents nm p r rm s sm y ym : List (HostEv Message))[k]? := by
    intro k lt
    rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simp [openEvents]; omega)]
  have atRest : ∀ i, pre.length + 3 ≤ i → (pre ++ openEvents nm p r rm s sm y ym ++ rest)[i]? =
      rest[i - (pre.length + 3)]? := by
    intro i le
    rw [List.getElem?_append_right (by simp [openEvents]; omega)]
    simp [openEvents]
  -- An index of the whole log is in `pre`, one of the three, or in `rest`.
  have split : ∀ i, i < pre.length ∨ i = pre.length ∨ i = pre.length + 1 ∨ i = pre.length + 2 ∨
      pre.length + 3 ≤ i := by intro i; omega
  refine ⟨?_, ?_⟩
  · intro i nm' x r' m' at_i rebuilt
    rcases split i with lt | rfl | rfl | rfl | le
    · rw [atPre i lt] at at_i
      obtain ⟨p', tag', net', s', sm', y', my', peer', irs', local', l', tagEq, pNet, xPair, next1, next2,
          t1, t2, conf, noT, hold, tk, sSeg, sTaken, lOk, aSeg, arrEq, mEq⟩ :=
        oldOpens i nm' x r' m' at_i rebuilt
      have lt2 : i + 2 < pre.length := by
        by_contra ge
        rw [List.getElem?_eq_none (by omega)] at next2
        cases next2
      refine ⟨p', tag', net', s', sm', y', my', peer', irs', local', l', tagEq, pNet, xPair,
        by rw [atPre (i + 1) (by omega)]; exact next1, by rw [atPre (i + 2) lt2]; exact next2,
        t1, t2, conf, ?_, ?_, tk, sSeg, sTaken, lOk, aSeg, arrEq, mEq⟩
      · rw [takePre i lt.le, held_take_congr agree lt.le]; exact noT
      · rw [takePre i lt.le, holds_take_congr agree lt.le]; exact hold
    · have here := atOpen 0 (by omega)
      rw [Nat.add_zero] at here
      rw [here] at at_i
      simp only [openEvents, List.getElem?_cons_zero, Option.some.injEq, HostEv.conn.injEq] at at_i
      obtain ⟨rfl, rfl⟩ := at_i
      simp only [Ev.rebuilt.injEq, Entry.received.injEq] at rebuilt
      obtain ⟨rfl, rfl⟩ := rebuilt
      refine ⟨p, tag, net, s, sm, y, ym, peerMss, irs, localMss, l, rfl, pairNet, rfl, ?_, ?_,
        synAt, synAckAt, confirms, ?_, ?_, takes, synSeg, synTaken, opens, synAckSeg, arrivalEq,
        moreEq, unmapped⟩
      · rw [atOpen 1 (by omega)]; rfl
      · rw [atOpen 2 (by omega)]; rfl
      · rw [takePre pre.length le_rfl, List.take_length]; exact noTcb
      · rw [takePre pre.length le_rfl, List.take_length]; exact listen
    · rw [atOpen 1 (by omega)] at at_i
      simp only [openEvents, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        HostEv.conn.injEq] at at_i
      obtain ⟨rfl, rfl⟩ := at_i
      cases rebuilt
    · rw [atOpen 2 (by omega)] at at_i
      simp only [openEvents, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        HostEv.conn.injEq] at at_i
      obtain ⟨rfl, rfl⟩ := at_i
      cases rebuilt
    · rw [atRest i le] at at_i
      exact absurd rebuilt (fresh _ (List.mem_of_getElem? at_i) nm' x _ rfl)
  · intro i nm' x e at_i rebuilt
    rcases split i with lt | rfl | rfl | rfl | le
    · rw [atPre i lt] at at_i
      rcases oldElsewhere i nm' x e at_i rebuilt with received | ⟨s', sm', se, pos, x', r', m', prev, prevEv⟩
      · exact Or.inl received
      · exact Or.inr ⟨s', sm', se, pos, x', r', m', by rw [atPre (i - 1) (by omega)]; exact prev, prevEv⟩
    · have here := atOpen 0 (by omega)
      rw [Nat.add_zero] at here
      rw [here] at at_i
      simp only [openEvents, List.getElem?_cons_zero, Option.some.injEq, HostEv.conn.injEq] at at_i
      obtain ⟨rfl, rfl⟩ := at_i
      simp only [Ev.rebuilt.injEq] at rebuilt
      exact Or.inl ⟨r, rm, rebuilt.symm⟩
    · rw [atOpen 1 (by omega)] at at_i
      simp only [openEvents, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        HostEv.conn.injEq] at at_i
      obtain ⟨rfl, rfl⟩ := at_i
      simp only [Ev.rebuilt.injEq] at rebuilt
      refine Or.inr ⟨s, sm, rebuilt.symm, by omega, ⟨some p, none, .rebuilt (.received r rm)⟩, r, rm,
        ?_, rfl⟩
      rw [Nat.add_sub_cancel, ← Nat.add_zero pre.length, atOpen 0 (by omega)]
      rfl
    · rw [atOpen 2 (by omega)] at at_i
      simp only [openEvents, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        HostEv.conn.injEq] at at_i
      obtain ⟨rfl, rfl⟩ := at_i
      cases rebuilt
    · rw [atRest i le] at at_i
      exact absurd rebuilt (fresh _ (List.mem_of_getElem? at_i) nm' x _ rfl)

end TcpLayerCookieOpens
