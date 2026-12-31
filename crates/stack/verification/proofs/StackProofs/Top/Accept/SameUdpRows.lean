import StackProofs.Top.Accept.UdpNamedLookup
import UdpLayer.Top.RowsAged
import StackProofs.Top.Glue.PollPublicUdpSplitSendTable

/-! # The UDP rows over a call that takes no datagram

Such a call leaves each row's tag, state and generation, and an arrival goes behind the datagrams that wait
(`SameUdpRows`). So the first datagram of each socket stays the first one (`UdpHeadIs.same_rows`).

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerTop

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

/-- Every UDP row is there still, and its receive queue only grew. -/
abbrev UdpQueuesGrown (set set' : p.Sockets) : Prop :=
  ∀ slot row, (udpRowsOf p.udp).row set.udp.udp.rows slot = ok (some row) →
    ∃ row', (udpRowsOf p.udp).row set'.udp.udp.rows slot = ok (some row') ∧
      UdpRxGrown (udpMemOf p.udp) row.rx row'.rx

theorem UdpQueuesGrown.of_same {set set' : p.Sockets}
    (same : ∀ j, (udpRowsOf p.udp).row set'.udp.udp.rows j = (udpRowsOf p.udp).row set.udp.udp.rows j) :
    UdpQueuesGrown set set' :=
  fun slot row read => ⟨row, (same slot).trans read, .refl _⟩

theorem UdpQueuesGrown.trans {a b c : p.Sockets} (first : UdpQueuesGrown a b) (second : UdpQueuesGrown b c) :
    UdpQueuesGrown a c := fun slot row read =>
  let ⟨mid, readMid, grown⟩ := first slot row read
  let ⟨last, readLast, grown'⟩ := second slot mid readMid
  ⟨last, readLast, grown.trans grown'⟩

/-- One row was written, with the receive queue it had. -/
theorem UdpQueuesGrown.of_row {set set' : p.Sockets} {slot : Usize} {row next : Socket p.U p.P}
    (read : (udpRowsOf p.udp).row set.udp.udp.rows slot = ok (some row))
    (wrote : (udpRowsOf p.udp).row set'.udp.udp.rows slot = ok (some next)) (rx : next.rx = row.rx)
    (other : ∀ j, j ≠ slot →
      (udpRowsOf p.udp).row set'.udp.udp.rows j = (udpRowsOf p.udp).row set.udp.udp.rows j) :
    UdpQueuesGrown set set' := by
  intro at_ was here
  by_cases is : at_ = slot
  · subst is
    cases Library.ok_inj (read.symm.trans here)
    exact ⟨_, wrote, rx ▸ .refl _⟩
  · exact ⟨was, (other at_ is).trans here, .refl _⟩

/-- Every UDP row of the first set has its tag and generation in the second, and the receive queue of a socket only
grew. A row that the second has more is free, and was never given out. -/
structure SameUdpRows (set set' : p.Sockets) : Prop where
  back : ∀ row e', UdpEntryAt set' row e' →
    (∃ e, UdpEntryAt set row e ∧ e'.tag = e.tag ∧ e'.generation = e.generation) ∨
      e' = sockets.UdpEntry.EMPTY ∧ ∀ e, ¬ UdpEntryAt set row e
  forth : ∀ row e, UdpEntryAt set row e →
    ∃ e', UdpEntryAt set' row e' ∧ e'.tag = e.tag ∧ e'.generation = e.generation
  queues : ∀ at_ e, UdpEntryAt set at_ e → e.state = .Named → ∀ (slot : Usize) row, slot.val = at_.val →
    (udpRowsOf p.udp).row set.udp.udp.rows slot = ok (some row) →
      ∃ row', (udpRowsOf p.udp).row set'.udp.udp.rows slot = ok (some row') ∧
        UdpRxGrown (udpMemOf p.udp) row.rx row'.rx

theorem SameUdpRows.of_entries {set set' : p.Sockets} (entries : set'.udp.entries = set.udp.entries)
    (queues : UdpQueuesGrown set set') : SameUdpRows set set' where
  back _ e at_ := .inl ⟨e, by simpa only [UdpEntryAt, entries] using at_, rfl, rfl⟩
  forth _ e at_ := ⟨e, by simpa only [UdpEntryAt, entries] using at_, rfl, rfl⟩
  queues _ _ _ _ slot row _ := queues slot row

/-- A handle that names an entry in the second set named one in the first. -/
theorem SameUdpRows.named {set set' : p.Sockets} (rows : SameUdpRows set set') {h : sockets.UdpHandle}
    {e' : sockets.UdpEntry} (named : UdpNamed set' h e') : ∃ e, UdpNamed set h e := by
  obtain ⟨minted, at', tag⟩ := named
  rcases rows.back _ e' at' with ⟨e, at_, same, -⟩ | ⟨rfl, -⟩
  · exact ⟨e, minted, at_, same.symm.trans tag⟩
  · simp only [sockets.UdpEntry.EMPTY] at tag
    exact (minted tag.symm).elim

theorem SameUdpRows.refl (set : p.Sockets) : SameUdpRows set set :=
  .of_entries rfl fun _ row read => ⟨row, read, .refl _⟩

/-- Rows that aged have receive queues that only grew. -/
theorem _root_.UdpLayerTop.UdpRowsAged.queues {set set' : p.Sockets}
    (aged : UdpRowsAged (udpMemOf p.udp) set.udp.udp.rows set'.udp.udp.rows) : UdpQueuesGrown set set' :=
  fun slot row read => (aged.some_ slot row read).imp fun _ next => ⟨next.1, next.2.rx⟩

/-- The first datagram of a socket stays the first one where its entry has the same tag and its queue only grew. -/
theorem UdpHeadIs.grown {table table' : p.UdpTable} {h : sockets.UdpHandle} {d : List U8 × sockets.udp.UdpTo}
    {options : List U8} (head : UdpHeadIs table h d options)
    (entry : ∃ es' e', p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref table'.entries = ok es' ∧
      es'.val[h.row.val]? = some e' ∧ e'.tag = h.tag)
    (queue : ∀ slot row, slot.val = h.row.val → (udpRowsOf p.udp).row table.udp.rows slot = ok (some row) →
      ∃ row', (udpRowsOf p.udp).row table'.udp.rows slot = ok (some row') ∧
        UdpRxGrown (udpMemOf p.udp) row.rx row'.rx) : UdpHeadIs table' h d options := by
  obtain ⟨slot, row, _, m, rest, _, pay₀, found, rfl, rfl⟩ := head
  obtain ⟨es', e', read, here, tag⟩ := entry
  obtain ⟨place, _⟩ := udp_selected found.rowOf
  obtain ⟨row', now, grown⟩ := queue slot row place found.read
  obtain ⟨old, more, met, pay, view, older⟩ := grown (.of_chain p.storage.udpLayer.metas) (.of_chain p.storage.udpLayer.payload) _ _ _ found.view
  obtain ⟨m', rest', rfl, sameHead, -⟩ := List.map_eq_cons_iff.mp older
  obtain ⟨hLocal, hRemote, hPort, hLen, hEntry, hData⟩ := UdpLayerTop.Waiting.mk.inj sameHead
  have dg : ∃ sp ch k, UdpLayerSim.DatagramAt m' sp ch k := by
    obtain ⟨sp, ch, k, dgm⟩ := found.datagram
    exact ⟨sp, ch, k, hEntry.trans dgm.entry, by rw [hLen]; exact dgm.options_le⟩
  obtain ⟨_, back, again, access⟩ := p.storage.udpLayer.rows.1 table'.udp.rows slot
  obtain rfl := Library.ok_inj (again.symm.trans now)
  refine ⟨slot, row', back, m', rest' ++ more, met, pay, ⟨?_, now, access, view, dg⟩, ?_, ?_⟩
  · rw [udpRow_of_eq read, here]
    simp only [tag, ↓reduceIte]
    exact congrArg (fun x => ok (core.result.Result.Ok x)) (UScalar.eq_of_val_eq (by rw [place]; scalar_tac))
  · simp only [udpReadOctets, udpReadPeer, UdpLayerSim.optLen, hData, hEntry, hRemote, hPort, hLocal]
  · exact (UdpLayerTop.optionsHeld_same sameHead).symm

theorem UdpHeadIs.same_rows {set set' : p.Sockets} (rows : SameUdpRows set set') {h : sockets.UdpHandle}
    {e : sockets.UdpEntry} (named : UdpNamed set h e) (state : e.state = .Named)
    {d : List U8 × sockets.udp.UdpTo} {options : List U8} (head : UdpHeadIs set.udp h d options) :
    UdpHeadIs set'.udp h d options := by
  obtain ⟨-, at_, tag⟩ := named
  obtain ⟨e', ⟨es', read', here'⟩, same, -⟩ := rows.forth h.row e at_
  exact head.grown ⟨es', e', read', here', same.trans tag⟩ (rows.queues h.row e at_ state)

theorem UdpShownIs.same_rows {set set' : p.Sockets} (rows : SameUdpRows set set') {h : sockets.UdpHandle}
    {e : sockets.UdpEntry} (named : UdpNamed set h e) (state : e.state = .Named) {shown : NextDatagram}
    (is : UdpShownIs set.udp h shown) : UdpShownIs set'.udp h shown :=
  is.imp fun _ => .imp fun _ => .imp_left (·.same_rows rows named state)

/-- A minted handle whose queue has a first datagram is held. -/
theorem ProgramOf.udp_head_held {o : Offsets} {s : Settings} {state : p.State} {g : Program} {r : Records}
    (program : ProgramOf o s state g r) {h : sockets.UdpHandle} (minted : h.tag ≠ 0#u64)
    {d : List U8 × sockets.udp.UdpTo} {options : List U8} (head : UdpHeadIs state.sockets.udp h d options) :
    h ∈ g.udps := by
  obtain ⟨_, _, _, _, _, _, _, found, -⟩ := head
  obtain ⟨_, e, _, _, _, named⟩ := udp_selected_named minted found.rowOf
  exact (program.udps h).mpr ⟨e, named⟩

/-- What was shown and not taken is of the first datagram of the queue. -/
theorem ProgramOf.udp_shown_of {o : Offsets} {s : Settings} {state : p.State} {g : Program} {r : Records}
    (program : ProgramOf o s state g r) {h : sockets.UdpHandle} {d : List U8 × sockets.udp.UdpTo} {options : List U8}
    (head : UdpHeadIs state.sockets.udp h d options) : (g.next h).Of d.1 options d.2 := by
  by_cases shown : g.next h = {}
  · rw [shown]
    exact ⟨nofun, nofun⟩
  · obtain ⟨-, _, _, first, of_⟩ := program.next h shown
    obtain ⟨rfl, rfl⟩ := first.unique head
    exact of_

#print axioms UdpHeadIs.same_rows

end StackAccept
