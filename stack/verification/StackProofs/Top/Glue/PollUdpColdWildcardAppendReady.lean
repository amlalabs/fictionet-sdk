import StackProofs.Top.Glue.PollUdpColdWildcardAppendNative
import UdpLayer.Lemmas.Sim.Bind

/-! # Ordinary ready UDP send behind a queued cold wildcard: the full state

Carries `ColdWildcardTableState` over a successful public
`UdpSockets.send_slice` of an ordinary ready packet. The caller gives the
enqueue's `rfc/udp` run and history and the state that run reaches
(`UdpReadyEnqueueReadback`); the table, queue, and tag facts come from the
native call (`ColdWildcardBody.send_slice_ready_queue`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

/-- The state after the enqueue of one exact packet: pending and sending gain
it at the end and every other part is as it was. -/
structure UdpReadyEnqueueReadback (q q' : RunWithConfig) (packet : Udp.Host.PendingSend) : Prop where
  live : q'.live = q.live
  ports : q'.res.udp.host.ports = q.res.udp.host.ports
  bootstrap : q'.res.udp.host.bootstrap = q.res.udp.host.bootstrap
  held : q'.res.udp.host.held = q.res.udp.host.held
  sent : q'.res.udp.host.sent = q.res.udp.host.sent
  errors : q'.res.udp.errors = q.res.udp.errors
  ephemeralBinds : q'.res.udp.ephemeralBinds = q.res.udp.ephemeralBinds
  sending : q'.res.udp.sending = q.res.udp.sending ++ [packet.taken]
  pending : q'.res.pending = q.res.pending ++ [packet]

/-- The reached state is the old one with `packet` queued last. -/
theorem UdpReadyEnqueueReadback.eq {q q' : RunWithConfig} {packet : Udp.Host.PendingSend}
    (r : UdpReadyEnqueueReadback q q' packet) :
    q' = { q with res := { udp := { q.res.udp with sending := q.res.udp.sending ++ [packet.taken] },
                           pending := q.res.pending ++ [packet] } } := by
  obtain ⟨⟨⟨⟨_, _, _, _⟩, _, _, _⟩, _⟩, _⟩ := q
  obtain ⟨⟨⟨⟨_, _, _, _⟩, _, _, _⟩, _⟩, _⟩ := q'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := r
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9
  rfl

theorem pendingAtRow_append_one (i slot : Usize) (tagged : List (Usize × Udp.Host.PendingSend))
    (packet : Udp.Host.PendingSend) :
    pendingAtRow i (tagged ++ [(slot, packet)]) =
      if i = slot then pendingAtRow i tagged ++ [packet] else pendingAtRow i tagged := by
  simp only [pendingAtRow, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  by_cases h : i = slot
  · simp [h]
  · simp [h, Ne.symm h]

section ColdWildcardAppendReady

variable {UM UE U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
private abbrev uRowsApp (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- `ColdWildcardBody` reads the history only through the port of each handle. -/
theorem ColdWildcardBody.with_ups {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups ups' : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {occ : ColdWildcardOccurrence} {pos : Nat}
    {phase : ColdWildcardPhase}
    (b : ColdWildcardBody mem c s q ups n tagged occ pos phase)
    (hSame : ∀ i : Usize, handlePort ups' i = handlePort ups i) :
    ColdWildcardBody mem c s q ups' n tagged occ pos phase :=
  { b with
    far := fun i hi => (hSame i).trans (b.far i hi)
    emptyRow := fun i hi hRow =>
      let old := b.emptyRow i hi hRow
      ⟨old.1, old.2.1, (hSame i).trans old.2.2⟩
    fifoOther := fun i sock hi hNe hRow =>
      let old := b.fifoOther i sock hi hNe hRow
      { old with handle := (hSame i).trans old.handle }
    fifoAtSlot := by
      obtain ⟨sock, hRow, hAt⟩ := b.fifoAtSlot
      refine ⟨sock, hRow, ?_⟩
      cases phase with
      | unchecked => exact { hAt with handle := (hSame _).trans hAt.handle }
      | syncedHeld => exact ⟨hAt.1, { hAt.2 with handle := (hSame _).trans hAt.2.handle }⟩
      | prepared _ =>
        obtain ⟨h1, h2, h3, h4, h5, hRow⟩ := hAt
        exact ⟨h1, h2, h3, h4, h5, { hRow with handle := (hSame _).trans hRow.handle }⟩
      | pendingUnsentRefusal _ => exact { hAt with handle := (hSame _).trans hAt.handle } }

/-- The body after one ready packet is queued on `slot`: the row facts come from
the row writeback, the queue facts from `ColdWildcardReadyAppend`. -/
theorem ColdWildcardBody.append_ready {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {occ : ColdWildcardOccurrence} {pos : Nat}
    {phase : ColdWildcardPhase} {check : SourceCheck} {slot : Usize} {row : Socket U P}
    {tx' : Queue U P} {rows' : Rows} {newMeta : Usize → Meta} {data : Slice U8}
    {packet : Udp.Host.PendingSend}
    (b : ColdWildcardBody mem c s q ups n tagged occ pos phase)
    (hPhase : phase = .unchecked ∨ phase = .syncedHeld) (hCheck : phase.queuedCheck = some check)
    (slotLt : slot.val < n.val) (hRow : (uRowsApp mem).row s.rows slot = ok (some row))
    (hCount : (uRowsApp mem).count rows' = (uRowsApp mem).count s.rows)
    (hAt : (uRowsApp mem).row rows' slot = ok (some { row with tx := tx' }))
    (hOther : ∀ j, j ≠ slot → (uRowsApp mem).row rows' j = (uRowsApp mem).row s.rows j)
    (hReady : packet.resolution = .ready)
    (append : ColdWildcardReadyAppend mem c q.udp ups s.rows rows' tagged occ pos check
      slot row.tx tx' newMeta data packet) :
    ColdWildcardBody mem c { s with rows := rows' }
      { udp := { q.udp with sending := q.udp.sending ++ [packet.taken] }, pending := q.pending ++ [packet] }
      ups n (tagged ++ [(slot, packet)]) occ pos phase := by
  let row' : Socket U P := { row with tx := tx' }
  have hRows : ∀ i, (uRowsApp mem).row rows' i =
      if i = slot then ok (some row') else (uRowsApp mem).row s.rows i := fun i => by
    by_cases h : i = slot
    · subst h; simpa using hAt
    · simpa [h] using hOther i h
  -- A row read back is the written one or an old one.
  have hCases : ∀ {i sock}, (uRowsApp mem).row rows' i = ok (some sock) →
      (i = slot ∧ sock = row') ∨ (i ≠ slot ∧ (uRowsApp mem).row s.rows i = ok (some sock)) := by
    intro i sock hR
    rw [hRows] at hR
    by_cases h : i = slot
    · rw [ite_eq_left h] at hR; exact Or.inl ⟨h, (Option.some.inj (Library.ok_inj hR)).symm⟩
    · rw [ite_eq_right h] at hR; exact Or.inr ⟨h, hR⟩
  have hPend := fun i => pendingAtRow_append_one i slot tagged packet
  have hNonempty : tx'.len ≠ 0#usize := by
    intro h0
    cases append with
    | wildcardRow _ _ _ _ _ _ _ _ _ _ view _ _ _ => have := view.len; rw [h0] at this; simp at this
    | otherRow _ _ _ _ _ _ _ _ _ after _ _ _ _ _ =>
      have := after.view.len; rw [h0] at this; simp at this
  have hHead : ∀ {i p}, (pendingAtRow i tagged).head? = some p →
      (pendingAtRow i (tagged ++ [(slot, packet)])).head? = some p := by
    intro i p hp
    rw [hPend]
    split
    · rw [List.head?_append, hp]; rfl
    · exact hp
  have hAgrees : (q.pending ++ [packet]).map Udp.Host.PendingSend.taken =
      q.udp.sending ++ [packet.taken] := by
    rw [List.map_append, show q.pending.map _ = _ from b.agrees]; rfl
  have hMap : (tagged ++ [(slot, packet)]).map Prod.snd = q.pending ++ [packet] := by
    rw [List.map_append, b.queueMap]; rfl
  have hTags : ∀ e ∈ tagged ++ [(slot, packet)], e.1.val < n.val ∧
      ∃ sock, (uRowsApp mem).row rows' e.1 = ok (some sock) := by
    intro e he
    rcases List.mem_append.mp he with old | new
    · obtain ⟨hi, sock, hR⟩ := b.tagPresent e old
      refine ⟨hi, ?_⟩
      rw [hRows]; split
      · exact ⟨_, rfl⟩
      · exact ⟨sock, hR⟩
    · obtain rfl := List.mem_singleton.mp new
      exact ⟨slotLt, _, hAt⟩
  have hCount' : (uRowsApp mem).count rows' = ok n := hCount.trans b.count
  refine
    { b with
      count := hCount'
      slots := (udpSlotCount_replace (uRowsApp mem) b.count hCount' fun i _ => by
        rw [hRows]; split
        · rename_i h; subst h; exact ⟨fun _ => ⟨row, hRow⟩, fun _ => ⟨_, rfl⟩⟩
        · exact Iff.rfl).trans b.slots
      ports := fun p => ?_
      apart := fun i j si sj hi hj hRi hRj hPi hPj hNe => ?_
      perm := by
        have h := flatMap_filterMap_perm_map (n := n) (fun e he => (hTags e he).1)
        rwa [hMap, hAgrees] at h
      boot := boot_replace b.boot rfl slot row row' hRow hRows rfl rfl rfl rfl
      agrees := hAgrees
      queueMap := hMap
      headsOther := fun i sock hi hNe hR hLen => ?_
      headAtSlot := fun sock hR => ?_
      emptyRow := fun i hi hR => ?_
      fifoOther := fun i sock hi hNe hR => ?_
      fifoAtSlot := ?_
      tailsReady := fun i p hp => ?_
      tagPresent := hTags
      emptyReady := fun i sock hi hR hLen => ?_ }
  · rw [b.ports p]
    constructor
    · rintro ⟨i, si, hb, rfl⟩
      by_cases h : i = slot
      · subst h
        obtain rfl := Option.some.inj (Library.ok_inj (hb.row.symm.trans hRow))
        exact ⟨i, row', ⟨hb.lt, hAt, hb.bound⟩, rfl⟩
      · exact ⟨i, si, { hb with row := (hOther i h).trans hb.row }, rfl⟩
    · rintro ⟨i, si, hb, rfl⟩
      rcases hCases hb.row with ⟨rfl, rfl⟩ | ⟨_, old⟩
      · exact ⟨i, row, ⟨hb.lt, hRow, hb.bound⟩, rfl⟩
      · exact ⟨i, si, { hb with row := old }, rfl⟩
  · rcases hCases hRi with ⟨rfl, rfl⟩ | ⟨_, oldI⟩ <;> rcases hCases hRj with ⟨hJ, rfl⟩ | ⟨_, oldJ⟩
    · exact (hNe hJ.symm).elim
    · exact b.apart i j row sj hi hj hRow oldJ hPi hPj hNe
    · subst hJ; exact b.apart i j si row hi hj oldI hRow hPi hPj hNe
    · exact b.apart i j si sj hi hj oldI oldJ hPi hPj hNe
  · rcases hCases hR with ⟨rfl, rfl⟩ | ⟨_, old⟩
    · by_cases empty : row.tx.len = 0#usize
      · obtain ⟨es, met, pay, hTx⟩ := (b.fifoOther i row hi hNe hRow).tx
        have hNil : pendingAtRow i tagged = [] := by
          have h1 := hTx.view.len
          have h2 := List.Forall₂.length_eq hTx.sends
          rw [empty] at h1
          exact List.eq_nil_of_length_eq_zero (h2.symm.trans h1.symm)
        refine ⟨packet, by rw [hPend, ite_eq_left rfl, hNil]; rfl, ?_⟩
        change HeadResolution row.wait_v6 _
        rw [b.emptyReady i row hi hRow empty, hReady]
        exact .ready
      · obtain ⟨p, hp, status⟩ := b.headsOther i row hi hNe hRow empty
        exact ⟨p, hHead hp, status⟩
    · obtain ⟨p, hp, status⟩ := b.headsOther i sock hi hNe old hLen
      exact ⟨p, hHead hp, status⟩
  · obtain ⟨old, hOld, hWait⟩ : ∃ old, (uRowsApp mem).row s.rows occ.slot = ok (some old) ∧
        sock.wait_v6 = old.wait_v6 := by
      rcases hCases hR with ⟨hS, rfl⟩ | ⟨_, hOld⟩
      · exact ⟨row, hS ▸ hRow, rfl⟩
      · exact ⟨sock, hOld, rfl⟩
    have head := b.headAtSlot old hOld
    rcases hPhase with rfl | rfl <;>
    · dsimp only at head ⊢
      rw [hWait]
      split
      · rename_i h0; rwa [ite_eq_left h0] at head
      · rename_i h0
        rw [ite_eq_right h0] at head
        obtain ⟨p, hp, status⟩ := head
        exact ⟨p, hHead hp, status⟩
  · rw [hRows] at hR
    by_cases h : i = slot
    · rw [ite_eq_left h] at hR; cases Library.ok_inj hR
    · rw [ite_eq_right h] at hR
      rw [hPend, ite_eq_right h]
      exact b.emptyRow i hi hR
  · rw [hPend]
    rcases hCases hR with ⟨rfl, rfl⟩ | ⟨h, old⟩
    · rw [ite_eq_left rfl]
      have prior := b.fifoOther i row hi hNe hRow
      cases append with
      | wildcardRow hSame => exact (hNe hSame).elim
      | otherRow _ _ _ _ _ _ _ _ _ after _ _ _ _ _ =>
        exact ⟨prior.handle, RxQueue.socket prior.rx rfl rfl rfl rfl, ⟨_, _, _, after⟩⟩
    · rw [ite_eq_right h]
      have prior := b.fifoOther i sock hi hNe old
      exact ⟨prior.handle, prior.rx, prior.tx⟩
  · have goal : ∃ sock, (uRowsApp mem).row rows' occ.slot = ok (some sock) ∧
        ColdWildcardRow mem c { q.udp with sending := q.udp.sending ++ [packet.taken] } ups occ pos check
          sock (pendingAtRow occ.slot (tagged ++ [(slot, packet)])) := by
      rw [hPend]
      cases append with
      | wildcardRow hSame _ _ _ _ _ _ _ _ _ _ after _ _ =>
        subst hSame
        obtain ⟨check', sock, hCheck', hSock, prior⟩ := b.queued_row hPhase
        obtain rfl := Option.some.inj (Library.ok_inj (hSock.symm.trans hRow))
        rw [ite_eq_left rfl]
        exact ⟨_, hAt, prior.handle, RxQueue.socket prior.rx rfl rfl rfl rfl, ⟨_, _, _, _, _, after⟩⟩
      | otherRow different _ _ _ _ _ _ wildcard _ _ _ _ _ rowAfter queued =>
        rw [ite_eq_right (Ne.symm different)]
        exact ⟨wildcard, rowAfter, queued.handle, queued.rx, queued.tx⟩
    obtain ⟨sock, hSock, queued⟩ := goal
    refine ⟨sock, hSock, ?_⟩
    rcases hPhase with rfl | rfl
    · obtain rfl := Option.some.inj hCheck; exact queued
    · obtain rfl := Option.some.inj hCheck
      obtain ⟨_, _, fallback, _⟩ := b.fifoAtSlot
      exact ⟨fallback, queued⟩
  · rw [hPend] at hp
    by_cases chosen : i = slot
    · rw [ite_eq_left chosen, List.drop_append] at hp
      rcases List.mem_append.mp hp with old | new
      · exact b.tailsReady i p old
      · obtain rfl := List.mem_singleton.mp (List.mem_of_mem_drop new)
        exact hReady
    · rw [ite_eq_right chosen] at hp
      exact b.tailsReady i p hp
  · rcases hCases hR with ⟨rfl, rfl⟩ | ⟨_, old⟩
    · exact (hNonempty hLen).elim
    · exact b.emptyReady i sock hi old hLen

/-- A successful public `UdpSockets.send_slice` of an ordinary ready packet
carries the full cold wildcard state: the wildcard keeps its occurrence, place,
phase, and log, and `packet` is the last tagged send on the chosen row. The
caller gives the enqueue's `rfc/udp` run and history (`runs`, `kept`), the state
that run reaches (`readback`), and that the new history names the same port for
every handle (`handles`). -/
theorem coldWildcardAdmission_append_ready_from_send_slice
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {us us' : UdpSocks} {l es : List RetainedUdpEvent} {h hs : List UdpPullHistoryItem}
    {q q' : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {occ : ColdWildcardOccurrence} {pos : Nat} {phase : ColdWildcardPhase}
    {wcLog : List ColdWildcardEvent}
    {handle : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {slot : Usize} {row : Socket U P} {entry : sockets.UdpEntry}
    {loc : addresses.Address} {sc : SourceCheck} {packet : Udp.Host.PendingSend}
    (st : ColdWildcardTableState (udpMemOf udp) c₀ facts₀ n us.udp l h q tagged occ pos phase wcLog)
    (hPhase : phase = .unchecked ∨ phase = .syncedHeld)
    (inv : UdpSocketTableInv udp us) (hNz : handle.tag ≠ 0#u64)
    (input : UdpReadySendInput udp us handle data to_ slot row entry loc sc)
    (ready : OrdinaryReadySend (cfgWithLive c₀ q.live) q.res.udp.host.ports q.res.udp.host.bootstrap
      row to_ entry loc sc data packet)
    {RS MS : Std.Usize} {stack : fictionet_stack.Stack RS MS}
    (hSend : sockets.udp_calls.UdpSockets.send_slice udp us stack handle data to_ = ok (.Ok (), us'))
    (runs : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) (l ++ es) q')
    (kept : Kept (retainedUdpForm facts₀ c₀) udpPullReading (l ++ es) (h ++ hs))
    (readback : UdpReadyEnqueueReadback q q' packet)
    (handles : ∀ i : Usize, handlePort (ups (projectUdpHistory (h ++ hs))) i =
      handlePort (ups (projectUdpHistory h)) i) :
    ColdWildcardTableState (udpMemOf udp) c₀ facts₀ n us'.udp (l ++ es) (h ++ hs) q'
      (tagged ++ [(slot, packet)]) occ pos phase wcLog := by
  obtain ⟨check, tx', hCheck, slotLt, w, append⟩ :=
    st.body.send_slice_ready_queue storage entriesLaw hPhase inv hNz input ready hSend
  have body := (st.body.append_ready hPhase hCheck slotLt input.rowAt w.rowCount w.rowAt w.rowOther
    ready.resolution append).with_ups handles
  have hEq := readback.eq
  subst hEq
  refine ⟨runs, kept, by rw [w.udpFrame]; exact st.notUnfit, by rw [w.udpFrame]; exact body, ?_⟩
  intro hErr p hp
  rcases List.mem_append.mp hp with old | new
  · exact st.slotSound hErr p old
  · obtain rfl := List.mem_singleton.mp new
    rw [ready.resolution]; rfl

/-- The relation form of `coldWildcardAdmission_append_ready_from_send_slice`. -/
theorem coldWildcardAdmissionRel_append_ready_from_send_slice
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {us us' : UdpSocks} {l es : List RetainedUdpEvent} {h hs : List UdpPullHistoryItem}
    {q q' : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {occ : ColdWildcardOccurrence} {pos : Nat} {phase : ColdWildcardPhase}
    {wcLog : List ColdWildcardEvent}
    {handle : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {slot : Usize} {row : Socket U P} {entry : sockets.UdpEntry}
    {loc : addresses.Address} {sc : SourceCheck} {packet : Udp.Host.PendingSend}
    (st : ColdWildcardTableState (udpMemOf udp) c₀ facts₀ n us.udp l h q tagged occ pos phase wcLog)
    (hPhase : phase = .unchecked ∨ phase = .syncedHeld)
    (inv : UdpSocketTableInv udp us) (hNz : handle.tag ≠ 0#u64)
    (input : UdpReadySendInput udp us handle data to_ slot row entry loc sc)
    (ready : OrdinaryReadySend (cfgWithLive c₀ q.live) q.res.udp.host.ports q.res.udp.host.bootstrap
      row to_ entry loc sc data packet)
    {RS MS : Std.Usize} {stack : fictionet_stack.Stack RS MS}
    (hSend : sockets.udp_calls.UdpSockets.send_slice udp us stack handle data to_ = ok (.Ok (), us'))
    (runs : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) (l ++ es) q')
    (kept : Kept (retainedUdpForm facts₀ c₀) udpPullReading (l ++ es) (h ++ hs))
    (readback : UdpReadyEnqueueReadback q q' packet)
    (handles : ∀ i : Usize, handlePort (ups (projectUdpHistory (h ++ hs))) i =
      handlePort (ups (projectUdpHistory h)) i) :
    ColdWildcardAdmissionRel (udpMemOf udp) c₀ facts₀ n us'.udp (l ++ es) (h ++ hs)
      occ pos phase wcLog :=
  ⟨q', tagged ++ [(slot, packet)], coldWildcardAdmission_append_ready_from_send_slice storage entriesLaw
    st hPhase inv hNz input ready hSend runs kept readback handles⟩

end ColdWildcardAppendReady

#print axioms UdpReadyEnqueueReadback.eq
#print axioms ColdWildcardBody.with_ups
#print axioms ColdWildcardBody.append_ready
#print axioms coldWildcardAdmission_append_ready_from_send_slice
#print axioms coldWildcardAdmissionRel_append_ready_from_send_slice

end StackGlue.Poll
