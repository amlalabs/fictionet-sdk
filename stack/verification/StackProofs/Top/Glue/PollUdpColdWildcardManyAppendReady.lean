import StackProofs.Top.Glue.PollUdpColdWildcardManyAppendReadyBody
import StackProofs.Top.Glue.PollPublicRoutedUdpReadySend

/-! # A successful public ordinary ready send next to any number of queued cold wildcards

`coldWildcardMany_append_ready_from_send_slice`: from the many-wildcard relation,
a successful public `UdpSockets.send_slice` of an ordinary ready packet gives the
relation on the returned sockets. The tracked wildcards, the pending local
refusal, and the wildcard log are the same; the ordinary run gains the one
enqueue event `nativeReadyTake`, whose step `nativeReadyTake_step` proves.

The event's part of the boundary history is the caller's (`OrdinaryReadyHistory`):
the public send is not a call of the UDP layer, and none is made up here. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- The ordinary run `q` after `packet` is queued. -/
def readyEnqueued (q : RunWithConfig) (packet : Udp.Host.PendingSend) : RunWithConfig :=
  { q with res := { udp := { q.res.udp with sending := q.res.udp.sending ++ [packet.taken] },
                    pending := q.res.pending ++ [packet] } }

/-- The history items `hs` are exactly the boundary crossings of the enqueue
event, read after `h`. -/
structure OrdinaryReadyHistory (facts₀ : Udp.Host.Facts) (c₀ : Cfg) (q : RunWithConfig)
    (packet : Udp.Host.PendingSend) (h hs : List UdpPullHistoryItem) : Prop where
  below : (retainedUdpForm facts₀ c₀).below (nativeReadyTake facts₀ c₀ q packet) =
    tookBelow udpPullReading h hs
  above : (retainedUdpForm facts₀ c₀).above (nativeReadyTake facts₀ c₀ q packet) =
    tookAbove udpPullReading h hs
  up : List.Forall₂ udpPullReading.up (ups hs)
    ((retainedUdpForm facts₀ c₀).up (nativeReadyTake facts₀ c₀ q packet))
  down : List.Forall₂ udpPullReading.down (downs hs)
    ((retainedUdpForm facts₀ c₀).down (nativeReadyTake facts₀ c₀ q packet))

/-- What the caller gives about `packet` at the ordinary run `q`: it is the
ready packet of this native send, its SEND is allowed at the current
configuration, and `hs` is its boundary history. -/
structure OrdinaryReadyAccepted {U P : Type} (facts₀ : Udp.Host.Facts) (c₀ : Cfg) (q : RunWithConfig)
    (row : Socket U P) (to_ : sockets.udp.UdpTo) (entry : sockets.UdpEntry)
    (loc : addresses.Address) (sc : SourceCheck) (data : Slice U8)
    (packet : Udp.Host.PendingSend) (h hs : List UdpPullHistoryItem) : Prop where
  ready : OrdinaryReadySend (cfgWithLive c₀ q.live) q.res.udp.host.ports q.res.udp.host.bootstrap
    row to_ entry loc sc data packet
  fresh : packet.ended = false
  allowed : ∃ out, Udp.Host.SendAllowed ((effectiveConfigFacts facts₀ c₀ q.live).sendFacts
    q.res.udp.host.ports q.res.udp.host.bootstrap packet.request) packet.request
      (.sent out packet.reportedSource)
  history : OrdinaryReadyHistory facts₀ c₀ q packet h hs

/-- A history item that hands nothing up has no projected one either. -/
private theorem ups_project_one_nil (e : UdpPullHistoryItem) (none : ups [e] = []) :
    ups (projectUdpHistory [e]) = [] := by
  cases e with
  | up _ => simp at none
  | above asked => rcases asked with _ | _ | (_ | _) | _ <;> rfl
  | lost told => rcases told with _ | (_ | (_ | _ | _)) | _ <;> rfl
  | _ => rfl

private theorem ups_project_nil (hs : List UdpPullHistoryItem) (none : ups hs = []) :
    ups (projectUdpHistory hs) = [] := by
  induction hs with
  | nil => rfl
  | cons e rest ih =>
    rw [show e :: rest = [e] ++ rest from rfl, ups_append, List.append_eq_nil_iff] at none
    rw [show e :: rest = [e] ++ rest from rfl, projectUdpHistory_append, ups_append,
      ups_project_one_nil e none.1, ih none.2]
    rfl

/-- What stands for a taken send names no bound or closed handle. -/
private theorem handlePort_append_taken {old : List Up'} {hs : List UdpPullHistoryItem}
    {req : Udp.Host.SendRequest} {source : Option Udp.Host.Address}
    (up : List.Forall₂ udpPullReading.up (ups hs) [.inl (.taken req source)]) (i : Usize) :
    handlePort (old ++ ups (projectUdpHistory hs)) i = handlePort old i := by
  induction hs with
  | nil => cases up
  | cons e rest ih =>
    rw [show e :: rest = [e] ++ rest from rfl] at up ⊢
    rw [ups_append] at up
    rw [projectUdpHistory_append, ups_append]
    by_cases none : ups [e] = []
    · rw [none] at up
      rw [ups_project_one_nil e none]
      exact ih up
    · cases e with
      | up told =>
        obtain ⟨one, rest'⟩ := List.forall₂_cons.mp up
        rw [ups_project_nil rest (List.forall₂_nil_right_iff.mp rest'), List.append_nil]
        -- Only a bound or closed answer changes a port, and neither stands for a taken send.
        rcases told with _ | (⟨_ | (⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _), _⟩ | (_ | _ | _)) | _
        all_goals first
          | exact handlePort_append _ _ _
          | exact congrArg (handlePort · i) (List.append_nil old)
          | cases one
      | _ => exact (none rfl).elim

/-- The enqueue event's result names no bound or closed handle, so every handle
keeps its port. -/
theorem OrdinaryReadyHistory.handles {facts₀ : Udp.Host.Facts} {c₀ : Cfg} {q : RunWithConfig}
    {packet : Udp.Host.PendingSend} {h hs : List UdpPullHistoryItem}
    (history : OrdinaryReadyHistory facts₀ c₀ q packet h hs) (i : Usize) :
    handlePort (ups (projectUdpHistory (h ++ hs))) i = handlePort (ups (projectUdpHistory h)) i := by
  rw [projectUdpHistory_append, ups_append]
  exact handlePort_append_taken history.up i

/-- The enqueue event and its history items extend the kept history. -/
theorem OrdinaryReadyHistory.kept {facts₀ : Udp.Host.Facts} {c₀ : Cfg} {q q' : RunWithConfig}
    {packet : Udp.Host.PendingSend} {l : List RetainedUdpEvent} {h hs : List UdpPullHistoryItem}
    (history : OrdinaryReadyHistory facts₀ c₀ q packet h hs)
    (before : Kept (retainedUdpForm facts₀ c₀) udpPullReading l h)
    (runs : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀)
      (l ++ [nativeReadyTake facts₀ c₀ q packet]) q') :
    Kept (retainedUdpForm facts₀ c₀) udpPullReading
      (l ++ [nativeReadyTake facts₀ c₀ q packet]) (h ++ hs) :=
  kept_append_retained_events before ⟨q', runs⟩
    (by rw [List.flatMap_singleton]; exact history.below)
    (by rw [List.flatMap_singleton]; exact history.above)
    (by rw [Rfc.madeUp, List.flatMap_singleton]; exact history.up)
    (by rw [Rfc.madeDown, List.flatMap_singleton]; exact history.down)

section ColdWildcardManyAppendReady

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- The physical enqueue of an ordinary ready native send, independently of
which upper-boundary reading records it. -/
theorem ColdWildcardManyBody.send_slice_ready_queued
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {cfg : Cfg} {n : Usize}
    {us us' : UdpSocks} {up : List Up'}
    {q : Udp.Host.RunWithResolution} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {handle : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {slot : Usize} {row : Socket U P} {entry : sockets.UdpEntry}
    {loc : addresses.Address} {sc : SourceCheck} {packet : Udp.Host.PendingSend}
    (body : ColdWildcardManyBody (udpMemOf udp) cfg us.udp q up n tagged tracked refusal)
    (table : UdpSocketTableInv udp us) (tag : handle.tag ≠ 0#u64)
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (input : UdpReadySendInput udp us st handle data to_ slot row entry loc sc)
    (ready : OrdinaryReadySend cfg q.udp.host.ports q.udp.host.bootstrap row to_ entry loc sc data packet)
    (native : sockets.udp_calls.UdpSockets.send_slice udp us st handle data to_ = ok (.Ok (), us')) :
    ∃ tx' es waited met met' pay pay' at',
      UdpReadySendWriteback udp us us' data to_ slot row entry loc sc tx' ∧
      ColdWildcardManyReadyAppend (udpMemOf udp) cfg q.udp.host.ports q.udp.host.bootstrap
        tracked slot row.tx tx' (pendingAtRow slot tagged) packet data.val
        es waited met met' pay pay' (udpReadySendMeta row to_ entry loc sc data at') ∧
      ColdWildcardManyBody (udpMemOf udp) cfg us'.udp
        { q with udp := { q.udp with sending := q.udp.sending ++ [packet.taken] }, pending := q.pending ++ [packet] }
        up n (tagged ++ [(slot, packet)]) tracked refusal := by
  obtain ⟨tx', w⟩ := udpSockets_send_slice_ready_writeback storage entriesLaw table tag input native
  have slotLt : slot.val < n.val := by
    by_contra hPast
    have absent := storage.rows.2.2.1 _ _ slot body.count (Nat.le_of_not_lt hPast)
    cases Library.ok_inj (absent.symm.trans input.rowAt)
  obtain ⟨es, met, pay, queue⟩ := (body.fifo slot row slotLt input.rowAt).tx
  obtain ⟨at', waited, met', pay', payLength, view, keeps, reads, sent⟩ :=
    w.appended storage ready queue.view
  have appended := queue.append_ready view payLength keeps reads sent
  have next := body.append_ready slotLt input.rowAt w.rowCount w.rowAt w.rowOther
    ready.resolution appended
  refine ⟨tx', es, waited, met, met', pay, pay', at', w, appended, ?_⟩
  rw [w.udpFrame]
  exact next

/-- The state form: the caller names the ordinary run `q` and its tagged sends.
`packet` is the last tagged send, on the chosen row. -/
theorem coldWildcardManyTable_append_ready_from_send_slice
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {us us' : UdpSocks} {l : List RetainedUdpEvent} {h hs : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent}
    {handle : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {slot : Usize} {row : Socket U P} {entry : sockets.UdpEntry}
    {loc : addresses.Address} {sc : SourceCheck} {packet : Udp.Host.PendingSend}
    (st : ColdWildcardManyTableState (udpMemOf udp) c₀ facts₀ n us.udp l h q tagged tracked refusal wcLog)
    (inv : UdpSocketTableInv udp us) (hNz : handle.tag ≠ 0#u64)
    {RS MS : Std.Usize} {stack : fictionet_stack.Stack RS MS}
    (input : UdpReadySendInput udp us stack handle data to_ slot row entry loc sc)
    (accepted : OrdinaryReadyAccepted facts₀ c₀ q row to_ entry loc sc data packet h hs)
    (hSend : sockets.udp_calls.UdpSockets.send_slice udp us stack handle data to_ = ok (.Ok (), us')) :
    ∃ tx' es waited met met' pay pay' at',
      UdpReadySendWriteback udp us us' data to_ slot row entry loc sc tx' ∧
      ColdWildcardManyReadyAppend (udpMemOf udp) (cfgWithLive c₀ q.live) q.res.udp.host.ports
        q.res.udp.host.bootstrap tracked slot row.tx tx' (pendingAtRow slot tagged) packet data.val
        es waited met met' pay pay' (udpReadySendMeta row to_ entry loc sc data at') ∧
      ColdWildcardManyTableState (udpMemOf udp) c₀ facts₀ n us'.udp
        (l ++ [nativeReadyTake facts₀ c₀ q packet]) (h ++ hs) (readyEnqueued q packet)
        (tagged ++ [(slot, packet)]) tracked refusal wcLog := by
  obtain ⟨tx', es, waited, met, met', pay, pay', at', w, append, body⟩ :=
    st.body.send_slice_ready_queued storage entriesLaw inv hNz input accepted.ready hSend
  have runs := Rfc.Runs.snoc st.run
    (nativeReadyTake_step st.body.agrees accepted.ready.resolution accepted.fresh accepted.allowed)
  refine ⟨tx', es, waited, met, met', pay, pay', at', w, append, runs, accepted.history.kept st.kept runs,
    body.with_ups accepted.history.handles, ?_⟩
  intro hErr p hp
  rcases List.mem_append.mp hp with old | new
  · exact st.slotSound hErr p old
  · obtain rfl := List.mem_singleton.mp new
    rw [accepted.ready.resolution]; rfl

/-- A successful public `UdpSockets.send_slice` of an ordinary ready packet, from
the many-wildcard relation to the same relation on the returned sockets. Any
number of wildcards may be tracked, on the chosen row or on others, in any queued
phase, and a local refusal may be pending. `tracked`, `refusal`, and `wcLog` do
not change; the chosen row's FIFO gains the one ordinary entry, last. -/
theorem coldWildcardMany_append_ready_from_send_slice
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {us us' : UdpSocks} {l : List RetainedUdpEvent} {h hs : List UdpPullHistoryItem}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent}
    {handle : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {slot : Usize} {row : Socket U P} {entry : sockets.UdpEntry}
    {loc : addresses.Address} {sc : SourceCheck} {packet : Udp.Host.PendingSend}
    (rel : ColdWildcardManyRel (udpMemOf udp) c₀ facts₀ n us.udp l h tracked refusal wcLog)
    (inv : UdpSocketTableInv udp us) (hNz : handle.tag ≠ 0#u64)
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (input : UdpReadySendInput udp us st handle data to_ slot row entry loc sc)
    (accepted : ∀ q tagged,
      ColdWildcardManyTableState (udpMemOf udp) c₀ facts₀ n us.udp l h q tagged tracked refusal wcLog →
      OrdinaryReadyAccepted facts₀ c₀ q row to_ entry loc sc data packet h hs)
    (hSend : sockets.udp_calls.UdpSockets.send_slice udp us st handle data to_ = ok (.Ok (), us')) :
    ∃ q tagged tx' es waited met met' pay pay' at',
      UdpReadySendWriteback udp us us' data to_ slot row entry loc sc tx' ∧
      ColdWildcardManyReadyAppend (udpMemOf udp) (cfgWithLive c₀ q.live) q.res.udp.host.ports
        q.res.udp.host.bootstrap tracked slot row.tx tx' (pendingAtRow slot tagged) packet data.val
        es waited met met' pay pay' (udpReadySendMeta row to_ entry loc sc data at') ∧
      ColdWildcardManyRel (udpMemOf udp) c₀ facts₀ n us'.udp
        (l ++ [nativeReadyTake facts₀ c₀ q packet]) (h ++ hs) tracked refusal wcLog := by
  obtain ⟨q, tagged, st⟩ := rel
  obtain ⟨tx', es, waited, met, met', pay, pay', at', w, append, next⟩ :=
    coldWildcardManyTable_append_ready_from_send_slice storage entriesLaw st inv hNz input
      (accepted q tagged st) hSend
  exact ⟨q, tagged, tx', es, waited, met, met', pay, pay', at', w, append, _, _, next⟩

end ColdWildcardManyAppendReady

#print axioms OrdinaryReadyHistory.handles
#print axioms ColdWildcardManyBody.send_slice_ready_queued
#print axioms coldWildcardManyTable_append_ready_from_send_slice
#print axioms coldWildcardMany_append_ready_from_send_slice

end StackGlue.Poll
