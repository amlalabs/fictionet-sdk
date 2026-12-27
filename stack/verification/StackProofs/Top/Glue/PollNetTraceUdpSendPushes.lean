import StackProofs.Top.Glue.UdpSendSliceCall
import StackProofs.Top.Glue.PollNetTraceUdpSendAccept
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeTable

/-! # Every datagram a public call queues carries a check that is true then

Two public calls push on a UDP send queue: `send_slice` and `send_written`. From a reached
state, what either queues has the shape native code asks, and its check is the one
`UdpSendCheck` allows: none, `.Held` of a source the host holds at that call, or the mark of
a send from 0.0.0.0 under the permission. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section Native

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- A taken `send_slice`: what it read, its push, and the one row it wrote. -/
theorem udpSockets_send_slice_pushed {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : UdpSocks} {handle : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (ran : sockets.udp_calls.UdpSockets.send_slice udp before st handle data to_ = ok (.Ok (), after)) :
    ∃ slot row entry loc sc tx', UdpReadySendInput udp before st handle data to_ slot row entry loc sc ∧
      Queue.push (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
        (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst row.tx loc to_.remote.address to_.remote.port
        (.Outbound row.port sc 0#u8 entry.hop_limit entry.df_mode) data = ok (true, tx') ∧
      UdpSendRowWritten (udpMemOf udp) before.udp after.udp slot row { row with tx := tx' } := by
  cases udpSockets_send_slice_call storage.rows entriesLaw ran with
  | @queued _ slot entry row tx loc sc selected found _ push rows _ frame =>
    exact ⟨slot, row, entry, loc, sc, tx, ⟨selected.selected, rows.read, selected.read, udpSendEnds_taken found⟩, push,
      by rw [frame], rows.count, rows.read, rows.wrote, rows.other, rfl, rfl, rfl, rfl, rfl⟩

/-- The push on a queue that is read: one datagram more, last, with the caller's octets. -/
theorem udpQueue_push_pushed {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem) {q q' : Queue U P}
    {es : List Meta} {met : Slice Meta} {pay data : Slice U8} {loc rem : addresses.Address} {port : U16} {entry : Entry}
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst q es met pay)
    (push : Queue.push mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst q loc rem port entry data =
        ok (true, q')) :
    ∃ at' waited met' pay', UdpSendPushed mem q q' es waited met met' pay pay'
        (UdpBuild.queueMeta loc rem port at' (Slice.len data) entry) ∧
      octetsOf pay'.val (UdpBuild.queueMeta loc rem port at' (Slice.len data) entry) = data.val := by
  obtain ⟨taken, tx₁, outRan, out⟩ := UdpLayerTop.push_joins _ _ _ _ (Lawful.of_chain storage.metas) (Lawful.of_chain storage.payload)
    view loc rem port entry data
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (outRan.symm.trans push))
  obtain ⟨at', waited, met', pay', queued⟩ := out.joined rfl
  exact ⟨at', waited, met', pay', ⟨view, queued.view, queued.pay_len, queued.older, queued.packed⟩, queued.newest⟩

end Native

/-- The send a taken `send_written` made: where the reservation says, from the source native
code found at this call, with the octets that lie in the run. -/
def udpWrittenSend {U P : Type} (slot : Usize) (row : Socket U P) (entry : sockets.UdpEntry) (loc : addresses.Address)
    (check : SourceCheck) (octets : List U8) : PublicUdpSend :=
  ⟨slot, entry.pending.to, row.port, octets, entry.hop_limit, entry.df_mode, loc, check⟩

/-- A public call that answered `Ok` after a push on a UDP send queue, and the table it left. -/
inductive UdpPushingCall {p : PublicProfile} (before : p.State) : p.UdpTable → Prop
  | slice {handle : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo} {next : p.UdpTable}
      (ran : sockets.udp_calls.UdpSockets.send_slice p.udp before.sockets.udp before.ifaceState.stack handle data to_ =
        ok (.Ok (), next)) : UdpPushingCall before next
  | written {handle : sockets.UdpHandle} {next : p.UdpTable}
      (ran : sockets.udp_calls.UdpSockets.send_written p.udp before.sockets.udp before.ifaceState.stack handle =
        ok (.Ok (), next)) : UdpPushingCall before next

/-- A successful push with the native call inputs available as data. -/
inductive UdpPushReceipt {p : PublicProfile} (before : p.State) : p.UdpTable → Type
  | slice (handle : sockets.UdpHandle) (data : Slice U8) (to_ : sockets.udp.UdpTo) {next : p.UdpTable}
      (ran : sockets.udp_calls.UdpSockets.send_slice p.udp before.sockets.udp before.ifaceState.stack handle data to_ =
        ok (.Ok (), next)) : UdpPushReceipt before next
  | written (handle : sockets.UdpHandle) {next : p.UdpTable}
      (ran : sockets.udp_calls.UdpSockets.send_written p.udp before.sockets.udp before.ifaceState.stack handle =
        ok (.Ok (), next)) : UdpPushReceipt before next

/-- The datagram identified by the native reads of this successful push. -/
inductive UdpPushReceipt.Sends {p : PublicProfile} (before : p.State) :
    {next : p.UdpTable} → UdpPushReceipt before next → PublicUdpSend → Prop
  | slice {handle : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
      {next : p.UdpTable} {slot : Usize} {row : Socket p.U p.P} {entry : sockets.UdpEntry}
      {loc : addresses.Address} {check : SourceCheck}
      {ran : sockets.udp_calls.UdpSockets.send_slice p.udp before.sockets.udp before.ifaceState.stack handle data to_ =
        ok (.Ok (), next)}
      (input : UdpReadySendInput p.udp before.sockets.udp before.ifaceState.stack handle data to_ slot row entry loc check) :
      Sends before (.slice handle data to_ ran) (publicUdpSendOf slot row entry to_ data loc check)
  | written {handle : sockets.UdpHandle} {next : p.UdpTable}
      {slot : Usize} {entry : sockets.UdpEntry} {row : Socket p.U p.P} {es : List Meta}
      {met : Slice Meta} {pay : Slice U8} {loc : addresses.Address} {check : SourceCheck}
      {ran : sockets.udp_calls.UdpSockets.send_written p.udp before.sockets.udp before.ifaceState.stack handle =
        ok (.Ok (), next)}
      (selected : UdpSplitEntryAt p.udp before.sockets.udp handle slot entry)
      (read : (udpRowsOf p.udp).row before.sockets.udp.udp.rows slot = ok (some row))
      (view : View (udpMemOf p.udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (udpMemOf p.udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.tx es met pay)
      (placed : udpSplitPlace p.udp row entry.pending.len = ok (some entry.pending.place))
      (found : udpSendEnds p.udp before.sockets.udp before.ifaceState.stack entry.df_mode row
        entry.pending.to entry.pending.len = ok (.Ok (loc, check)))
      (goes : udpSourceRefused before.ifaceState.stack row.bootstrap
        entry.pending.to.remote.address (loc, check) = ok false) :
      Sends before (.written handle ran) (udpWrittenSend slot row entry loc check (octetsOf pay.val (udpSplitMeta row entry loc check)))

/-- The datagram `s` is last on its row in `next`, and nothing else of the rows changed. -/
structure UdpPublicPush {p : PublicProfile} (before : p.State) (model : PublicModel p) (next : p.UdpTable)
    (s : PublicUdpSend) : Prop where
  inside : s.slot.val < model.base.udpRows.val
  queued : ∃ row tx es waited met met' pay pay' m,
    UdpSendRowWritten (udpMemOf p.udp) before.sockets.udp.udp next.udp s.slot row { row with tx := tx } ∧
      UdpSendPushed (udpMemOf p.udp) row.tx tx es waited met met' pay pay' m ∧ UdpSendMeta s pay'.val m
  shape : UdpSendShape s
  /-- The check is true of the host the model has at the call. -/
  checked : ∀ q tagged, PublicSourceState (udpMemOf p.udp) model.base.udpCfg model.base.udpFacts model.base.udpRows
      before.sockets.udp.udp model.udp.ordinary model.udp.log.model q tagged model.udp.entries model.udp.lookups
      model.udp.refusal →
    UdpSendCheck (cfgWithLive model.base.udpCfg q.live) s

/-- What native code found of a datagram, as the check it is queued with. -/
private theorem check_of_ends {U P : Type} {c : Cfg} {row : Socket U P} {s : PublicUdpSend}
    (ends : UdpSendEnds c row s.to_ s.source s.check) (permits : row.bootstrap = .Acquiring → c.boot = .Acquiring) :
    UdpSendCheck c s := by
  rcases ends.check with ⟨boot, permitted, _, zero⟩ | unchecked | held
  · refine .inr (.inr ⟨boot, ⟨_, zero, ?_⟩, permits permitted⟩)
    apply UScalar.eq_of_val_eq; rw [CodecMeaning.u32_from_be_bytes]; decide
  · exact .inl unchecked
  · exact .inr (.inl held)

/-- **Every push a public call makes from a reached state meets `UdpSendCheck`.** -/
theorem PublicReached.pushExact {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model) {next : p.UdpTable} (call : UdpPushReceipt before next) :
    ∃ s, UdpPushReceipt.Sends before call s ∧ UdpPublicPush before model next s := by
  have storage := p.storage.udpLayer
  have laws := udpRowsOkOfLawful storage.rows
  obtain ⟨_, q₀, tagged₀, st₀⟩ := reached.udp.carrier.rows
  have within : ∀ {slot : Usize} {row}, (udpRowsOf p.udp).row before.sockets.udp.udp.rows slot = ok (some row) →
      slot.val < model.base.udpRows.val := by
    intro slot row read
    by_contra past
    cases Library.ok_inj (read.symm.trans
      (laws.past _ _ _ reached.udp.carrier.table.rowCount (Nat.le_of_not_lt past)))
  cases call with
  | @slice handle data to_ next ran =>
    obtain ⟨slot, row, entry, loc, sc, tx, input, push, wrote⟩ :=
      udpSockets_send_slice_pushed storage p.storage.udpEntries ran
    have inside := within input.rowAt
    obtain ⟨es, met, pay, queue⟩ := (st₀.body.fifo slot row inside input.rowAt).tx
    obtain ⟨at', waited, met', pay', pushed, reads⟩ := udpQueue_push_pushed storage queue.view push
    have ends := udpSendEnds_of_run (st₀.checks slot row input.rowAt) st₀.sources input.source
    exact ⟨publicUdpSendOf slot row entry to_ data loc sc, .slice (ran := ran) input, inside,
      ⟨row, tx, es, waited, met, met', pay, pay', _, wrote, pushed, rfl, rfl, rfl, rfl, reads, by simp [publicUdpSendOf]⟩,
      ⟨ends.srcPort, ends.dstPort, ends.family, ends.nonzero⟩, fun q tagged st =>
        check_of_ends (udpSendEnds_of_run (st.checks slot row input.rowAt) st.sources input.source)
          (st.checks slot row input.rowAt).1⟩
  | written _ ran =>
    cases udpSockets_send_written_call storage p.storage.udpEntries ran with
    | @queued _ slot entry row tx loc check selected _ placed _ appended rows _ frame found goes =>
    have inside := within rows.read
    obtain ⟨es, met, pay, queue⟩ := (st₀.body.fifo slot row inside rows.read).tx
    obtain ⟨waited, met', pay', view, length, keeps, bytes_, _, packed⟩ := appended.view queue.view
    have fits := (udpPlace_placement queue.view placed).fits
    have ends := udpSendEnds_of_run (st₀.checks slot row rows.read) st₀.sources (udpSendEnds_taken found)
    refine ⟨udpWrittenSend slot row entry loc check (octetsOf pay.val (udpSplitMeta row entry loc check)),
      .written (ran := ran) selected rows.read queue.view placed found goes, inside,
      ⟨row, tx, es, waited, met, met', pay, pay', _,
        ⟨by rw [frame], rows.count, rows.read, rows.wrote, rows.other, rfl, rfl, rfl, rfl, rfl⟩,
        ⟨queue.view, view, length, keeps, packed⟩, rfl, rfl, rfl, rfl, bytes_, ?_⟩,
      ⟨ends.srcPort, ends.dstPort, ends.family, ends.nonzero⟩, fun q tagged st =>
        check_of_ends (udpSendEnds_of_run (st.checks slot row rows.read) st.sources (udpSendEnds_taken found))
          (st.checks slot row rows.read).1⟩
    show entry.pending.len.val = (octetsOf pay.val (udpSplitMeta row entry loc check)).length
    have : pay.val.length = pay.length := rfl
    simp only [octetsOf, udpSplitMeta, UdpBuild.queueMeta, List.length_take, List.length_drop]
    omega

/-- Every native push from a reached state admits a checked interpretation. -/
theorem PublicReached.push {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model) {next : p.UdpTable} (call : UdpPushingCall before next) :
    ∃ s, UdpPublicPush before model next s := by
  cases call with
  | @slice handle data to_ _ ran =>
    obtain ⟨s, _, pushed⟩ := reached.pushExact (.slice handle data to_ ran)
    exact ⟨s, pushed⟩
  | @written handle _ ran =>
    obtain ⟨s, _, pushed⟩ := reached.pushExact (.written handle ran)
    exact ⟨s, pushed⟩

/-- Read the accepted datagram and its queue position from the same checked push. -/
theorem UdpPublicPush.accepted {p : PublicProfile} {before : p.State} {model : PublicModel p} {next : p.UdpTable}
    {call : PublicCall p before (before.withUdp next)} {s : PublicUdpSend}
    (push : UdpPublicPush before model next s) (device : call.DeviceCalls [])
    (reached : PublicReached p before model) (table : UdpSocketOccupiedTable p.udp next model.base.udpRows)
    (rooms : UdpRoomsMade p.udp next) (ip : call.IpSteps [] := by exact rfl) :
    ∃ pos run added queue, UdpSendEvents s added ∧ queue.Holds s ∧
      call.Valid p model (model.udpQueued s pos run added queue) (udpSendSeen run added) ∧
      PublicReached p (before.withUdp next) (model.udpQueued s pos run added queue) := by
  obtain ⟨row, tx, es, waited, met, met', pay, pay', m, wrote, pushed, is_⟩ := push.queued
  obtain ⟨run, added, queue, events, holds, valid, there⟩ :=
    reached.udpAccepted device table rooms (by rw [wrote.fields]; exact ⟨rfl, rfl, rfl⟩) s es.length
      (fun q tagged st => st.pushed model.base.udpLayer.send_facts push.inside wrote pushed is_ push.shape
        (push.checked q tagged st)) ip
  exact ⟨es.length, run, added, queue, events, holds, valid, there⟩

/-- A call that pushed moves a reached state to a reached state. -/
theorem PublicCall.Steps.udpPushed {p : PublicProfile} {before : p.State} {model : PublicModel p} {next : p.UdpTable}
    {call : PublicCall p before (before.withUdp next)} (device : call.DeviceCalls [])
    (reached : PublicReached p before model) (table : UdpSocketOccupiedTable p.udp next model.base.udpRows)
    (rooms : UdpRoomsMade p.udp next) (push : UdpPushingCall before next)
    (ip : call.IpSteps [] := by exact rfl) : call.Steps model :=
  let ⟨_, checked⟩ := reached.push push
  let ⟨_, _, _, _, _, _, valid, there⟩ := checked.accepted device reached table rooms ip
  ⟨_, _, valid, there⟩

#print axioms PublicReached.pushExact
#print axioms PublicReached.push
#print axioms PublicCall.Steps.udpPushed

end StackGlue.Poll
