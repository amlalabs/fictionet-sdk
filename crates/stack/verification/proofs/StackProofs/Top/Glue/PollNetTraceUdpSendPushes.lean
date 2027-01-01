import StackProofs.Top.Glue.UdpSendSliceCall
import StackProofs.Top.Glue.PollNetTraceUdpSendAccept
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeTable

/-! # Every datagram a public call queues carries a check that is true then

Two public calls push on a UDP send queue: `send_slice` and `send_written`. From a reached
state, what either queues has the shape native code asks, and its check is the one
`UdpSendCheck` allows: none, `.Held` of a source the host holds at that call, or the mark of
a send from 0.0.0.0 under the permission. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

section Native

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- A taken push, on a queue that reads back: its datagram, of an allowed length, is behind those that waited. -/
theorem udpSendOut_pushed {mem : memory.Memory UM U P Rows Addr} {q q' : Queue U P} {es : List Meta} {met : Slice Meta}
    {pay : Slice U8} {loc rem : addresses.Address} {port : U16} {entry : Entry} {len : Usize} {data : List U8}
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst q es met pay)
    (out : SendOut mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst q es pay loc rem
      port entry len data true q') :
    ∃ at' waited met' pay', UdpSendPushed mem q q' es waited met met' pay pay' (UdpBuild.queueMeta loc rem port at' len entry) ∧
      octetsOf pay'.val (UdpBuild.queueMeta loc rem port at' len entry) = data ∧ LengthAllowed rem len :=
  have ⟨at', waited, met', pay', joined⟩ := out.joined rfl
  ⟨at', waited, met', pay', ⟨view, joined.view, joined.pay_len, joined.older, joined.packed⟩, joined.newest, joined.allowed⟩

/-- A taken `send_slice`: what it read, the datagram behind those that waited, and the one row it wrote. -/
theorem udpSockets_send_slice_pushed {im : IpMemory} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : UdpSocks} {handle : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {i : ifaceOn! lm im}
    (ran : sockets.udp_calls.UdpSockets.send_slice udp lm.mem im.mem before i handle data to_ = ok (.Ok (), after)) :
    ∃ slot row entry loc sc tx', UdpReadySendInput udp before i.stack handle data to_ slot row entry loc sc ∧
      UdpOptionsGo entry.ip_options to_.remote.address ∧
      (udpFront entry.ip_options entry.ip_options.count).length = entry.ip_options.count.len.val ∧
      (udpFront entry.ip_options entry.ip_options.count ++ data.val).length = (udpWhole entry (Slice.len data)).val ∧
      (∀ {es met pay}, View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
          (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.tx es met pay →
        SendOut (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
          row.tx es pay loc to_.remote.address to_.remote.port
          (.Outbound row.port sc 0#u8 entry.hop_limit entry.df_mode entry.ip_options.count)
          (udpWhole entry (Slice.len data)) (udpFront entry.ip_options entry.ip_options.count ++ data.val) true tx') ∧
      UdpSendRowWritten (udpMemOf udp) before.udp after.udp slot row { row with tx := tx' } := by
  cases udpSockets_send_slice_call storage entriesLaw ran with
  | @queued _ slot entry _ row tx loc sc selected found _ front pushed sizes rows _ _ frame go =>
    refine ⟨slot, row, entry, loc, sc, tx, ⟨selected.selected, rows.read, selected.read, udpSendEnds_taken found⟩, go, front, ?_, pushed,
      .of_tx ⟨by rw [frame], rows.count, rows.read, rows.wrote, rows.other⟩ sizes⟩
    rw [List.length_append, front, udpWhole_val found, Slice.len_val, Nat.add_comm]

end Native

/-- A successful push with the native call inputs available as data. -/
inductive UdpPushReceipt {p : PublicProfile} (before : p.State) : p.UdpTable → Type
  | slice (handle : sockets.UdpHandle) (data : Slice U8) (to_ : sockets.udp.UdpTo) {next : p.UdpTable}
      (ran : sockets.udp_calls.UdpSockets.send_slice p.udp p.link.mem p.ip.mem before.sockets.udp before.ifaceState handle data to_ =
        ok (.Ok (), next)) : UdpPushReceipt before next
  | written (handle : sockets.UdpHandle) {next : p.UdpTable}
      (ran : sockets.udp_calls.UdpSockets.send_written p.udp p.link.mem p.ip.mem before.sockets.udp before.ifaceState handle =
        ok (.Ok (), next)) : UdpPushReceipt before next

/-- The datagram identified by the native reads of this successful push. -/
inductive UdpPushReceipt.Sends {p : PublicProfile} (before : p.State) :
    {next : p.UdpTable} → UdpPushReceipt before next → PublicUdpSend → Prop
  | slice {handle : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
      {next : p.UdpTable} {slot : Usize} {row : Socket p.U p.P} {entry : sockets.UdpEntry}
      {loc : addresses.Address} {check : SourceCheck}
      {ran : sockets.udp_calls.UdpSockets.send_slice p.udp p.link.mem p.ip.mem before.sockets.udp before.ifaceState handle data to_ =
        ok (.Ok (), next)}
      (input : UdpReadySendInput p.udp before.sockets.udp before.ifaceState.stack handle data to_ slot row entry loc check)
      (fit : UdpOptionsFit to_.remote.address entry.ip_options.count
        (udpFront entry.ip_options entry.ip_options.count ++ data.val).length) :
      Sends before (.slice handle data to_ ran)
        (publicUdpSendOf slot row entry to_ (udpFront entry.ip_options entry.ip_options.count ++ data.val) entry.ip_options.count
          loc check fit)
  | written {handle : sockets.UdpHandle} {next : p.UdpTable}
      {slot : Usize} {entry : sockets.UdpEntry} {row : Socket p.U p.P} {es : List Meta}
      {met : Slice Meta} {pay : Slice U8} {loc : addresses.Address} {check : SourceCheck}
      {ran : sockets.udp_calls.UdpSockets.send_written p.udp p.link.mem p.ip.mem before.sockets.udp before.ifaceState handle =
        ok (.Ok (), next)}
      (selected : UdpSplitEntryAt p.udp before.sockets.udp handle slot entry)
      (read : (udpRowsOf p.udp).row before.sockets.udp.udp.rows slot = ok (some row))
      (view : View (udpMemOf p.udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (udpMemOf p.udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.tx es met pay)
      (placed : udpSplitPlace p.udp row entry.pending.len = ok (some entry.pending.place))
      (found : udpSendEnds p.udp before.sockets.udp before.ifaceState.stack entry.df_mode row
        entry.pending.to entry.pending.len = ok (.Ok (loc, check)))
      (goes : udpMayGo before.ifaceState.stack row.bootstrap
        entry.pending.to.remote.address (loc, check) = ok true)
      (fit : UdpOptionsFit entry.pending.to.remote.address entry.pending.options
        (octetsOf pay.val (udpSplitMeta row entry loc check)).length) :
      Sends before (.written handle ran)
        (publicUdpSendOf slot row entry entry.pending.to (octetsOf pay.val (udpSplitMeta row entry loc check)) entry.pending.options
          loc check fit)

/-- The datagram `s` is last on its row in `next`, and nothing else of the rows changed. -/
structure UdpPublicPush {p : PublicProfile} (before : p.State) (model : PublicModel p) (next : p.UdpTable)
    (s : PublicUdpSend) : Prop where
  inside : s.slot.val < model.udpRows.val
  queued : ∃ row tx es waited met met' pay pay' m,
    UdpSendRowWritten (udpMemOf p.udp) before.sockets.udp.udp next.udp s.slot row { row with tx := tx } ∧
      UdpSendPushed (udpMemOf p.udp) row.tx tx es waited met met' pay pay' m ∧ UdpSendMeta s pay'.val m
  shape : UdpSendShape s
  /-- The check is true of the host the model has at the call. -/
  checked : ∀ q tagged, PublicSourceState (udpMemOf p.udp) model.base.udpCfg model.base.udpFacts model.udpRows
      before.sockets.udp.udp model.udp.ordinary model.udp.log.model q tagged model.udp.entries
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
      slot.val < model.udpRows.val := by
    intro slot row read
    by_contra past
    cases Library.ok_inj (read.symm.trans
      (laws.past _ _ _ reached.udp.carrier.table.rowCount (Nat.le_of_not_lt past)))
  cases call with
  | @slice handle data to_ next ran =>
    obtain ⟨slot, row, entry, loc, sc, tx, input, go, front, size, pushed, wrote⟩ :=
      udpSockets_send_slice_pushed storage p.storage.udpEntries ran
    have inside := within input.rowAt
    obtain ⟨es, met, pay, queue⟩ := (st₀.body.fifo slot row inside input.rowAt).tx
    obtain ⟨_, waited, met', pay', behind, newest, allowed⟩ := udpSendOut_pushed queue.view (pushed queue.view)
    obtain ⟨es', readEs, here⟩ := input.entryAt
    have fit := (reached.udp.rooms.words es' slot entry readEs here).fit go
      (len := (udpFront entry.ip_options entry.ip_options.count ++ data.val).length)
      (by rw [List.length_append, front]; exact Nat.le_add_right ..)
    have ends := udpSendEnds_of_run (st₀.checks slot row input.rowAt) st₀.sources input.source
    exact ⟨_, .slice (ran := ran) input fit, inside,
      ⟨row, tx, es, waited, met, met', pay, pay', _, wrote, behind, rfl, rfl, rfl, rfl, newest,
        size.symm,
          rfl, allowed⟩,
      ⟨ends.srcPort, ends.dstPort, ends.family, ends.nonzero⟩, fun q tagged st =>
        check_of_ends (udpSendEnds_of_run (st.checks slot row input.rowAt) st.sources input.source)
          (st.checks slot row input.rowAt).1⟩
  | written _ ran =>
    cases udpSockets_send_written_call storage p.storage.udpEntries ran with
    | @queued _ slot entry row tx loc check selected reserved placed _ appended rows _ frame found goes =>
    have inside := within rows.read
    obtain ⟨es, met, pay, queue⟩ := (st₀.body.fifo slot row inside rows.read).tx
    obtain ⟨waited, met', pay', view, length, keeps, bytes_, places, packed⟩ := appended.view queue.view
    have fits := (udpPlace_placement queue.view placed).fits
    have ends := udpSendEnds_of_run (st₀.checks slot row rows.read) st₀.sources (udpSendEnds_taken found)
    have size : (octetsOf pay.val (udpSplitMeta row entry loc check)).length = entry.pending.len.val := by
      have : pay.val.length = pay.length := rfl
      simp only [UdpQueue.octetsOf, udpSplitMeta, UdpBuild.queueMeta, List.length_take, List.length_drop]
      omega
    obtain ⟨_, readEs, here⟩ := selected.read
    obtain ⟨_, _, room⟩ := reached.udp.rooms.stand _ slot entry readEs here reserved
    exact ⟨_, .written (ran := ran) selected rows.read queue.view placed found goes (size.symm ▸ room.options), inside,
      ⟨row, tx, es, waited, met, met', pay, pay', _,
        .of_tx ⟨by rw [frame], rows.count, rows.read, rows.wrote, rows.other⟩
          (.of_reads queue.view.hmeta queue.view.hpay view.hmeta view.hpay places length),
        ⟨queue.view, view, length, keeps, packed⟩, rfl, rfl, rfl, rfl, bytes_, size.symm, rfl,
          udpSplitEnds_allowed (udpSendEnds_taken found)⟩,
      ⟨ends.srcPort, ends.dstPort, ends.family, ends.nonzero⟩, fun q tagged st =>
        check_of_ends (udpSendEnds_of_run (st.checks slot row rows.read) st.sources (udpSendEnds_taken found))
          (st.checks slot row rows.read).1⟩

/-- Read the accepted datagram and its queue position from the same checked push. -/
theorem UdpPublicPush.accepted {p : PublicProfile} {before : p.State} {model : PublicModel p} {next : p.UdpTable}
    {call : PublicCall p before (before.withUdp next)} {s : PublicUdpSend}
    (push : UdpPublicPush before model next s) (device : call.DeviceCalls [])
    (reached : PublicReached p before model) (table : UdpSocketOccupiedTable p.udp next model.udpRows)
    (rooms : UdpRoomsMade p.udp next) (ip : call.IpSteps [] := by exact rfl) :
    ∃ pos run added queue, UdpSendEvents s added ∧ queue.Holds s ∧
      call.Valid p model (model.udpQueued s pos run added queue) (udpSendSeen run added) ∧
      PublicReached p (before.withUdp next) (model.udpQueued s pos run added queue) := by
  obtain ⟨row, tx, es, waited, met, met', pay, pay', m, wrote, pushed, is_⟩ := push.queued
  obtain ⟨run, added, queue, events, holds, valid, there⟩ :=
    reached.udpAccepted device table rooms
      ⟨by rw [wrote.fields], by rw [wrote.fields]⟩ s es.length
      (fun q tagged st => st.pushed model.base.udpLayer.send_facts push.inside wrote pushed is_ push.shape
        (push.checked q tagged st)) ip
  exact ⟨es.length, run, added, queue, events, holds, valid, there⟩

#print axioms PublicReached.pushExact
end StackGlue.Poll
