import StackProofs.Top.Glue.PollPublicTcpSplitSendReach
import StackProofs.Top.Glue.PollPublicTcpSplitSendReplay
import StackProofs.Top.Glue.PollPublicTcpLifecycleStreamRows

/-! # The public state after either half of a split send

A refused `send_room` leaves the joined layers where they were. A lent room is the
write of `pollApiWithTcpRoomWrite`, with the caller's octets. A `send_written` that
reaches the layer is one SEND of the octets that lie past the held ones then. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines Machines.Calls Machines.Storage
open UdpLayerTop (UdpPullHistoryItem)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)
open TcpLayerTopInv (TcpStorageLaws RingWf bufLaw)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type}
variable {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
variable {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
variable {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop}
variable {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
variable {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
variable {bk₂ : fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
variable {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
variable {sz₂ : fictionet_interface_datagrams.IpSend U32 Unit → Nat → Prop}
variable {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {r₃ : Rfc E₃ B₃ U₃ W₃ D₃} {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpSettleCall TcpSettleAnswer} {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
  List (PollTcpEv TcpSettleCall TcpSettleAnswer) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
variable {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer} {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List UdpPullHistoryItem → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}
variable {bundleInitial : Joined R MB TM UM B G C O U P Rows Addr} {deviceMtu : U32}
variable {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
variable {linkLaws : LinkStagedClockLaws R MB Rel₁}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
/-- What the literal call did. -/
theorem NativeTcpSplitSend.observe
    (law : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst) {before after : State}
    (call : NativeTcpSplitSend tcp before after) : call.Observation := by
  cases call with
  | room _ _ _ octets ran _ returned _ =>
    have described := TcpSendRoomCall.of_run law (written := octets) ran
    rw [← returned] at described
    exact described
  | written _ _ _ ran _ => exact .of_run law ran

/-- The write, on the table with its other fields as they were. -/
theorem TcpEntryWritten.framed {before after : sockets.tcp.TcpSockets TM TE B G C O} {slot : Usize}
    {entry next : sockets.TcpEntry} (written : TcpEntryWritten tcp before after slot entry next) :
    TcpEntryWritten tcp before { before with entries := after.entries } slot entry next :=
  ⟨rfl, written.storage, written.table⟩

/-- One entry written over one that keeps its naming keeps every handle. -/
theorem TcpEntryWritten.metaEq {before after : sockets.tcp.TcpSockets TM TE B G C O} {slot : Usize}
    {entry next : sockets.TcpEntry} (written : TcpEntryWritten tcp before after slot entry next)
    (state : next.state = entry.state) (tag : next.tag = entry.tag)
    (generation : next.generation = entry.generation) : TcpEntriesMetaEq tcp before after := by
  intro entries read
  obtain ⟨old, new, readOld, readNew, length, atNew, others⟩ := written.other
  obtain rfl := Library.ok_inj (read.symm.trans readOld)
  obtain ⟨_, _, read', _, atOld, _⟩ := written.table
  obtain rfl := Library.ok_inj (read.symm.trans read')
  refine ⟨new, readNew, length, fun i was is_ was_ is => ?_⟩
  by_cases row : i = slot
  · subst row
    obtain rfl := Option.some.inj (atOld.symm.trans was_)
    obtain rfl := Option.some.inj (atNew.symm.trans is)
    exact ⟨state, tag, generation⟩
  · obtain rfl := Option.some.inj (was_.symm.trans ((others i row).symm.trans is))
    exact ⟨rfl, rfl, rfl⟩

/-- What the literal call kept. -/
theorem NativeTcpSplitSend.keeps
    (law : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst) {before after : State}
    (call : NativeTcpSplitSend tcp before after) : TcpSplitSendKeeps tcp before after := by
  have rest : after = { before with sockets := { before.sockets with tcp := after.sockets.tcp } } := by
    cases call <;> assumption
  have table : after.sockets.tcp = { before.sockets.tcp with
        host := after.sockets.tcp.host, entries := after.sockets.tcp.entries
        due_at := after.sockets.tcp.due_at, input := after.sockets.tcp.input
        touched := after.sockets.tcp.touched, room_given := after.sockets.tcp.room_given } ∧
      (after.sockets.tcp.entries = before.sockets.tcp.entries ∨ ∃ slot entry next,
        TcpEntryWritten tcp before.sockets.tcp { before.sockets.tcp with entries := after.sockets.tcp.entries }
          slot entry next ∧ next.state = entry.state ∧ next.tag = entry.tag ∧
          next.generation = entry.generation) := by
    have observed := call.observe law
    cases call with
    | room _ _ _ _ _ _ _ _ =>
      change TcpSendRoomCall tcp _ _ _ _ _ at observed
      generalize after.sockets.tcp = last at observed ⊢
      cases observed with
      | invalidHandle _ | noConnection _ _ | notSending _ _ _ | full _ _ _ _ _ => exact ⟨rfl, .inl rfl⟩
      | room _ _ _ _ _ left kept =>
        exact ⟨left.trans (by rw [left]), .inr ⟨_, _, _, kept, rfl, rfl, rfl⟩⟩
    | written _ _ _ _ _ =>
      change TcpSendWrittenCall tcp _ _ _ _ _ at observed
      generalize after.sockets.tcp = last at observed ⊢
      cases observed with
      | invalidHandle _ => exact ⟨rfl, .inl rfl⟩
      | zero _ _ cleared | invalidCount _ _ _ cleared | noConnection _ _ _ _ _ cleared =>
        exact ⟨cleared.frame.trans (by rw [cleared.frame]), .inr ⟨_, _, _, cleared.framed, rfl, rfl, rfl⟩⟩
      | called _ _ _ _ _ _ left cleared =>
        exact ⟨left.trans (by rw [left]), .inr ⟨_, _, _, cleared, rfl, rfl, rfl⟩⟩
  obtain ⟨frame, entries⟩ := table
  have naming : TcpEntriesMetaEq tcp before.sockets.tcp after.sockets.tcp ∧ ∀ handle,
      sockets.tcp.TcpSockets.row_of tcp after.sockets.tcp handle =
        sockets.tcp.TcpSockets.row_of tcp before.sockets.tcp handle := by
    rcases entries with same | ⟨_, _, _, written, state, tag, generation⟩
    · refine ⟨fun entries read => ?_, fun handle => ?_⟩
      · obtain ⟨entries', read', kept⟩ := TcpEntriesMetaEq.refl tcp before.sockets.tcp entries read
        exact ⟨entries', by rw [same]; exact read', kept⟩
      · unfold sockets.tcp.TcpSockets.row_of
        rw [same]
    · exact ⟨fun entries read => written.metaEq state tag generation entries read,
        fun handle => written.row_of tag handle⟩
  exact ⟨rest, by rw [rest], by rw [rest], by rw [rest], by rw [frame], by rw [frame], by rw [frame],
    by rw [frame], by rw [frame], by rw [frame], by rw [frame], naming.2, naming.1⟩

/-- The joined call that a split send made. `kept`: none. `filled`: the caller's octets
written in the room lent, and no SEND. `sent`: one SEND, which the layer answered; when
it took the octets, the ones recorded are those that lay in the buffer. -/
inductive TcpSplitSendReached (laws : TcpStorageLaws TcpMem) (deviceMtu : U32) (before after : State)
    (joined final : Layers) : Prop where
  | kept (same : final = joined)
      (host : RowsAgree TcpRows after.sockets.tcp.host.rows before.sockets.tcp.host.rows)
  | filled {handle : sockets.TcpHandle} {slot : Usize} {entry : sockets.TcpEntry}
      {connection : fictionet_interface_streams.tcp.TcpName} {first second written : Slice U8}
      {back : Option (Slice U8 × Slice U8) → Tcp TM B G C O}
      (selected : TcpEntryAt tcp before.sockets.tcp handle slot entry)
      (named : TcpSendNamed tcp before.sockets.tcp slot entry connection)
      (length : written.length = first.length)
      (lent : stream.Tcp.send_room TcpMem joined.upper.first connection = ok (some (first, second), back))
      (reached : final = { joined with upper := { joined.upper with first := back (some (written, second)) } })
  | sent {handle : sockets.TcpHandle} {slot count : Usize} {entry : sockets.TcpEntry}
      {connection : fictionet_interface_streams.tcp.TcpName} {octets : Slice U8}
      {said : fictionet_interface_streams.tcp.TcpHostAnswer}
      (selected : TcpEntryAt tcp before.sockets.tcp handle slot entry)
      (named : TcpSendNamed tcp before.sockets.tcp slot entry connection)
      (length : octets.length = count.val)
      (taken : said = .Taken → ∃ conn, (TcpRows).row before.sockets.tcp.host.rows slot = ok (some conn) ∧
        octets.val = tcpTail (bufLaw laws) conn.send_buffer count.val)
      (ran : (tcpHostApiWithSettleOn TcpMem deviceMtu).call joined.upper.first before.sockets.tcp.now
        (.inl (.SendWritten connection count false, octets)) = ok (.inl (said, []), final.upper.first))
      (reached : final = { joined with upper := { joined.upper with first := final.upper.first } })

/-- A write in a free room keeps the joined layers' history, whole or with Link's
clock behind. -/
theorem admittedStagedOuter_tcp_room_write {laws : TcpStorageLaws TcpMem} (kept : TcpRoomWriteKept laws Rel₃)
    {stack : Stack R MB} {joined : Layers} {rows : C}
    (held : TcpLayerTopFrameSendHeld.RowsHeld TcpMem laws joined.upper.first rows)
    (staged : AdmittedStagedOuter bundle linkLaws stack joined) :
    AdmittedStagedOuter bundle linkLaws stack
      { joined with upper := { joined.upper with first := { joined.upper.first with rows := rows } } } := by
  rcases staged with ⟨history, net, trans, low, ⟨tcpEvents, udpEvents, ⟨log, tcpRel⟩, udpRel, merge⟩, rest⟩ |
    ⟨target, bounded, history, net, trans, low, ⟨tcpEvents, udpEvents, ⟨log, tcpRel⟩, udpRel, merge⟩, rest⟩
  · exact .inl ⟨history, net, trans, low, ⟨tcpEvents, udpEvents, ⟨log, kept held tcpRel⟩, udpRel, merge⟩, rest⟩
  · exact .inr ⟨target, bounded, history, net, trans, low,
      ⟨tcpEvents, udpEvents, ⟨log, kept held tcpRel⟩, udpRel, merge⟩, rest⟩

end StackGlue.Poll
