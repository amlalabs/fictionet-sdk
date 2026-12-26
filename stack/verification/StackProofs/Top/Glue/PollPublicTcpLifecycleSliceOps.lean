/-
Public TCP slice I/O (`TcpSockets.send_slice` and `TcpSockets.recv_slice`)
preservation on `PollLiveStateByRows` over `AdmittedNativeEmptyRoutesStagedLive`.
-/

import StackProofs.Top.Glue.PollPublicTcpLifecycleLifts
import StackProofs.Effect.Sockets.TcpTableKept
import StackProofs.Top.Glue.PollPublicTcpLifecycleRingBridge
import StackProofs.Top.Glue.PollTcpReadInPlaceCall
import StackProofs.Top.Glue.PollTcpRecvNone
import StackProofs.Top.Glue.PollTcpWriteInPlace
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_send_slice
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_read_into
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_recv_none
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_recv_slice

set_option autoImplicit false

namespace StackGlue.Poll

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines Machines.Calls Machines.Storage
open UdpLayerTop (UdpPullHistoryItem)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)
open TcpLayerTopInv (RingWf)
open TcpLayerTopDataRing (ring_write_spec ring_front_spec ringBytes ringSlice_length)
open TcpProtoSpec.HostCalls (writtenOver)

section SliceOps

variable {R MB : Usize}
variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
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
variable {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
variable {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpSettleCall TcpSettleAnswer} {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
  List (PollTcpEv TcpSettleCall TcpSettleAnswer) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
variable {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer} {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
  List UdpPullHistoryItem → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}

local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr

local notation "TcpBundleAt" devMtu:max init:max =>
  AdmittedClockJoinedBundle R MB tcp udp
    (tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst devMtu)
    (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
      (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
    r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
    r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ init

local notation "SlLive" b:max ll:max i:max m:max a:max s:max ss:max c:max j:max =>
  PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp m a)
    (AdmittedNativeEmptyRoutesStagedLive b ll) i s ss c j

private theorem slice_related_first_host_eq
    {s : iface.InterfaceOf R MB} {ss : Socks} {control : Control} {joined : Layers}
    (rel : RelatedByRows TcpRows s ss control joined) :
    joined.upper.first = { ss.tcp.host with rows := joined.upper.first.rows } :=
  congrArg (fun j : Layers => j.upper.first) rel.2

/-- A call that leaves every row as it read, whatever else of the table it changed. -/
private theorem slice_rows_kept_live
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : TcpBundleAt deviceMtu bundleInitial} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss : Socks} {ts' : TcpSocks} {control : Control} {rows : C}
    (live : SlLive bundle linkLaws initial deviceMtu allowTcp s ss control joined)
    (hHost : ts'.host = { ss.tcp.host with rows }) (same : RowsAgree TcpRows rows ss.tcp.host.rows) :
    SlLive bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ts' }) control joined := by
  have hAg : RowsAgree TcpRows ts'.host.rows joined.upper.first.rows := by
    rw [hHost]; exact same.trans live.related.1
  refine ⟨⟨hAg, ?_⟩, live.prior, live.lastNowLeMax, live.clockMicros, live.linkDue,
    ⟨by rw [hHost]; exact live.quiet.1, live.quiet.2⟩,
    ⟨⟨live.startLive.1.socketsReady, live.startLive.1.lowerReady,
      live.startLive.1.lastNowLeMax, live.startLive.1.udpSources⟩,
      live.startLive.2.1, live.startLive.2.2.1, live.startLive.2.2.2⟩⟩
  conv_lhs => rw [live.related.2]
  simp only [joinedView, withTcpRows, hHost]

/-- `TcpSockets.send_slice` preserves `PollLiveStateByRows` when `Buffer` has
injective `AsRef`, the target row's send ring is well-formed, and (if positive
bytes are written) the row is live (`orphaned = false`) with
`(tcpCallClock ss.tcp).val ≤ row.now.val`. -/
theorem public_tcp_send_slice_preserves_live (law : RowsLawful TcpRows)
    (bufLw : PoolProofs.Lawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst)
    (bufInj : BufferAsRefInjective
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : TcpBundleAt deviceMtu bundleInitial} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss : Socks} {ts' : TcpSocks} {control : Control}
    {h : sockets.TcpHandle} {data : Slice U8}
    {res : core.result.Result Usize sockets.tcp.SendError}
    (live : SlLive bundle linkLaws initial deviceMtu allowTcp s ss control joined)
    (hRowReady : ∀ at_ row,
      layer.Rows.row TcpRows ss.tcp.host.rows at_ = ok (some row) →
      RingWf bufLw row.send_buffer ∧
      (∀ n, res = .Ok n → 0 < n.val →
        row.orphaned = false ∧ (tcpCallClock ss.tcp).val ≤ row.now.val))
    (run : sockets.tcp_data.TcpSockets.send_slice tcp ss.tcp h data = ok (res, ts')) :
    ∃ final, SlLive bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ts' }) control final := by
  have hHostEq := slice_related_first_host_eq live.related
  unfold sockets.tcp_data.TcpSockets.send_slice at run
  obtain ⟨r, _, run⟩ := Library.bind_ok_inv run
  cases r with
  | Err _ =>
    dsimp only at run
    obtain ⟨_, hts⟩ := Library.ok_pair_inj run; rw [← hts]; exact ⟨joined, live⟩
  | Ok at_ =>
    dsimp only at run
    obtain ⟨ts1, hdrop, run⟩ := Library.bind_ok_inv run
    have hts1Host : ts1.host = ss.tcp.host := by
      split at hdrop
      · exact tcp_drop_room_host hdrop
      · cases Library.ok_inj hdrop; rfl
    have hts1Now : ts1.now = ss.tcp.now := by
      split at hdrop
      · exact (StackEffect.Kept.drop_room_leaves (StackEffect.Kept.TableKept.refl _) _ hdrop).clock
      · cases Library.ok_inj hdrop; rfl
    obtain ⟨⟨r1, t⟩, hws, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    obtain ⟨hts'Host, hSaid⟩ : ts'.host = t ∧ ∀ count, r1 = .Ok count → res = .Ok count := by
      cases r1 with
      | Err _ =>
        dsimp only at run
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
        exact ⟨rfl, fun _ h => by cases h⟩
      | Ok count =>
        dsimp only at run
        split at run
        · obtain ⟨ts2, hmk, run⟩ := Library.bind_ok_inv run
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
          exact ⟨by simpa using tcp_mark_input_host hmk, fun _ h => by cases h; rfl⟩
        · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
          exact ⟨rfl, fun _ h => by cases h; rfl⟩
    rw [hts1Host, hts1Now] at hws
    cases tcp_write_send_at_outcome law bufLw bufInj (fun row hr => (hRowReady at_ row hr).1) hws with
    | kept rows _ same _ => exact ⟨joined, slice_rows_kept_live live hts'Host same⟩
    | wrote row back buffer count place open_ within written some_ =>
      obtain ⟨hWf, hRowPos⟩ := hRowReady at_ row (rowsLawful_row_of_row_mut law place)
      obtain ⟨hNotOrph, hClkLe⟩ := hRowPos count (hSaid count rfl) some_
      obtain ⟨val, putL, putR, brL, brR, hbk⟩ := live.related.1.borrow law at_
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (brL.symm.trans place)
      obtain ⟨payload, rows, _, hCall, hAgree⟩ := tcp_send_of_write (host := joined.upper.first) law bufLw bufInj
        (by rw [hHostEq]; exact brR) hNotOrph open_ within written some_ hWf (by rw [hHostEq]; exact hClkLe)
      have hInPlace : (tcpHostApiWithSettleOn TcpMem deviceMtu).call joined.upper.first ss.tcp.now
          (.inl (.SendWritten ⟨at_, row.generation⟩ count false, payload)) =
          ok (.inl (.Taken, []), { ts'.host with rows }) := by
        dsimp only [tcpHostApiWithSettleOn]
        rw [hCall, Std.bind_ok, Std.uncurry_apply_pair, hts'Host, hHostEq]
        rfl
      exact tcp_settle_call_preserves_live live rfl (by rw [hts'Host]) trivial hInPlace
        (by rw [hts'Host]; exact (hbk _).trans hAgree)

/-- `TcpSockets.recv_slice` preserves `PollLiveStateByRows` when the target
row's receive ring is well-formed and (if positive bytes are read)
`(tcpCallClock ss.tcp).val ≤ row.now.val`. -/
theorem public_tcp_recv_slice_preserves_live (law : RowsLawful TcpRows)
    (bufLw : PoolProofs.Lawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst)
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : TcpBundleAt deviceMtu bundleInitial} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss : Socks} {ts' : TcpSocks} {control : Control}
    {h : sockets.TcpHandle} {out out' : Slice U8}
    {res : core.result.Result Usize sockets.tcp.RecvError}
    (live : SlLive bundle linkLaws initial deviceMtu allowTcp s ss control joined)
    (hRowReady : ∀ at_ row,
      layer.Rows.row TcpRows ss.tcp.host.rows at_ = ok (some row) →
      RingWf bufLw row.recv_buffer ∧
      (∀ n, res = .Ok n → 0 < n.val → (tcpCallClock ss.tcp).val ≤ row.now.val))
    (run : sockets.tcp_data.TcpSockets.recv_slice tcp ss.tcp h out = ok (res, ts', out')) :
    ∃ final, SlLive bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ts' }) control final := by
  have hHostEq := slice_related_first_host_eq live.related
  have handleReadInto : ∀ {at_ : Usize},
      sockets.tcp_data.TcpSockets.read_into tcp ss.tcp at_ out = ok (res, ts', out') →
      ∃ final, SlLive bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ts' }) control final := by
    intro at_ hri
    obtain ⟨said, t, hrr, hHost, hSaid⟩ := tcp_read_into_outcome hri
    cases tcp_read_recv_at_outcome law bufLw (fun row hr => (hRowReady at_ row hr).1) hrr with
    | kept rows _ same _ => exact ⟨joined, slice_rows_kept_live live hHost same⟩
    | took row row1 back first second _ count place owned ready counted some_ _ consumed =>
      have hClk := (hRowReady at_ row (rowsLawful_row_of_row_mut law place)).2 count (hSaid _ _ rfl) some_
      obtain ⟨hread, hc⟩ := tcp_receive_of_read law place owned ready some_ (by omega) consumed hClk
      have hreadR := (tcp_readable_rows live.related.1).trans hread
      obtain ⟨outRows, hc', hagree, htb⟩ := tcp_host_call_rows law live.related.1 hc
      have hInPlace : (tcpHostApiWithSettleOn TcpMem deviceMtu).call joined.upper.first ss.tcp.now
          (.inl (.ReceiveRead ⟨at_, row.generation⟩ count, emptyByteSlice)) =
          ok (.inl (.Received count, first.val ++ second.val), { ts'.host with rows := outRows }) := by
        rw [hHostEq]
        dsimp only [tcpHostApiWithSettleOn, TcpProtoSpec.HostCalls.inPlaceCall]
        rw [hreadR, Std.bind_ok, Std.uncurry_apply_pair, hc', hHost]
        simp only [Std.bind_ok, Std.uncurry_apply_pair]
      exact tcp_settle_call_preserves_live live rfl (hHost ▸ htb) trivial hInPlace (hHost ▸ hagree)
  unfold sockets.tcp_data.TcpSockets.recv_slice at run
  obtain ⟨r, _, run⟩ := Library.bind_ok_inv run
  cases r with
  | Err _ =>
    dsimp only at run
    obtain ⟨_, h2⟩ := Library.ok_pair_inj run
    obtain ⟨hts, _⟩ := Prod.mk.inj h2
    rw [← hts]; exact ⟨joined, live⟩
  | Ok _ =>
    dsimp only at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · exact handleReadInto run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨_, h2⟩ := Library.ok_pair_inj run
        obtain ⟨hts, _⟩ := Prod.mk.inj h2
        rw [← hts]; exact ⟨joined, live⟩
      · rcases tcp_recv_none_cases run with ⟨_, _, rfl, _⟩ | ⟨_, run⟩
        · exact ⟨joined, live⟩
        · exact handleReadInto run

end SliceOps

#print axioms public_tcp_send_slice_preserves_live
#print axioms public_tcp_recv_slice_preserves_live

end StackGlue.Poll
