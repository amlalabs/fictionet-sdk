/-
Public TCP socket table, open, and options lifecycle preservation on
`PollLiveStateByRows` over `AdmittedNativeEmptyRoutesStagedLive`.

Covers `SocketSet.add_tcp`, `TcpSockets.listen`, `TcpSockets.connect`, and
`TcpSockets.set_options`.
-/

import StackProofs.Top.Glue.PollPublicTcpLifecycleLifts
import FictionetStack.Groups.sockets_tag_of
import FictionetStack.Groups.sockets_tcp_TcpSockets_give
import FictionetStack.Groups.sockets_tcp_TcpSockets_leave
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_abort_before_open
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_open_refused
import FictionetStack.Groups.sockets_tcp_calls_bad_remote
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_drop_room

set_option autoImplicit false

namespace StackGlue.Poll

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines Machines.Calls Machines.Storage
open UdpLayerTop (UdpPullHistoryItem)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)

section TcpOpenOps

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

local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr

/-- `TcpSockets.mark_input` leaves `host` unchanged. -/
theorem tcp_mark_input_host {ts ts' : TcpSocks}
    (run : sockets.tcp.TcpSockets.mark_input tcp ts = ok ts') :
    ts'.host = ts.host := by
  unfold sockets.tcp.TcpSockets.mark_input at run
  cases Library.ok_inj run; rfl

/-- `TcpSockets.drop_room` leaves `host` unchanged. -/
theorem tcp_drop_room_host {ts ts' : TcpSocks} {at_ : Usize}
    (run : sockets.tcp_calls.TcpSockets.drop_room tcp ts at_ = ok ts') :
    ts'.host = ts.host := by
  unfold sockets.tcp_calls.TcpSockets.drop_room at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨⟨o, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  cases o <;> (cases Library.ok_inj run; rfl)

/-- `TcpSockets.leave` leaves `host` unchanged. -/
theorem tcp_leave_host {ts ts' : TcpSocks} {at_ : Usize}
    (run : sockets.tcp.TcpSockets.leave tcp ts at_ = ok ts') :
    ts'.host = ts.host := by
  unfold sockets.tcp.TcpSockets.leave at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  simpa using tcp_mark_input_host run

local notation "TcpBundleAt" devMtu:max init:max guard:max =>
  AdmittedClockJoinedBundle R MB tcp udp
    (tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst devMtu)
    (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
      (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
    r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
    r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ init guard

local notation "Live" b:max ll:max i:max m:max a:max s:max ss:max c:max j:max =>
  PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp m a)
    (AdmittedNativeEmptyRoutesStagedLive b ll) i s ss c j

private theorem tcp_give_preserves_live (law : RowsLawful TcpRows)
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : TcpBundleAt deviceMtu bundleInitial headerGuard} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss : Socks} {ts ts' : TcpSocks} {control : Control}
    {nm : fictionet_interface_streams.tcp.TcpName}
    {setting : fictionet_interface_streams.tcp.TcpSetting}
    (live : Live bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ts }) control joined)
    (run : sockets.tcp.TcpSockets.give tcp ts nm setting = ok ts') :
    ∃ final, Live bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ts' }) control final := by
  unfold sockets.tcp.TcpSockets.give at run
  obtain ⟨ts1, hm, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, t⟩, hc, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  cases Library.ok_inj run
  have l1 := tcp_meta_update_preserves_live (ss' := { ss with tcp := ts1 }) live
    (tcp_mark_input_host hm) rfl
  exact tcp_plain_host_call_preserves_live law (c := .Set nm setting)
    (fun _ _ _ h => nomatch h) (fun _ _ h => nomatch h) trivial l1 rfl hc

private theorem tcp_give_each_preserves_live (law : RowsLawful TcpRows)
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : TcpBundleAt deviceMtu bundleInitial headerGuard} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss : Socks} {ts ts' : TcpSocks} {control : Control}
    {nm : fictionet_interface_streams.tcp.TcpName} {old new : sockets.tcp.Settings}
    (live : Live bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ts }) control joined)
    (run : sockets.tcp.TcpSockets.give_each tcp ts nm old new = ok ts') :
    ∃ final, Live bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ts' }) control final := by
  have stepOpt : ∀ {tsA tsB : TcpSocks} {jA : Layers} {cond : Bool}
      {st : fictionet_interface_streams.tcp.TcpSetting},
      Live bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := tsA }) control jA →
      (if cond then sockets.tcp.TcpSockets.give tcp tsA nm st else ok tsA) = ok tsB →
      ∃ jB, Live bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := tsB }) control jB := by
    intro tsA tsB jA cond st lA h
    split at h
    · exact tcp_give_preserves_live law lA h
    · cases Library.ok_inj h; exact ⟨jA, lA⟩
  unfold sockets.tcp.TcpSockets.give_each at run
  obtain ⟨ts1, h1, run⟩ := Library.bind_ok_inv run
  obtain ⟨j1, l1⟩ := stepOpt live h1
  obtain ⟨ts2, h2, run⟩ := Library.bind_ok_inv run
  obtain ⟨j2, l2⟩ := stepOpt l1 h2
  obtain ⟨ts3, h3, run⟩ := Library.bind_ok_inv run
  obtain ⟨j3, l3⟩ := stepOpt l2 h3
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨ts4, h4, run⟩ := Library.bind_ok_inv run
  obtain ⟨j4, l4⟩ : ∃ j4, Live bundle linkLaws initial deviceMtu allowTcp s
      ({ ss with tcp := ts4 }) control j4 := by
    split at h4
    · cases Library.ok_inj h4; exact ⟨j3, l3⟩
    · obtain ⟨_, _, hg⟩ := Library.bind_ok_inv h4
      exact tcp_give_preserves_live law l3 hg
  obtain ⟨ts5, h5, run⟩ := Library.bind_ok_inv run
  obtain ⟨j5, l5⟩ := stepOpt l4 h5
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨ts6, h6, run⟩ := Library.bind_ok_inv run
  obtain ⟨j6, l6⟩ : ∃ j6, Live bundle linkLaws initial deviceMtu allowTcp s
      ({ ss with tcp := ts6 }) control j6 := by
    split at h6
    · cases Library.ok_inj h6; exact ⟨j5, l5⟩
    · obtain ⟨_, _, hg⟩ := Library.bind_ok_inv h6
      exact tcp_give_preserves_live law l5 hg
  obtain ⟨ts7, h7, run⟩ := Library.bind_ok_inv run
  obtain ⟨j7, l7⟩ := stepOpt l6 h7
  split at run
  · obtain ⟨ts8, h8, h9⟩ := Library.bind_ok_inv run
    obtain ⟨j8, l8⟩ := tcp_give_preserves_live law l7 h8
    exact tcp_give_preserves_live law l8 h9
  · cases Library.ok_inj run; exact ⟨j7, l7⟩

private theorem tcp_give_changed_preserves_live (law : RowsLawful TcpRows)
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : TcpBundleAt deviceMtu bundleInitial headerGuard} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss : Socks} {ts ts' : TcpSocks} {control : Control}
    {nm : fictionet_interface_streams.tcp.TcpName} {old new : sockets.tcp.Settings}
    (live : Live bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ts }) control joined)
    (run : sockets.tcp.TcpSockets.give_changed tcp ts nm old new = ok ts') :
    ∃ final, Live bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ts' }) control final := by
  unfold sockets.tcp.TcpSockets.give_changed at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · cases Library.ok_inj run; exact ⟨joined, live⟩
  · exact tcp_give_each_preserves_live law live run

private theorem tcp_finish_open_preserves_live (law : RowsLawful TcpRows)
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : TcpBundleAt deviceMtu bundleInitial headerGuard} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss : Socks} {ts ts' : TcpSocks} {control : Control}
    {at_ : Usize} {nm : fictionet_interface_streams.tcp.TcpName}
    {listen : sockets.ListenEndpoint}
    (live : Live bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ts }) control joined)
    (run : sockets.tcp.TcpSockets.finish_open tcp ts at_ nm listen = ok ts') :
    ∃ final, Live bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ts' }) control final := by
  unfold sockets.tcp.TcpSockets.finish_open at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨ts1, hm, run⟩ := Library.bind_ok_inv run
  have l1 := tcp_meta_update_preserves_live (ss' := { ss with tcp := ts1 }) live
    (by simpa using tcp_mark_input_host hm) rfl
  exact tcp_give_changed_preserves_live law l1 run

private theorem tcp_abort_before_open_preserves_live (law : RowsLawful TcpRows)
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : TcpBundleAt deviceMtu bundleInitial headerGuard} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss : Socks} {ts ts' : TcpSocks} {control : Control}
    {at_ : Usize}
    (live : Live bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ts }) control joined)
    (run : sockets.tcp_calls.TcpSockets.abort_before_open tcp ts at_ = ok ts') :
    ∃ final, Live bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ts' }) control final := by
  unfold sockets.tcp_calls.TcpSockets.abort_before_open at run
  obtain ⟨⟨o, t⟩, hab, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨⟨t1, _⟩, hm, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  have ht1 : t1 = t := by cases o <;> exact (Library.ok_pair_inj hm).1.symm
  subst t1
  obtain ⟨j1, l1⟩ := tcp_abort_at_preserves_live law live
    (ss' := { ss with tcp := { ts with host := t } }) rfl hab
  split at run
  · exact ⟨j1, tcp_meta_update_preserves_live l1 (tcp_mark_input_host run) rfl⟩
  · cases Library.ok_inj run; exact ⟨j1, l1⟩

private theorem tcp_open_refused_preserves_live (law : RowsLawful TcpRows)
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : TcpBundleAt deviceMtu bundleInitial headerGuard} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss : Socks} {ts ts' : TcpSocks} {control : Control}
    {call : fictionet_interface_streams.tcp.TcpHostCall}
    {err : fictionet_interface_streams.tcp.TcpError}
    {res : core.result.Result fictionet_interface_streams.tcp.TcpName
      fictionet_interface_streams.tcp.TcpError}
    (hNotSend : ∀ nm n u, call ≠ .SendWritten nm n u)
    (hNotRecv : ∀ nm n, call ≠ .ReceiveRead nm n)
    (adm : TcpProtoSpec.HostCalls.tcpAdmits deviceMtu (call, emptyByteSlice))
    (live : Live bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ts }) control joined)
    (run : sockets.tcp_calls.TcpSockets.open_refused tcp ts call err = ok (res, ts')) :
    ∃ final, Live bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ts' }) control final := by
  unfold sockets.tcp_calls.TcpSockets.open_refused at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨⟨_, ts1⟩, hp, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    obtain ⟨j1, l1⟩ := tcp_pull_reports_preserves_live law live hp
    split at run
    · obtain ⟨⟨tha, t⟩, hc, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      have hts' : ts' = { ts1 with host := t } := by
        cases tha <;> exact (Library.ok_pair_inj run).2.symm
      subst hts'
      exact tcp_plain_host_call_preserves_live law (c := call) hNotSend hNotRecv adm l1 rfl hc
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      exact ⟨j1, l1⟩
  · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    exact ⟨joined, live⟩

private theorem tcp_open_passive_preserves_live (law : RowsLawful TcpRows)
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : TcpBundleAt deviceMtu bundleInitial headerGuard} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss : Socks} {ts ts' : TcpSocks} {control : Control}
    {at_ : Usize} {port : U16} {bound : fictionet_interface_streams.tcp.TcpBound}
    {res : core.result.Result fictionet_interface_streams.tcp.TcpName
      fictionet_interface_streams.tcp.TcpError}
    (live : Live bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ts }) control joined)
    (run : sockets.tcp_calls.TcpSockets.open_passive tcp ts at_ port bound = ok (res, ts')) :
    ∃ final, Live bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ts' }) control final := by
  unfold sockets.tcp_calls.TcpSockets.open_passive at run
  obtain ⟨⟨tha, t⟩, hc, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨j1, l1⟩ := tcp_plain_host_call_preserves_live law (c := .OpenPassive at_ port bound)
    (fun _ _ _ h => nomatch h) (fun _ _ h => nomatch h) trivial live
    (ss' := { ss with tcp := { ts with host := t } }) rfl hc
  cases tha with
  | Refused e =>
    exact tcp_open_refused_preserves_live law (call := .OpenPassive at_ port bound)
      (fun _ _ _ h => nomatch h) (fun _ _ h => nomatch h) trivial l1 run
  | Named _ | Taken | Received _ | Status _ =>
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    exact ⟨j1, l1⟩

private theorem tcp_open_active_once_preserves_live (law : RowsLawful TcpRows)
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : TcpBundleAt deviceMtu bundleInitial headerGuard} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss : Socks} {ts ts' : TcpSocks} {control : Control}
    {at_ : Usize} {ends : sockets.tcp_calls.Active}
    {res : core.result.Result fictionet_interface_streams.tcp.TcpName
      fictionet_interface_streams.tcp.TcpError}
    (v6Adm : ∀ a, ends.remote.address = .V6 a → TcpProtoSpec.HostCalls.tcpV6Device deviceMtu)
    (live : Live bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ts }) control joined)
    (run : sockets.tcp_calls.TcpSockets.open_active_once tcp ts at_ ends = ok (res, ts')) :
    ∃ final, Live bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ts' }) control final := by
  let call : fictionet_interface_streams.tcp.TcpHostCall :=
    .OpenActive at_ ends.local.address ends.local.port ends.remote.address ends.remote.port
  have adm : TcpProtoSpec.HostCalls.tcpAdmits deviceMtu (call, emptyByteSlice) := by
    unfold TcpProtoSpec.HostCalls.tcpAdmits
    dsimp only [call]
    cases hr : ends.remote.address with
    | V4 _ => cases ends.local.address <;> trivial
    | V6 a => cases ends.local.address <;> first | trivial | exact v6Adm a hr
  unfold sockets.tcp_calls.TcpSockets.open_active_once at run
  obtain ⟨⟨tha, t⟩, hc, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨j1, l1⟩ := tcp_plain_host_call_preserves_live law (c := call)
    (fun _ _ _ h => nomatch h) (fun _ _ h => nomatch h) adm live
    (ss' := { ss with tcp := { ts with host := t } }) rfl hc
  cases tha with
  | Refused e =>
    exact tcp_open_refused_preserves_live law (call := call)
      (fun _ _ _ h => nomatch h) (fun _ _ h => nomatch h) adm l1 run
  | Named _ | Taken | Received _ | Status _ =>
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    exact ⟨j1, l1⟩

private theorem tcp_retry_ephemeral_loop_preserves_live (law : RowsLawful TcpRows)
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : TcpBundleAt deviceMtu bundleInitial headerGuard} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss : Socks} {control : Control} {at_ : Usize}
    (ts : TcpSocks) (ends : sockets.tcp_calls.Active) (tries : U32)
    (v6Adm : ∀ a, ends.remote.address = .V6 a → TcpProtoSpec.HostCalls.tcpV6Device deviceMtu)
    {joined : Layers}
    (live : Live bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ts }) control joined)
    {res : core.result.Result fictionet_interface_streams.tcp.TcpName
      fictionet_interface_streams.tcp.TcpError} {ts' : TcpSocks}
    (run : sockets.tcp_calls.TcpSockets.retry_ephemeral_loop tcp ts at_ ends tries = ok (res, ts')) :
    ∃ final, Live bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ts' }) control final := by
  have hCount : ∃ cnt, sockets.tcp.EPHEMERAL_COUNT = ok cnt := by
    rw [sockets.tcp_calls.TcpSockets.retry_ephemeral_loop.eq_def] at run
    obtain ⟨cnt, hcnt, _⟩ := Library.bind_ok_inv run
    exact ⟨cnt, hcnt⟩
  obtain ⟨cnt, hcnt⟩ := hCount
  suffices ∀ (k : Nat) (ts0 : TcpSocks) (ends0 : sockets.tcp_calls.Active) (tr0 : U32)
      {j0 : Layers} {r0 : core.result.Result fictionet_interface_streams.tcp.TcpName
        fictionet_interface_streams.tcp.TcpError} {ts1 : TcpSocks},
      cnt.val - tr0.val ≤ k →
      (∀ a, ends0.remote.address = .V6 a → TcpProtoSpec.HostCalls.tcpV6Device deviceMtu) →
      Live bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ts0 }) control j0 →
      sockets.tcp_calls.TcpSockets.retry_ephemeral_loop tcp ts0 at_ ends0 tr0 = ok (r0, ts1) →
      ∃ final, Live bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ts1 }) control final by
    exact this (cnt.val - tries.val) ts ends tries (Nat.le_refl _) v6Adm live run
  intro k
  induction k with
  | zero =>
    intro ts0 ends0 tr0 j0 r0 ts1 hk _ l0 hcall
    rw [sockets.tcp_calls.TcpSockets.retry_ephemeral_loop.eq_def] at hcall
    rw [hcnt, Std.bind_ok] at hcall
    have hge : ¬ (tr0 < cnt) := by
      intro hlt; change tr0.val < cnt.val at hlt; omega
    rw [ite_eq_right hge] at hcall
    obtain ⟨_, hts⟩ := Library.ok_pair_inj hcall
    rw [← hts]; exact ⟨j0, l0⟩
  | succ k ih =>
    intro ts0 ends0 tr0 j0 r0 ts1 hk hv6 l0 hcall
    rw [sockets.tcp_calls.TcpSockets.retry_ephemeral_loop.eq_def] at hcall
    rw [hcnt, Std.bind_ok] at hcall
    split at hcall
    · rename_i hlt
      obtain ⟨p1, _, hcall⟩ := Library.bind_ok_inv hcall
      obtain ⟨tr1, htr1, hcall⟩ := Library.bind_ok_inv hcall
      have htr1v : tr1.val = tr0.val + 1 := by
        have hspec := UScalar.add_equiv tr0 1#u32
        rw [htr1] at hspec
        simpa using hspec.2.1
      obtain ⟨⟨r1, tsA⟩, ho, hcall⟩ := Library.bind_ok_inv hcall
      simp only [Std.uncurry_apply_pair] at hcall
      obtain ⟨jA, lA⟩ := tcp_open_active_once_preserves_live law
        (ends := { ends0 with «local» := { ends0.local with port := p1 } }) hv6 l0 ho
      obtain ⟨⟨tsB, _, _⟩, hm, hcall⟩ := Library.bind_ok_inv hcall
      simp only [Std.uncurry_apply_pair] at hcall
      have htsB : tsB = tsA := by
        cases r1 with
        | Ok _ => exact (Library.ok_pair_inj hm).1.symm
        | Err _ =>
          obtain ⟨_, _, hm⟩ := Library.bind_ok_inv hm
          exact (Library.ok_pair_inj hm).1.symm
      subst tsB
      split at hcall
      · exact ih tsA { ends0 with «local» := { ends0.local with port := p1 } } tr1
          (by change tr0.val < cnt.val at hlt; omega) hv6 lA hcall
      · obtain ⟨_, rfl⟩ := Library.ok_pair_inj hcall; exact ⟨jA, lA⟩
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj hcall; exact ⟨j0, l0⟩

/-- `SocketSet.add_tcp` preserves `PollLiveStateByRows` unconditionally. -/
theorem public_tcp_add_preserves_live
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : TcpBundleAt deviceMtu bundleInitial headerGuard} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {control : Control}
    {res : core.result.Result sockets.TcpHandle sockets.Full}
    (live : Live bundle linkLaws initial deviceMtu allowTcp s ss control joined)
    (run : sockets.SocketSet.add_tcp tcp udp ss = ok (res, ss')) :
    Live bundle linkLaws initial deviceMtu allowTcp s ss' control joined := by
  unfold sockets.SocketSet.add_tcp sockets.tcp.TcpSockets.add at run
  obtain ⟨⟨_, _⟩, hadd, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  obtain ⟨_, _, hadd⟩ := Library.bind_ok_inv hadd
  obtain ⟨⟨_, _, _⟩, _, hadd⟩ := Library.bind_ok_inv hadd
  simp only [Std.uncurry_apply_pair] at hadd
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj hadd
  exact tcp_meta_update_preserves_live live rfl rfl

/-- `TcpSockets.listen` preserves `PollLiveStateByRows` unconditionally. -/
theorem public_tcp_listen_preserves_live (law : RowsLawful TcpRows)
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : TcpBundleAt deviceMtu bundleInitial headerGuard} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss : Socks} {ts' : TcpSocks} {control : Control}
    {h : sockets.TcpHandle} {ep : sockets.ListenEndpoint}
    {res : core.result.Result Unit sockets.tcp.ListenError}
    (live : Live bundle linkLaws initial deviceMtu allowTcp s ss control joined)
    (run : sockets.tcp_calls.TcpSockets.listen tcp ss.tcp h ep = ok (res, ts')) :
    ∃ final, Live bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ts' }) control final := by
  have live0 : Live bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ss.tcp }) control joined := live
  unfold sockets.tcp_calls.TcpSockets.listen at run
  obtain ⟨r, _, run⟩ := Library.bind_ok_inv run
  cases r with
  | Err _ => dsimp only at run; obtain ⟨_, hts⟩ := Library.ok_pair_inj run; rw [← hts]; exact ⟨joined, live0⟩
  | Ok _ =>
    dsimp only at run
    split at run
    · obtain ⟨_, hts⟩ := Library.ok_pair_inj run; rw [← hts]; exact ⟨joined, live0⟩
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨r1, ts1⟩, hop, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      obtain ⟨j1, l1⟩ := tcp_open_passive_preserves_live law live0 hop
      cases r1 with
      | Ok _ =>
        obtain ⟨_, hfin, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
        exact tcp_finish_open_preserves_live law l1 hfin
      | Err _ =>
        obtain ⟨⟨_, ts2⟩, htw, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        obtain ⟨j2, l2⟩ : ∃ j2, Live bundle linkLaws initial deviceMtu allowTcp s
            ({ ss with tcp := ts2 }) control j2 := by
          unfold sockets.tcp_calls.TcpSockets.listen_after_time_wait at htw
          obtain ⟨_, _, htw⟩ := Library.bind_ok_inv htw
          obtain ⟨_, _, htw⟩ := Library.bind_ok_inv htw
          split at htw
          · obtain ⟨_, hab, htw⟩ := Library.bind_ok_inv htw
            obtain ⟨_, l1b⟩ := tcp_abort_before_open_preserves_live law l1 hab
            obtain ⟨⟨r3, _⟩, hop2, htw⟩ := Library.bind_ok_inv htw
            simp only [Std.uncurry_apply_pair] at htw
            obtain ⟨j2b, l2b⟩ := tcp_open_passive_preserves_live law l1b hop2
            cases r3 <;> (obtain ⟨_, rfl⟩ := Library.ok_pair_inj htw; exact ⟨j2b, l2b⟩)
          · obtain ⟨_, rfl⟩ := Library.ok_pair_inj htw; exact ⟨j1, l1⟩
        obtain ⟨cf, _, run⟩ := Library.bind_ok_inv run
        cases cf with
        | Continue _ =>
          obtain ⟨_, hfin, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
          exact tcp_finish_open_preserves_live law l2 hfin
        | Break _ =>
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
          exact ⟨j2, l2⟩

/-- `TcpSockets.connect` preserves `PollLiveStateByRows` when `Rel₃` fixes
`device_mtu = deviceMtu` and IPv6 remotes satisfy `tcpV6Device deviceMtu`. -/
theorem public_tcp_connect_preserves_live (law : RowsLawful TcpRows)
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : TcpBundleAt deviceMtu bundleInitial headerGuard} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    (fixedTcp : ∀ {st l h}, Rel₃ st l h → st.device_mtu = deviceMtu)
    {s : iface.InterfaceOf R MB} {ss : Socks} {ts' : TcpSocks}
    {cx' : iface.context.Context} {control : Control}
    {h : sockets.TcpHandle} {remote : sockets.Endpoint} {ep : sockets.ListenEndpoint}
    {res : core.result.Result Unit sockets.tcp.ConnectError}
    (v6Adm : ∀ a, remote.address = .V6 a → TcpProtoSpec.HostCalls.tcpV6Device deviceMtu)
    (live : Live bundle linkLaws initial deviceMtu allowTcp s ss control joined)
    (run : sockets.tcp_calls.TcpSockets.connect tcp ss.tcp h s.cx remote ep = ok (res, ts', cx')) :
    ∃ final, Live bundle linkLaws initial deviceMtu allowTcp
      ({ s with cx := cx' }) ({ ss with tcp := ts' }) control final := by
  have hostMtu : ∀ {j : Layers} {s0 : iface.InterfaceOf R MB} {ss0 : Socks},
      Live bundle linkLaws initial deviceMtu allowTcp s0 ss0 control j →
      ss0.tcp.host.device_mtu = s0.cx.device_ip_mtu := by
    intro j s0 ss0 l0
    have hRel₃ : ∃ l h, Rel₃ j.upper.first l h := by
      rcases l0.startLive.2.2.2 with stable | ⟨_, _, staged⟩
      · obtain ⟨_, _, _, _, ⟨_, _, ⟨log, tcpLive⟩, _, _⟩, _⟩ := stable
        exact ⟨log, _, tcpLive⟩
      · obtain ⟨_, _, _, _, ⟨_, _, ⟨log, tcpLive⟩, _, _⟩, _⟩ := staged
        exact ⟨log, _, tcpLive⟩
    obtain ⟨_, _, hr3⟩ := hRel₃
    have hEq : j.upper.first.device_mtu = ss0.tcp.host.device_mtu :=
      congrArg (fun x : Layers => x.upper.first.device_mtu) l0.related.2
    exact hEq.symm.trans ((fixedTcp hr3).trans l0.startLive.2.1.symm)
  unfold sockets.tcp_calls.TcpSockets.connect at run
  obtain ⟨r, _, run⟩ := Library.bind_ok_inv run
  cases r with
  | Err _ =>
    obtain ⟨_, h2⟩ := Library.ok_pair_inj run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2; exact ⟨joined, live⟩
  | Ok _ =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨cf, _, run⟩ := Library.bind_ok_inv run
      cases cf with
      | Break _ =>
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, h2⟩ := Library.ok_pair_inj run
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2; exact ⟨joined, live⟩
      | Continue val =>
        obtain ⟨_, drawn⟩ := val
        obtain ⟨⟨cx1, _⟩, hcx, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        have hcxKeep : cx1.device_ip_mtu = s.cx.device_ip_mtu ∧ cx1.addressing = s.cx.addressing := by
          split at hcx
          · unfold iface.context.Context.draw_port at hcx
            obtain ⟨⟨_, _⟩, hdp, hcx⟩ := Library.bind_ok_inv hcx
            simp only [Std.uncurry_apply_pair] at hcx
            obtain ⟨⟨_, _⟩, _, hdp⟩ := Library.bind_ok_inv hdp
            obtain ⟨_, rfl⟩ := Library.ok_pair_inj hdp
            obtain ⟨rfl, _⟩ := Library.ok_pair_inj hcx
            exact ⟨rfl, rfl⟩
          · obtain ⟨rfl, _⟩ := Library.ok_pair_inj hcx; exact ⟨rfl, rfl⟩
        have liveCx : Live bundle linkLaws initial deviceMtu allowTcp
            ({ s with cx := cx1 }) ({ ss with tcp := ss.tcp }) control joined :=
          iface_context_ports_preserves_live live hcxKeep.1 hcxKeep.2
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨ts1, hab, run⟩ := Library.bind_ok_inv run
        obtain ⟨j1, l1⟩ : ∃ j1, Live bundle linkLaws initial deviceMtu allowTcp
            ({ s with cx := cx1 }) ({ ss with tcp := ts1 }) control j1 := by
          split at hab
          · exact tcp_abort_before_open_preserves_live law liveCx hab
          · cases Library.ok_inj hab; exact ⟨joined, liveCx⟩
        obtain ⟨_, hi1, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, hmtu, run⟩ := Library.bind_ok_inv run
        unfold iface.context.Context.impl.device_ip_mtu at hi1
        cases Library.ok_inj hi1
        unfold Tcp.set_device_mtu at hmtu
        cases Library.ok_inj hmtu
        have hHostSame : ({ ts1.host with device_mtu := cx1.device_ip_mtu } :
            fictionet_layer_tcp.Tcp TM B G C O) = ts1.host := by
          have hm := hostMtu l1
          cases hts : ts1.host
          simp only [hts] at hm ⊢
          congr 1; exact hm.symm
        have l1' : Live bundle linkLaws initial deviceMtu allowTcp
            ({ s with cx := cx1 })
            ({ ss with tcp := { ts1 with host := { ts1.host with device_mtu := cx1.device_ip_mtu } } })
            control j1 :=
          tcp_meta_update_preserves_live l1 hHostSame rfl
        obtain ⟨⟨r2, ts2⟩, hoa, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        obtain ⟨j2, l2⟩ : ∃ j2, Live bundle linkLaws initial deviceMtu allowTcp
            ({ s with cx := cx1 }) ({ ss with tcp := ts2 }) control j2 := by
          unfold sockets.tcp_calls.TcpSockets.open_active at hoa
          obtain ⟨⟨r2a, ts2a⟩, ho1, hoa⟩ := Library.bind_ok_inv hoa
          simp only [Std.uncurry_apply_pair] at hoa
          obtain ⟨j2a, l2a⟩ := tcp_open_active_once_preserves_live law v6Adm l1' ho1
          cases r2a with
          | Ok _ => dsimp only at hoa; obtain ⟨_, hts⟩ := Library.ok_pair_inj hoa; rw [← hts]; exact ⟨j2a, l2a⟩
          | Err te =>
            dsimp only at hoa
            cases te with
            | ConnectionAlreadyExists =>
              dsimp only at hoa
              split at hoa
              · unfold sockets.tcp_calls.TcpSockets.retry_ephemeral at hoa
                exact tcp_retry_ephemeral_loop_preserves_live law ts2a _ 0#u32 v6Adm l2a hoa
              · obtain ⟨_, hts⟩ := Library.ok_pair_inj hoa; rw [← hts]; exact ⟨j2a, l2a⟩
            | ConnectionDoesNotExist | ConnectionClosing | RemoteSocketUnspecified
            | InvalidRemote | InsufficientResources | PortInUse =>
              dsimp only at hoa; obtain ⟨_, hts⟩ := Library.ok_pair_inj hoa; rw [← hts]; exact ⟨j2a, l2a⟩
        cases r2 with
        | Ok _ =>
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, hfin, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, h2⟩ := Library.ok_pair_inj run
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
          exact tcp_finish_open_preserves_live law l2 hfin
        | Err te =>
          have hEq : ts' = ts2 ∧ cx' = cx1 := by
            cases te <;> (obtain ⟨_, h2⟩ := Library.ok_pair_inj run; exact Prod.mk.inj h2.symm)
          obtain ⟨rfl, rfl⟩ := hEq; exact ⟨j2, l2⟩
    · obtain ⟨_, h2⟩ := Library.ok_pair_inj run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2; exact ⟨joined, live⟩

/-- `TcpSockets.set_options` preserves `PollLiveStateByRows` unconditionally. -/
theorem public_tcp_set_options_preserves_live (law : RowsLawful TcpRows)
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : TcpBundleAt deviceMtu bundleInitial headerGuard} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss : Socks} {ts' : TcpSocks} {control : Control}
    {h : sockets.TcpHandle} {opts : sockets.tcp.TcpOptions}
    {res : core.result.Result Unit sockets.tcp.OptionsError}
    (live : Live bundle linkLaws initial deviceMtu allowTcp s ss control joined)
    (run : sockets.tcp.TcpSockets.set_options tcp ss.tcp h opts = ok (res, ts')) :
    ∃ final, Live bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ts' }) control final := by
  unfold sockets.tcp.TcpSockets.set_options at run
  obtain ⟨r, _, run⟩ := Library.bind_ok_inv run
  cases r with
  | Err _ => obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact ⟨joined, live⟩
  | Ok _ =>
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    split at run
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact ⟨joined, live⟩
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      obtain ⟨t, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨o2, _, run⟩ := Library.bind_ok_inv run
      have l1 : Live bundle linkLaws initial deviceMtu allowTcp s
          ({ ss with tcp := { ss.tcp with entries := t } }) control joined :=
        tcp_meta_update_preserves_live live rfl rfl
      cases o2 with
      | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact ⟨joined, l1⟩
      | some _ =>
        obtain ⟨_, hg, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
        exact tcp_give_changed_preserves_live law l1 hg

end TcpOpenOps

#print axioms public_tcp_add_preserves_live
#print axioms public_tcp_listen_preserves_live
#print axioms public_tcp_connect_preserves_live
#print axioms public_tcp_set_options_preserves_live

end StackGlue.Poll
