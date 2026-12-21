/-
Public TCP socket close, teardown, and in-place data preservation on
`PollLiveStateByRows` over `AdmittedNativeEmptyRoutesStagedLive`.

Covers `TcpSockets.close`, `TcpSockets.abort`, `SocketSet.remove_tcp`,
`SocketSet.release_tcp`, `TcpSockets.consume`, and
`TcpSockets.send_room` + `writtenOver` + `TcpSockets.send_written`.
-/

import StackProofs.Top.Glue.PollPublicTcpLifecycleOpenOps
import FictionetStack.Groups.sockets_tcp_TcpSockets_free_if_settled
import FictionetStack.Groups.sockets_tcp_TcpSockets_name_at
import FictionetStack.Groups.sockets_InvalidHandle
import FictionetStack.Groups.sockets_tcp_TcpSockets_leave
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_send_room
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_send_written
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_consume
import FictionetStack.Groups.sockets_tcp_TcpSockets_release

set_option autoImplicit false

namespace StackGlue.Poll

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines Machines.Calls Machines.Storage
open UdpLayerTop (UdpPullHistoryItem)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)

private theorem list_set_opt_some {α : Type} (l : List α) (i : Nat) (x : α) :
    l.set_opt i (some x) = l.set i x := by
  induction l generalizing i with
  | nil => simp
  | cons _ _ ih => cases i <;> simp_all

section TcpIoOps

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


local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr

private theorem io_related_first_host_eq
    {s : iface.InterfaceOf R MB} {ss : Socks} {control : Control} {joined : Layers}
    (rel : RelatedByRows TcpRows s ss control joined) :
    joined.upper.first = { ss.tcp.host with rows := joined.upper.first.rows } :=
  congrArg (fun j : Layers => j.upper.first) rel.2

local notation "TcpBundleAt" devMtu:max init:max guard:max =>
  AdmittedClockJoinedBundle R MB tcp udp
    (tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst devMtu)
    (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
      (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
    r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
    r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ init guard

local notation "IoLive" b:max ll:max i:max m:max a:max s:max ss:max c:max j:max =>
  PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp m a)
    (AdmittedNativeEmptyRoutesStagedLive b ll) i s ss c j

private theorem tcp_free_if_settled_preserves_live (law : RowsLawful TcpRows)
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : TcpBundleAt deviceMtu bundleInitial headerGuard} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss : Socks} {ts ts' : TcpSocks} {control : Control}
    {joined : Layers} {at_ : Usize}
    (live : IoLive bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ts }) control joined)
    (run : sockets.tcp.TcpSockets.free_if_settled tcp ts at_ = ok ts') :
    ∃ final, IoLive bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ts' }) control final := by
  unfold sockets.tcp.TcpSockets.free_if_settled at run
  obtain ⟨⟨_, ts1⟩, hp, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨j1, l1⟩ := tcp_pull_reports_preserves_live law live hp
  obtain ⟨⟨_, t⟩, hs, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨j2, l2⟩ := tcp_settle_preserves_live law l1
    (ss' := { ss with tcp := { ts1 with host := t } }) rfl hs
  split at run
  · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    obtain ⟨⟨o, _⟩, _, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    cases o with
    | none => cases Library.ok_inj run; exact ⟨j2, tcp_meta_update_preserves_live l2 rfl rfl⟩
    | some _ => cases Library.ok_inj run; exact ⟨j2, tcp_meta_update_preserves_live l2 rfl rfl⟩
  · cases Library.ok_inj run; exact ⟨j2, l2⟩

private theorem tcp_remove_preserves_live (law : RowsLawful TcpRows)
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : TcpBundleAt deviceMtu bundleInitial headerGuard} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss : Socks} {ts ts' : TcpSocks} {control : Control}
    {joined : Layers} {at_ : Usize}
    (live : IoLive bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ts }) control joined)
    (run : sockets.tcp.TcpSockets.remove tcp ts at_ = ok ts') :
    ∃ final, IoLive bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ts' }) control final := by
  unfold sockets.tcp.TcpSockets.remove at run
  obtain ⟨⟨o, t⟩, hab, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨⟨t1, _⟩, hm, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  have ht1 : t1 = t := by cases o <;> exact (Library.ok_pair_inj hm).1.symm
  subst t1
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨ts1, hlv, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, l1⟩ := tcp_abort_at_preserves_live law live
    (ss' := { ss with tcp := { ts with host := t } }) rfl hab
  have l2 := tcp_meta_update_preserves_live (ss' := { ss with tcp := ts1 }) l1
    (by simpa using tcp_leave_host hlv) rfl
  exact tcp_free_if_settled_preserves_live law l2 run

/-- `TcpSockets.close` preserves `PollLiveStateByRows` unconditionally. -/
theorem public_tcp_close_preserves_live (law : RowsLawful TcpRows)
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : TcpBundleAt deviceMtu bundleInitial headerGuard} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss : Socks} {ts' : TcpSocks} {control : Control}
    {joined : Layers} {h : sockets.TcpHandle}
    {res : core.result.Result Unit sockets.InvalidHandle}
    (live : IoLive bundle linkLaws initial deviceMtu allowTcp s ss control joined)
    (run : sockets.tcp_calls.TcpSockets.close tcp ss.tcp h = ok (res, ts')) :
    ∃ final, IoLive bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ts' }) control final := by
  unfold sockets.tcp_calls.TcpSockets.close at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨cf, _, run⟩ := Library.bind_ok_inv run
  cases cf with
  | Break _ =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact ⟨joined, live⟩
  | Continue _ =>
    obtain ⟨ts1, hdr, run⟩ := Library.bind_ok_inv run
    have l1 := tcp_meta_update_preserves_live (ss' := { ss with tcp := ts1 }) live
      (tcp_drop_room_host hdr) rfl
    obtain ⟨⟨o, t⟩, hcl, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    obtain ⟨j2, l2⟩ := tcp_close_at_preserves_live law l1
      (ss' := { ss with tcp := { ts1 with host := t } }) rfl hcl
    cases o with
    | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact ⟨j2, l2⟩
    | some cres =>
      obtain ⟨⟨t1, _⟩, hm, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      have ht1 : t1 = t := by
        cases cres with
        | Ok _ => exact (Library.ok_pair_inj hm).1.symm
        | Err _ =>
          obtain ⟨_, _, hm⟩ := Library.bind_ok_inv hm
          exact (Library.ok_pair_inj hm).1.symm
      subst t1
      split at run
      · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact ⟨j2, l2⟩
      · obtain ⟨_, hmk, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
        exact ⟨j2, tcp_meta_update_preserves_live l2 (by simpa using tcp_mark_input_host hmk) rfl⟩

/-- `TcpSockets.abort` preserves `PollLiveStateByRows` unconditionally. -/
theorem public_tcp_abort_preserves_live (law : RowsLawful TcpRows)
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : TcpBundleAt deviceMtu bundleInitial headerGuard} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss : Socks} {ts' : TcpSocks} {control : Control}
    {joined : Layers} {h : sockets.TcpHandle}
    {res : core.result.Result Unit sockets.InvalidHandle}
    (live : IoLive bundle linkLaws initial deviceMtu allowTcp s ss control joined)
    (run : sockets.tcp_calls.TcpSockets.abort tcp ss.tcp h = ok (res, ts')) :
    ∃ final, IoLive bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ts' }) control final := by
  unfold sockets.tcp_calls.TcpSockets.abort at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨cf, _, run⟩ := Library.bind_ok_inv run
  cases cf with
  | Break _ =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact ⟨joined, live⟩
  | Continue _ =>
    obtain ⟨ts1, hdr, run⟩ := Library.bind_ok_inv run
    have l1 := tcp_meta_update_preserves_live (ss' := { ss with tcp := ts1 }) live
      (tcp_drop_room_host hdr) rfl
    obtain ⟨⟨o, t⟩, hab, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    obtain ⟨⟨t1, _⟩, hm, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    have ht1 : t1 = t := by cases o <;> exact (Library.ok_pair_inj hm).1.symm
    subst t1
    obtain ⟨j2, l2⟩ := tcp_abort_at_preserves_live law l1
      (ss' := { ss with tcp := { ts1 with host := t } }) rfl hab
    split at run
    · obtain ⟨_, hmk, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      exact ⟨j2, tcp_meta_update_preserves_live l2 (by simpa using tcp_mark_input_host hmk) rfl⟩
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact ⟨j2, l2⟩

/-- `SocketSet.remove_tcp` preserves `PollLiveStateByRows` unconditionally. -/
theorem public_tcp_remove_preserves_live (law : RowsLawful TcpRows)
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : TcpBundleAt deviceMtu bundleInitial headerGuard} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {control : Control} {joined : Layers}
    {h : sockets.TcpHandle} {res : core.result.Result Unit sockets.InvalidHandle}
    (live : IoLive bundle linkLaws initial deviceMtu allowTcp s ss control joined)
    (run : sockets.SocketSet.remove_tcp tcp udp ss h = ok (res, ss')) :
    ∃ final, IoLive bundle linkLaws initial deviceMtu allowTcp s ss' control final := by
  unfold sockets.SocketSet.remove_tcp at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨cf, _, run⟩ := Library.bind_ok_inv run
  cases cf with
  | Break _ =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact ⟨joined, live⟩
  | Continue _ =>
    obtain ⟨_, hrem, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    exact tcp_remove_preserves_live law (ts := ss.tcp) live hrem

/-- `SocketSet.release_tcp` preserves `PollLiveStateByRows` unconditionally. -/
theorem public_tcp_release_preserves_live (law : RowsLawful TcpRows)
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : TcpBundleAt deviceMtu bundleInitial headerGuard} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {control : Control} {joined : Layers}
    {h : sockets.TcpHandle} {res : core.result.Result Unit sockets.InvalidHandle}
    (live : IoLive bundle linkLaws initial deviceMtu allowTcp s ss control joined)
    (run : sockets.SocketSet.release_tcp tcp udp ss h = ok (res, ss')) :
    ∃ final, IoLive bundle linkLaws initial deviceMtu allowTcp s ss' control final := by
  unfold sockets.SocketSet.release_tcp at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨cf, _, run⟩ := Library.bind_ok_inv run
  cases cf with
  | Break _ =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact ⟨joined, live⟩
  | Continue _ =>
    obtain ⟨_, hrel, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    unfold sockets.tcp.TcpSockets.release at hrel
    obtain ⟨o, _, hrel⟩ := Library.bind_ok_inv hrel
    obtain ⟨⟨ts1, _⟩, hstep, hrel⟩ := Library.bind_ok_inv hrel
    simp only [Std.uncurry_apply_pair] at hrel
    obtain ⟨j1, l1⟩ : ∃ j1, IoLive bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ts1 }) control j1 := by
      cases o with
      | none => obtain ⟨rfl, _⟩ := Library.ok_pair_inj hstep; exact ⟨joined, live⟩
      | some nm =>
        obtain ⟨⟨_, _⟩, hc, hstep⟩ := Library.bind_ok_inv hstep
        simp only [Std.uncurry_apply_pair] at hstep
        obtain ⟨_, _, hstep⟩ := Library.bind_ok_inv hstep
        obtain ⟨rfl, _⟩ := Library.ok_pair_inj hstep
        exact tcp_plain_host_call_preserves_live law (c := .Release nm)
          (fun _ _ _ h => nomatch h) (fun _ _ h => nomatch h) trivial live rfl hc
    split at hrel
    · exact ⟨j1, tcp_meta_update_preserves_live l1 (by simpa using tcp_leave_host hrel) rfl⟩
    · exact tcp_remove_preserves_live law l1 hrel

/-- `TcpSockets.consume` preserves `PollLiveStateByRows` unconditionally, matching
`inPlaceCall (.ReceiveRead nm n, emptyByteSlice)` when bytes are consumed. -/
theorem public_tcp_consume_preserves_live (law : RowsLawful TcpRows)
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : TcpBundleAt deviceMtu bundleInitial headerGuard} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss : Socks} {ts' : TcpSocks} {control : Control}
    {joined : Layers} {h : sockets.TcpHandle} {n : Usize}
    {res : core.result.Result Unit sockets.tcp.RecvError}
    (live : IoLive bundle linkLaws initial deviceMtu allowTcp s ss control joined)
    (run : sockets.tcp_data.TcpSockets.consume tcp ss.tcp h n = ok (res, ts')) :
    ∃ final, IoLive bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ts' }) control final := by
  unfold sockets.tcp_data.TcpSockets.consume at run
  obtain ⟨r, _, run⟩ := Library.bind_ok_inv run
  cases r with
  | Err _ => dsimp only at run; obtain ⟨_, hts⟩ := Library.ok_pair_inj run; rw [← hts]; exact ⟨joined, live⟩
  | Ok _ =>
    dsimp only at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨cf, _, run⟩ := Library.bind_ok_inv run
    cases cf with
    | Break _ =>
      dsimp only at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, hts⟩ := Library.ok_pair_inj run; rw [← hts]; exact ⟨joined, live⟩
    | Continue nm =>
      dsimp only at run
      split at run
      · obtain ⟨_, hts⟩ := Library.ok_pair_inj run; rw [← hts]; exact ⟨joined, live⟩
      · obtain ⟨⟨first, second⟩, hread, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        split at run
        · obtain ⟨_, hts⟩ := Library.ok_pair_inj run; rw [← hts]; exact ⟨joined, live⟩
        · obtain ⟨ts1, hmk, run⟩ := Library.bind_ok_inv run
          obtain ⟨⟨ans, t⟩, hc, run⟩ := Library.bind_ok_inv run
          simp only [Std.uncurry_apply_pair] at run
          obtain ⟨_, hts⟩ := Library.ok_pair_inj run
          rw [← hts]
          have hHostEq := io_related_first_host_eq live.related
          have hts1Host := tcp_mark_input_host hmk
          have hreadR := (tcp_readable_rows live.related.1).trans hread
          obtain ⟨outRows, hc', hagree, htb⟩ :=
            tcp_host_call_rows law (hts1Host.symm ▸ live.related.1) hc
          have hInPlace : (tcpHostApiWithSettleOn Tcp deviceMtu).call joined.upper.first ts1.now
              (.inl (.ReceiveRead nm n, emptyByteSlice)) =
              ok (.inl (ans, first.val ++ second.val), { t with rows := outRows }) := by
            rw [hHostEq]
            dsimp only [tcpHostApiWithSettleOn, TcpProtoSpec.HostCalls.inPlaceCall]
            rw [hreadR, Std.bind_ok, Std.uncurry_apply_pair]
            rw [hts1Host] at hc'
            rw [hc', Std.bind_ok, Std.uncurry_apply_pair, Std.bind_ok, Std.uncurry_apply_pair]
          exact tcp_settle_call_preserves_live live rfl (hts1Host ▸ htb) trivial hInPlace hagree

/-- In-place send (`TcpSockets.send_room` -> write `payload` into returned slice
via `writtenOver` -> `TcpSockets.send_written`) preserves `PollLiveStateByRows`,
matching `inPlaceCall (.SendWritten nm (Slice.len payload) false, payload)`. -/
theorem public_tcp_send_inplace_preserves_live (law : RowsLawful TcpRows)
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : TcpBundleAt deviceMtu bundleInitial headerGuard} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {s : iface.InterfaceOf R MB} {ss : Socks} {ts' : TcpSocks} {control : Control}
    {joined : Layers} {h : sockets.TcpHandle} {first payload : Slice U8}
    {back : core.result.Result (Slice U8) sockets.tcp.SendError → TcpSocks}
    {res : core.result.Result Unit sockets.tcp.SendError}
    (hNonempty : 0 < payload.val.length)
    (hFits : payload.val.length ≤ first.val.length)
    (live : IoLive bundle linkLaws initial deviceMtu allowTcp s ss control joined)
    (hRoom : sockets.tcp_data.TcpSockets.send_room tcp ss.tcp h = ok (.Ok first, back))
    (hWritten : sockets.tcp_data.TcpSockets.send_written tcp
      (back (.Ok (TcpProtoSpec.HostCalls.writtenOver first payload.val)))
      h (Slice.len payload) = ok (res, ts'))
    (hSent : res = .Ok ()) :
    ∃ final, IoLive bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ts' }) control final := by
  have hHostEq := io_related_first_host_eq live.related
  unfold sockets.tcp_data.TcpSockets.send_room at hRoom
  obtain ⟨r, hr, hRoom⟩ := Library.bind_ok_inv hRoom
  cases r with
  | Err _ => cases (Library.ok_pair_inj hRoom).1
  | Ok at_ =>
    obtain ⟨r1, hr1, hRoom⟩ := Library.bind_ok_inv hRoom
    cases r1 with
    | Err _ => cases (Library.ok_pair_inj hRoom).1
    | Ok nm =>
      obtain ⟨_, _, hRoom⟩ := Library.bind_ok_inv hRoom
      split at hRoom
      · obtain ⟨⟨o, srBackL⟩, hsrL, hRoom⟩ := Library.bind_ok_inv hRoom
        simp only [Std.uncurry_apply_pair] at hRoom
        cases o with
        | none => cases (Library.ok_pair_inj hRoom).1
        | some pair =>
          obtain ⟨first0, second0⟩ := pair
          obtain ⟨_, _, hRoom⟩ := Library.bind_ok_inv hRoom
          split at hRoom
          · cases (Library.ok_pair_inj hRoom).1
          · obtain ⟨⟨es, asMutBack⟩, hAsMut, hRoom⟩ := Library.bind_ok_inv hRoom
            simp only [Std.uncurry_apply_pair] at hRoom
            obtain ⟨⟨eo, getMutBack⟩, hGetMut, hRoom⟩ := Library.bind_ok_inv hRoom
            simp only [Std.uncurry_apply_pair] at hRoom
            obtain ⟨es0, ab0, hRef0, hMut0, hBackRef0⟩ := entriesLaw ss.tcp.entries
            obtain ⟨hesEq, habEq⟩ := Library.ok_pair_inj (hAsMut.symm.trans hMut0)
            subst es; subst asMutBack
            unfold sockets.tcp.TcpSockets.row_of at hr
            obtain ⟨atCast, hCast, hr⟩ := Library.bind_ok_inv hr
            rw [hRef0, Std.bind_ok] at hr
            obtain ⟨eoRef, hGetRef, hr⟩ := Library.bind_ok_inv hr
            have heoSome : ∃ e0, eoRef = some e0 ∧ e0.tag = h.tag ∧ atCast = at_ := by
              cases eoRef with
              | none => dsimp only at hr; cases Library.ok_inj hr
              | some e0 =>
                dsimp only at hr
                split at hr
                · rename_i htag; exact ⟨e0, rfl, htag, core.result.Result.Ok.inj (Library.ok_inj hr)⟩
                · cases Library.ok_inj hr
            obtain ⟨e0, heoRefEq, _, hatEq⟩ := heoSome
            subst atCast
            simp only [core.slice.Slice.get, core.slice.index.Usize.get] at hGetRef
            simp only [core.slice.Slice.get_mut] at hGetMut
            have hIdx : es0.val[at_.val]? = some e0 := by
              have h1 := Library.ok_inj hGetRef
              rw [heoRefEq] at h1
              simpa using h1
            have hAtLt : at_.val < es0.val.length := by
              by_contra hge
              have hnone : es0.val[at_.val]? = none := List.getElem?_eq_none (by omega)
              rw [hIdx] at hnone; cases hnone
            obtain ⟨heoEq, hGbEq⟩ := Library.ok_pair_inj hGetMut
            have heoEq' : eo = some e0 := by
              rw [← heoEq]; simpa using hIdx
            subst heoEq'
            subst getMutBack
            obtain ⟨hFirstEq, hBackEq⟩ := Library.ok_pair_inj hRoom
            cases hFirstEq; subst hBackEq
            unfold sockets.tcp_calls.TcpSockets.send_name sockets.tcp.TcpSockets.name_at at hr1
            rw [hRef0, Std.bind_ok] at hr1
            simp only [core.slice.Slice.get, core.slice.index.Usize.get] at hr1
            have hGetRef' : (es0[at_]?) = some e0 := by simpa using hIdx
            rw [hGetRef', Std.bind_ok] at hr1
            have hOpenedEq : e0.opened = some nm.generation ∧ nm.row = at_ := by
              cases ho : e0.opened with
              | none => simp only [ho, Std.bind_ok] at hr1; cases Library.ok_inj hr1
              | some g =>
                simp only [ho, Std.bind_ok] at hr1
                obtain ⟨_, _, hr1⟩ := Library.bind_ok_inv hr1
                split at hr1
                · have hnm := core.result.Result.Ok.inj (Library.ok_inj hr1)
                  exact ⟨by rw [← hnm], by rw [← hnm]⟩
                · cases Library.ok_inj hr1
            have hNmEq : nm = { row := at_, generation := nm.generation } := by
              cases nm; congr 1; exact hOpenedEq.2
            let eMid : sockets.TcpEntry := { e0 with room := Slice.len first, room_epoch := ss.tcp.epoch }
            let esMid : Slice sockets.TcpEntry := es0.set_opt at_ (some eMid)
            let tsMid := { ss.tcp with
              host := srBackL (some (TcpProtoSpec.HostCalls.writtenOver first payload.val, second0)),
              entries := ab0 esMid,
              touched := true,
              room_given := true }
            have hEsMidLen : esMid.length = es0.length := by
              simp [esMid, Slice.set_opt, Slice.length]
            have hMidRef : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref tsMid.entries =
                ok esMid := hBackRef0 esMid hEsMidLen
            unfold sockets.tcp_data.TcpSockets.send_written at hWritten
            dsimp only at hWritten
            obtain ⟨rwR, hrwR, hWritten⟩ := Library.bind_ok_inv hWritten
            cases rwR with
            | Err _ =>
              dsimp only at hWritten
              obtain ⟨hRes, _⟩ := Library.ok_pair_inj hWritten; rw [hSent] at hRes; cases hRes
            | Ok at2 =>
              dsimp only at hWritten
              have hat2 : at2 = at_ := by
                unfold sockets.tcp.TcpSockets.row_of at hrwR
                rw [hCast, Std.bind_ok] at hrwR
                obtain ⟨_, _, hrwR⟩ := Library.bind_ok_inv hrwR
                obtain ⟨eo2, _, hrwR⟩ := Library.bind_ok_inv hrwR
                cases eo2 with
                | none => dsimp only at hrwR; cases Library.ok_inj hrwR
                | some _ =>
                  dsimp only at hrwR
                  split at hrwR
                  · exact (core.result.Result.Ok.inj (Library.ok_inj hrwR)).symm
                  · cases Library.ok_inj hrwR
              subst at2
              obtain ⟨⟨_, _⟩, _, hWritten⟩ := Library.bind_ok_inv hWritten
              simp only [Std.uncurry_apply_pair] at hWritten
              obtain ⟨ts1, hdr, hWritten⟩ := Library.bind_ok_inv hWritten
              have hLenNz : ¬ (Slice.len payload = 0#usize) := by
                intro hz
                have h1 : (Slice.len payload).val = payload.val.length := Slice.len_val payload
                have h0 : (0#usize).val = 0 := rfl
                rw [hz] at h1; omega
              rw [ite_eq_right hLenNz] at hWritten
              split at hWritten
              · obtain ⟨hRes, _⟩ := Library.ok_pair_inj hWritten; rw [hSent] at hRes; cases hRes
              · obtain ⟨r2, hr2, hWritten⟩ := Library.bind_ok_inv hWritten
                obtain ⟨cf, hcf, hWritten⟩ := Library.bind_ok_inv hWritten
                cases r2 with
                | Err e =>
                  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
                  cases Library.ok_inj hcf
                  dsimp only at hWritten
                  obtain ⟨rErr, hfr, hWritten⟩ := Library.bind_ok_inv hWritten
                  obtain ⟨hRes, _⟩ := Library.ok_pair_inj hWritten
                  rw [hSent] at hRes; subst hRes
                  unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    core.convert.FromSame core.convert.FromSame.from at hfr
                  dsimp only at hfr
                  obtain ⟨_, _, hfr⟩ := Library.bind_ok_inv hfr
                  cases Library.ok_inj hfr
                | Ok nm2 =>
                  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
                  cases Library.ok_inj hcf
                  dsimp only at hWritten
                  have hNm2 : nm2 = nm := by
                    unfold sockets.tcp_calls.TcpSockets.send_name sockets.tcp.TcpSockets.name_at at hr2
                    unfold sockets.tcp_calls.TcpSockets.drop_room at hdr
                    obtain ⟨es1, ab1, hRef1, hMut1, hBackRef1⟩ := entriesLaw tsMid.entries
                    have hes1 : es1 = esMid := Library.ok_inj (hRef1.symm.trans hMidRef)
                    subst es1
                    rw [hMut1, Std.bind_ok, Std.uncurry_apply_pair] at hdr
                    simp only [core.slice.Slice.get_mut, Std.bind_ok, Std.uncurry_apply_pair] at hdr
                    have hMidIdx : esMid[at_]? = some eMid := by
                      simp [esMid, list_set_opt_some, hAtLt]
                    rw [hMidIdx] at hdr
                    cases Library.ok_inj hdr
                    let eDrop : sockets.TcpEntry := { eMid with room := 0#usize }
                    let esDrop : Slice sockets.TcpEntry := esMid.set_opt at_ (some eDrop)
                    have hEsDropLen : esDrop.length = esMid.length := by
                      simp [esDrop, Slice.set_opt, Slice.length]
                    have hRef2 : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref (ab1 esDrop) =
                        ok esDrop := hBackRef1 esDrop hEsDropLen
                    rw [hRef2, Std.bind_ok] at hr2
                    simp only [core.slice.Slice.get, core.slice.index.Usize.get] at hr2
                    have hAtLtMid : at_.val < esMid.val.length := by
                      have : esMid.val.length = es0.val.length := hEsMidLen
                      omega
                    have hDropIdx : esDrop[at_]? = some eDrop := by
                      simp [esDrop, list_set_opt_some, hAtLtMid]
                    rw [hDropIdx, Std.bind_ok] at hr2
                    have hOpenMatch :
                        (match e0.opened with
                          | none => ok none
                          | some g => ok (some ({ row := at_, generation := g } : fictionet_interface_streams.tcp.TcpName))) =
                        ok (some { row := at_, generation := nm.generation }) := by
                      rw [hOpenedEq.1]
                    change Std.bind (match e0.opened with
                        | none => ok none
                        | some g => ok (some ({ row := at_, generation := g } : fictionet_interface_streams.tcp.TcpName))) _ = _ at hr2
                    rw [hOpenMatch, Std.bind_ok] at hr2
                    obtain ⟨_, _, hr2⟩ := Library.bind_ok_inv hr2
                    split at hr2
                    · exact (core.result.Result.Ok.inj (Library.ok_inj hr2)).symm.trans hNmEq.symm
                    · cases Library.ok_inj hr2
                  subst nm2
                  obtain ⟨ts2, hmk, hWritten⟩ := Library.bind_ok_inv hWritten
                  obtain ⟨⟨tha, t⟩, hc, hWritten⟩ := Library.bind_ok_inv hWritten
                  simp only [Std.uncurry_apply_pair] at hWritten
                  have hts' : ts' = { ts2 with host := t } := by
                    cases tha <;> exact (Library.ok_pair_inj hWritten).2.symm
                  subst hts'
                  have hts2Host : ts2.host = tsMid.host :=
                    (tcp_mark_input_host hmk).trans (tcp_drop_room_host hdr)
                  obtain ⟨srBackR, hsrR, hsrProp⟩ :=
                    tcp_send_room_rows law live.related.1 hsrL
                  have hSecondSame : TcpProtoSpec.HostCalls.writtenOver second0
                      (payload.val.drop first.val.length) = second0 := by
                    rw [List.drop_eq_nil_of_le hFits]
                    apply Slice.ext
                    simp [TcpProtoSpec.HostCalls.writtenOver]
                  let midArg := some (TcpProtoSpec.HostCalls.writtenOver first payload.val, second0)
                  obtain ⟨hL0, hR0, hAg0⟩ := hsrProp midArg
                  have hMidAgree : RowsAgree TcpRows ts2.host.rows (srBackR midArg).rows := by
                    rw [hts2Host]; exact hAg0
                  have hMidRest : { ts2.host with rows := (srBackR midArg).rows } = srBackR midArg := by
                    rw [hts2Host]; dsimp only [tsMid]; rw [hL0, hR0]
                  obtain ⟨outRows, hc', hagree, htb⟩ := tcp_host_call_rows law hMidAgree hc
                  rw [hMidRest] at hc'
                  have hInPlace : (tcpHostApiWithSettleOn Tcp deviceMtu).call joined.upper.first ts2.now
                      (.inl (.SendWritten nm (Slice.len payload) false, payload)) =
                      ok (.inl (tha, []), { t with rows := outRows }) := by
                    rw [hHostEq]
                    dsimp only [tcpHostApiWithSettleOn, TcpProtoSpec.HostCalls.inPlaceCall]
                    rw [hsrR, Std.bind_ok, Std.uncurry_apply_pair]
                    dsimp only
                    rw [hSecondSame]
                    rw [hc', Std.bind_ok, Std.uncurry_apply_pair, Std.bind_ok, Std.uncurry_apply_pair]
                  have htbMid : ts2.host.too_big = ss.tcp.host.too_big := by
                    rw [hts2Host]; dsimp only [tsMid]; rw [hL0]
                  exact tcp_settle_call_preserves_live live rfl (htb.trans htbMid) trivial hInPlace hagree
      · cases (Library.ok_pair_inj hRoom).1

end TcpIoOps

#print axioms public_tcp_close_preserves_live
#print axioms public_tcp_abort_preserves_live
#print axioms public_tcp_remove_preserves_live
#print axioms public_tcp_release_preserves_live
#print axioms public_tcp_consume_preserves_live
#print axioms public_tcp_send_inplace_preserves_live

end StackGlue.Poll
