import StackProofs.Top.Glue.PollBuilderPrePollTcpConnect
import StackProofs.Top.Glue.PollPublicTcpLifecycleSliceOps
import StackProofs.Top.Glue.PollEntryTcpEventMtuOpenPassive

/-! # Pre-poll TCP receipts from cold builder-order initialization -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines Machines.Calls Machines.Storage
open UdpLayerTop (UdpPullHistoryItem)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

section PrePollTcpReceipts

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

local notation "TcpBundle" devMtu:max init:max =>
  AdmittedClockJoinedBundle R MB tcp udp
    (tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst devMtu)
    (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
      (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
    r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
    r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ init

local notation "Live" b:max ll:max i:max m:max a:max s:max ss:max c:max j:max =>
  PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp m a)
    (AdmittedNativeEmptyRoutesStagedLive b ll) i s ss c j

/-- Cold pre-sync TCP state before any call installs `s.cx.device_ip_mtu`:
keeps the actual socket set at `ss.tcp.host.device_mtu = 0#u32` and unsynced
`config_gen` (low bit `0`), while tracking its exact `device_ip_mtu` shadow in
`PollLiveStateByRows` so the first real `Tcp.set_device_mtu` (via `connect` or
the first poll's `sync_sockets_slow`) lands directly in unshadowed fixed-MTU
`PollLiveStateByRows`. -/
structure ColdBuilderTcpLive
    {bundleInitial : Layers} {deviceMtu : U32}
    (bundle : TcpBundle deviceMtu bundleInitial) (linkLaws : LinkStagedClockLaws R MB Rel₁)
    (initial : Layers) (allowTcp : Bool)
    (s : iface.InterfaceOf R MB) (ss : Socks) (control : Control) (joinedShadow : Layers) : Prop where
  coldTcpMtu : ss.tcp.host.device_mtu = 0#u32
  coldGen : ss.config_gen &&& ~~~9223372036854775808#u64 = 0#u64
  stackGenMarked : StackConfigGenMarked s.stack.config_gen
  ctxMtu : s.cx.device_ip_mtu = deviceMtu
  shadowLive : Live bundle linkLaws initial deviceMtu allowTcp s (withTcpMtu ss deviceMtu) control joinedShadow

/-- Adding a TCP handle leaves both transport hosts and the socket
configuration generation intact. -/
theorem socketSet_add_tcp_keeps_hosts_and_generation
    {ss ss' : Socks} {res : core.result.Result sockets.TcpHandle sockets.Full}
    (run : sockets.SocketSet.add_tcp tcp udp ss = ok (res, ss')) :
    ss'.tcp.host = ss.tcp.host ∧ ss'.udp = ss.udp ∧ ss'.config_gen = ss.config_gen := by
  unfold sockets.SocketSet.add_tcp sockets.tcp.TcpSockets.add at run
  obtain ⟨⟨_, _⟩, hadd, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  obtain ⟨_, _, hadd⟩ := Library.bind_ok_inv hadd
  obtain ⟨⟨_, _, _⟩, _, hadd⟩ := Library.bind_ok_inv hadd
  simp only [Std.uncurry_apply_pair] at hadd
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj hadd
  exact ⟨rfl, rfl, rfl⟩

/-- `SocketSet.add_tcp` preserves `ColdBuilderTcpLive` for both `Ok h` and
`Err Full`, leaving `ss.tcp.host`, `ss.udp`, and `ss.config_gen` untouched. -/
theorem builder_pre_poll_add_tcp_receipt
    {bundleInitial initial joinedShadow : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : TcpBundle deviceMtu bundleInitial} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {control : Control}
    {res : core.result.Result sockets.TcpHandle sockets.Full}
    (cold : ColdBuilderTcpLive bundle linkLaws initial allowTcp s ss control joinedShadow)
    (run : sockets.SocketSet.add_tcp tcp udp ss = ok (res, ss')) :
    ss'.tcp.host = ss.tcp.host ∧ ss'.udp = ss.udp ∧ ss'.config_gen = ss.config_gen ∧
    ColdBuilderTcpLive bundle linkLaws initial allowTcp s ss' control joinedShadow := by
  have hFrame := socketSet_add_tcp_keeps_hosts_and_generation run
  refine ⟨hFrame.1, hFrame.2.1, hFrame.2.2, ?_⟩
  have hShadow : Live bundle linkLaws initial deviceMtu allowTcp s
      (withTcpMtu ss' deviceMtu) control joinedShadow := by
    have hHostM : (withTcpMtu ss' deviceMtu).tcp.host = (withTcpMtu ss deviceMtu).tcp.host := by
      simp only [withTcpMtu, withTcpSocksMtu, hFrame.1]
    have hUdpM : (withTcpMtu ss' deviceMtu).udp = (withTcpMtu ss deviceMtu).udp := hFrame.2.1
    exact tcp_meta_update_preserves_live cold.shadowLive hHostM hUdpM
  exact
    { coldTcpMtu := hFrame.1 ▸ cold.coldTcpMtu
      coldGen := hFrame.2.2 ▸ cold.coldGen
      stackGenMarked := cold.stackGenMarked
      ctxMtu := cold.ctxMtu
      shadowLive := hShadow }

/-- `TcpSockets.listen` preserves `ColdBuilderTcpLive` for both `Ok ()` and
every refused return (`InvalidHandle`, `Unaddressable`, `InvalidState`),
keeping `ts'.host.device_mtu = 0#u32`. -/
theorem builder_pre_poll_listen_receipt (law : RowsLawful TcpRows)
    {bundleInitial initial joinedShadow : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : TcpBundle deviceMtu bundleInitial} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss : Socks} {ts' : TcpSocks} {control : Control}
    {h : sockets.TcpHandle} {ep : sockets.ListenEndpoint}
    {res : core.result.Result Unit sockets.tcp.ListenError}
    (cold : ColdBuilderTcpLive bundle linkLaws initial allowTcp s ss control joinedShadow)
    (run : sockets.tcp_calls.TcpSockets.listen tcp ss.tcp h ep = ok (res, ts')) :
    ts'.host.device_mtu = 0#u32 ∧
    ∃ finalShadow,
      ColdBuilderTcpLive bundle linkLaws initial allowTcp s ({ ss with tcp := ts' }) control finalShadow := by
  obtain ⟨hMtu, runM⟩ := tcp_listen_ignores_device_mtu (m := deviceMtu) run
  obtain ⟨finalShadow, hLive'⟩ := public_tcp_listen_preserves_live law cold.shadowLive runM
  exact ⟨hMtu.trans cold.coldTcpMtu, finalShadow,
    { coldTcpMtu := hMtu.trans cold.coldTcpMtu
      coldGen := cold.coldGen
      stackGenMarked := cold.stackGenMarked
      ctxMtu := cold.ctxMtu
      shadowLive := hLive' }⟩

/-- Early refusal receipt for pre-poll `TcpSockets.connect` (`InvalidHandle`,
`InvalidState` from row state, or `Unaddressable` from `active_ends`, including
`Addressing.NONE` with `local.address = none`): leaves `ts' = ss.tcp`,
`cx' = s.cx`, `device_mtu = 0#u32`, and `ColdBuilderTcpLive` unchanged. -/
theorem builder_pre_poll_connect_early_refused_receipt
    {bundleInitial initial joinedShadow : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : TcpBundle deviceMtu bundleInitial} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss : Socks} {ts' : TcpSocks}
    {cx' : iface.context.Context} {control : Control}
    {h : sockets.TcpHandle} {remote : sockets.Endpoint} {ep : sockets.ListenEndpoint}
    {res : core.result.Result Unit sockets.tcp.ConnectError}
    (cold : ColdBuilderTcpLive bundle linkLaws initial allowTcp s ss control joinedShadow)
    (run : sockets.tcp_calls.TcpSockets.connect tcp ss.tcp h s.cx remote ep = ok (res, ts', cx'))
    (hStillCold : ts'.host.device_mtu = 0#u32) (hMtuPos : deviceMtu ≠ 0#u32) :
    ts' = ss.tcp ∧ cx' = s.cx ∧
    (res = .Err .InvalidHandle ∨ res = .Err .InvalidState ∨ res = .Err .Unaddressable) ∧
    ColdBuilderTcpLive bundle linkLaws initial allowTcp ({ s with cx := cx' }) ({ ss with tcp := ts' })
      control joinedShadow := by
  rcases tcp_connect_cold_or_installs_mtu run with ⟨rfl, rfl, hErr⟩ | ⟨hInst, _, _, _⟩
  · exact ⟨rfl, rfl, hErr, cold⟩
  · exfalso
    exact hMtuPos (cold.ctxMtu.symm.trans (hInst.symm.trans hStillCold))

/-- Receipt for pre-poll `TcpSockets.connect` passing `active_ends` (both
`Ok ()` and late refusals from `open_active`, including `listen` followed by
`connect` on the same handle where `abort_before_open` runs before
`set_device_mtu`): installs `ts'.host.device_mtu = s.cx.device_ip_mtu` and
lands directly in actual (unshadowed) fixed-MTU `PollLiveStateByRows`. -/
theorem builder_pre_poll_connect_installs_mtu_receipt (law : RowsLawful TcpRows)
    {bundleInitial initial joinedShadow : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : TcpBundle deviceMtu bundleInitial} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    (fixedTcp : ∀ {st l h}, Rel₃ st l h → st.device_mtu = deviceMtu)
    {s : iface.InterfaceOf R MB} {ss : Socks} {ts' : TcpSocks}
    {cx' : iface.context.Context} {control : Control}
    {h : sockets.TcpHandle} {remote : sockets.Endpoint} {ep : sockets.ListenEndpoint}
    {res : core.result.Result Unit sockets.tcp.ConnectError}
    (v6Adm : ∀ a, remote.address = .V6 a → TcpProtoSpec.HostCalls.tcpV6Device deviceMtu)
    (cold : ColdBuilderTcpLive bundle linkLaws initial allowTcp s ss control joinedShadow)
    (run : sockets.tcp_calls.TcpSockets.connect tcp ss.tcp h s.cx remote ep = ok (res, ts', cx'))
    (hPastEarly : ¬ (ts' = ss.tcp ∧ cx' = s.cx ∧
      (res = .Err .InvalidHandle ∨ res = .Err .InvalidState ∨ res = .Err .Unaddressable))) :
    ts'.host.device_mtu = s.cx.device_ip_mtu ∧
    cx'.device_ip_mtu = s.cx.device_ip_mtu ∧
    cx'.addressing = s.cx.addressing ∧
    ∃ final,
      Live bundle linkLaws initial deviceMtu allowTcp
        ({ s with cx := cx' }) ({ ss with tcp := ts' }) control final := by
  rcases tcp_connect_cold_or_installs_mtu run with hEarly | ⟨hMtu, hCxMtu, hCxAddr, runM⟩
  · exact (hPastEarly hEarly).elim
  · rw [cold.ctxMtu] at runM
    obtain ⟨final, hLive⟩ := public_tcp_connect_preserves_live law fixedTcp v6Adm cold.shadowLive runM
    exact ⟨hMtu, hCxMtu, hCxAddr, final, hLive⟩

/-- Before any `connect` opens a row beyond `Closed`/`Listen`, pre-poll
`TcpSockets.send_slice` can never return `Ok _`: every return is `Err InvalidHandle`
or `Err InvalidState`, leaving `ss.tcp.host` agreeing by rows with `device_mtu = 0#u32`
and preserving `ColdBuilderTcpLive`. -/
theorem builder_pre_poll_tcp_send_slice_before_connect_refused (law : RowsLawful TcpRows)
    {bundleInitial initial joinedShadow : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : TcpBundle deviceMtu bundleInitial} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss : Socks} {ts' : TcpSocks} {control : Control}
    {h : sockets.TcpHandle} {data : Slice U8}
    {res : core.result.Result Usize sockets.tcp.SendError}
    (cold : ColdBuilderTcpLive bundle linkLaws initial allowTcp s ss control joinedShadow)
    (hNoOpen : ∀ at_ row,
      layer.Rows.row TcpRows ss.tcp.host.rows at_ = ok (some row) →
      row.incarnation.state = .Closed ∨ row.incarnation.state = .Listen)
    (run : sockets.tcp_data.TcpSockets.send_slice tcp ss.tcp h data = ok (res, ts')) :
    (res = .Err .InvalidHandle ∨ res = .Err .InvalidState) ∧
    ts'.host.device_mtu = 0#u32 ∧
    ColdBuilderTcpLive bundle linkLaws initial allowTcp s ({ ss with tcp := ts' }) control joinedShadow := by
  unfold sockets.tcp_data.TcpSockets.send_slice at run
  obtain ⟨r, _, run⟩ := Library.bind_ok_inv run
  cases r with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨Or.inl rfl, cold.coldTcpMtu, cold⟩
  | Ok at_ =>
    dsimp only at run
    obtain ⟨ts1, hdrop, run⟩ := Library.bind_ok_inv run
    have hts1Host : ts1.host = ss.tcp.host := by
      split at hdrop
      · exact tcp_drop_room_host hdrop
      · cases Library.ok_inj hdrop; rfl
    obtain ⟨⟨r1, t⟩, hws, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    rw [hts1Host] at hws
    unfold stream.Tcp.write_send_at at hws
    obtain ⟨val, putL, hReadL, hMutL⟩ := law.1 ss.tcp.host.rows at_
    rw [hMutL, Std.bind_ok, Std.uncurry_apply_pair] at hws
    have hKeepErr : ∀ {te : fictionet_interface_streams.tcp.TcpError}
        (hr1 : r1 = .Err te)
        (ht : t = { ss.tcp.host with rows := putL val }),
        (res = .Err .InvalidHandle ∨ res = .Err .InvalidState) ∧
        ts'.host.device_mtu = 0#u32 ∧
        ColdBuilderTcpLive bundle linkLaws initial allowTcp s ({ ss with tcp := ts' }) control joinedShadow := by
      intro te hr1 ht
      rw [hr1] at run
      dsimp only at run
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      have hAg : RowsAgree TcpRows t.rows joinedShadow.upper.first.rows := by
        rw [ht]
        exact (rowsLawful_row_mut_unchanged law hMutL).trans cold.shadowLive.related.1
      have hLive' : Live bundle linkLaws initial deviceMtu allowTcp s
          (withTcpMtu { ss with tcp := { ts1 with host := t } } deviceMtu) control joinedShadow := by
        refine ⟨⟨hAg, ?_⟩, cold.shadowLive.prior, cold.shadowLive.lastNowLeMax,
          cold.shadowLive.clockMicros, cold.shadowLive.linkDue,
          ⟨by rw [ht]; exact cold.shadowLive.quiet.1, cold.shadowLive.quiet.2⟩,
          ⟨⟨cold.shadowLive.startLive.1.socketsReady, cold.shadowLive.startLive.1.lowerReady,
            cold.shadowLive.startLive.1.lastNowLeMax, cold.shadowLive.startLive.1.udpSources⟩,
            cold.shadowLive.startLive.2.1, cold.shadowLive.startLive.2.2.1,
            cold.shadowLive.startLive.2.2.2⟩⟩
        conv_lhs => rw [cold.shadowLive.related.2]
        simp only [joinedView, withTcpRows, withTcpMtu, withTcpSocksMtu, ht]
      exact ⟨Or.inr rfl, by rw [ht]; exact cold.coldTcpMtu,
        { coldTcpMtu := by rw [ht]; exact cold.coldTcpMtu
          coldGen := cold.coldGen
          stackGenMarked := cold.stackGenMarked
          ctxMtu := cold.ctxMtu
          shadowLive := hLive' }⟩
    cases val with
    | none =>
      dsimp only at hws
      obtain ⟨hr1, ht⟩ := Library.ok_pair_inj hws
      exact hKeepErr hr1.symm ht.symm
    | some row =>
      dsimp only at hws
      split at hws
      · obtain ⟨hr1, ht⟩ := Library.ok_pair_inj hws
        exact hKeepErr hr1.symm ht.symm
      obtain ⟨o1, ho1, hws⟩ := Library.bind_ok_inv hws
      have hRefSome : ∃ e, o1 = some e := by
        unfold user.Conn.send_refusal at ho1
        cases hfin : row.incarnation.send.fin with
        | None =>
          rcases hNoOpen at_ row hReadL with hCl | hLis
          · simp only [hfin, hCl, Std.bind_ok, ↓reduceIte] at ho1
            exact ⟨_, (Library.ok_inj ho1).symm⟩
          · simp only [hfin, hLis, Std.bind_ok, ↓reduceIte] at ho1
            exact ⟨_, (Library.ok_inj ho1).symm⟩
        | Queued | Sent _ =>
          simp only [hfin, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at ho1
          exact ⟨_, (Library.ok_inj ho1).symm⟩
      obtain ⟨e, rfl⟩ := hRefSome
      dsimp only at hws
      obtain ⟨se, _, hws⟩ := Library.bind_ok_inv hws
      obtain ⟨hr1, ht⟩ := Library.ok_pair_inj hws
      exact hKeepErr hr1.symm ht.symm

/-- After pre-poll `TcpSockets.connect` has installed `device_mtu = s.cx.device_ip_mtu`,
pre-poll `TcpSockets.send_slice` (normal `Ok n` and refused returns) directly
matches `public_tcp_send_slice_preserves_live`. -/
theorem builder_pre_poll_tcp_send_slice_after_connect_receipt (law : RowsLawful TcpRows)
    (bufLw : PoolProofs.Lawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst)
    (bufInj : BufferAsRefInjective
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : TcpBundle deviceMtu bundleInitial} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss : Socks} {ts' : TcpSocks} {control : Control}
    {h : sockets.TcpHandle} {data : Slice U8}
    {res : core.result.Result Usize sockets.tcp.SendError}
    (live : Live bundle linkLaws initial deviceMtu allowTcp s ss control joined)
    (hRowReady : ∀ at_ row,
      layer.Rows.row TcpRows ss.tcp.host.rows at_ = ok (some row) →
      TcpLayerTopInv.RingWf bufLw row.send_buffer ∧
      (∀ n, res = .Ok n → 0 < n.val →
        row.orphaned = false ∧ (tcpCallClock ss.tcp).val ≤ row.now.val))
    (run : sockets.tcp_data.TcpSockets.send_slice tcp ss.tcp h data = ok (res, ts')) :
    ∃ final,
      Live bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ts' }) control final :=
  public_tcp_send_slice_preserves_live law bufLw bufInj live hRowReady run

end PrePollTcpReceipts

#print axioms socketSet_add_tcp_keeps_hosts_and_generation
#print axioms builder_pre_poll_add_tcp_receipt
#print axioms builder_pre_poll_listen_receipt
#print axioms builder_pre_poll_connect_early_refused_receipt
#print axioms builder_pre_poll_connect_installs_mtu_receipt
#print axioms builder_pre_poll_tcp_send_slice_before_connect_refused
#print axioms builder_pre_poll_tcp_send_slice_after_connect_receipt

end StackGlue.Poll
