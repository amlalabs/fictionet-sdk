import StackProofs.Top.Glue.PollPublicTcpLifecycleIoOps
import StackProofs.Top.Glue.PollPublicTcpLifecycleRingBridge
import TcpLayer.Lemmas.Data.Send.SendRoomWrite
import TcpLayer.Lemmas.Frame.SendHeldRecords

/-! # TCP in-place send-room refusals, uncommitted writes, and invalid commits

Covers every refusal and invalid-commit path of `TcpSockets.send_room` and
`TcpSockets.send_written` on the actual returned socket state, keeping
`public_tcp_send_inplace_preserves_live` unchanged. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines Machines.Calls Machines.Storage
open UdpLayerTop (UdpPullHistoryItem)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn
  OpenResolutionRelWithSettle)
open TcpLayerTopInv (TcpStorageLaws RingWf bufLaw)
open TcpLayerTopDataRing (free_runs_write_spec)
open TcpLayerTopDataSendRoom (send_room_write_spec)
open TcpLayerTopFrameSendHeld (RowsHeld tcpTopRel_of_rowsHeld recordsInv_of_rowsHeld)
open TcpProtoSpec.HostCalls (writtenOver)

set_option autoImplicit false

namespace StackGlue.Poll

section TcpSendRoomRowsHeld

variable {M B G C O : Type}
variable {mem : memory.Memory M B G C O}

/-- Any free-room write satisfying `RowsHeld` preserves `OpenResolutionRelWithSettle`
at the exact same protocol log and boundary history. -/
theorem openResolutionRelWithSettle_of_rowsHeld
    {laws : TcpStorageLaws mem} {config : memory.Config}
    {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {s : fictionet_layer_tcp.Tcp M B G C O} {rows₁ : C}
    {log : List TcpLayerTopJoin.TcpSettleEv} {h : List TcpLayerTopJoin.LayerEvSettle}
    (held : RowsHeld mem laws s rows₁)
    (rel : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s log h) :
    OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu
      { s with rows := rows₁ } log h := by
  obtain ⟨hKept, hBase, hTop, waits, hTrace, hResHist, hWaiters⟩ := rel
  obtain ⟨cs, hReads, ⟨hRows, hRec⟩, hNb, hDue⟩ := hTop.witness
  have hBaseRel : TcpLayerTopInv.TcpTopRel mem laws config key cookieKey deviceMtu s
      (TcpLayerTopJoin.project log) hBase :=
    ⟨hTop.kept, hTop.clock_inv, hTop.host_queue, ⟨cs, hReads, hRows, hNb, hDue⟩,
      hTop.no_wire_close, hTop.no_rtt_cleared, hTop.open_first⟩
  obtain ⟨hRel', hRows', hNb', hDue'⟩ :=
    tcpTopRel_of_rowsHeld held hBaseRel hReads hRows hNb hDue
  have hRec' := recordsInv_of_rowsHeld held hRec
  have hWaiters' : TcpLayerTopJoin.WaitersAccounted (mem := mem) { s with rows := rows₁ } waits := by
    intro i r₁ hs hMark
    obtain ⟨r, hs0, t, hEq, _, _⟩ := held.slot_back hs
    have hW : r₁.incarnation.wait_v6 = r.incarnation.wait_v6 := by rw [hEq]
    have hId : TcpLayerTopInv.slotRecordId i r₁ = TcpLayerTopInv.slotRecordId i r := by
      unfold TcpLayerTopInv.slotRecordId; rw [hEq]
    rw [hId, hW]
    exact hWaiters i r hs0 (by rw [← hW]; exact hMark)
  exact ⟨hKept, hBase,
    ⟨hRel'.kept, hRel'.clock_inv, hRel'.host_queue, ⟨cs, hReads, ⟨hRows', hRec'⟩, hNb', hDue'⟩,
      hTop.no_wire_close, hTop.no_rtt_cleared, hTop.open_first⟩,
    waits, hTrace, hResHist, hWaiters'⟩

/-- Writing an empty byte list back through `Ring.free_runs_mut` returns the
exact same well-formed ring under `BufferAsRefInjective`. -/
private theorem free_runs_write_empty_eq
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (inj : BufferAsRefInjective bR)
    {r : ring.Ring B} {o : Option (Slice U8 × Slice U8)}
    {back : Option (Slice U8 × Slice U8) → ring.Ring B}
    (hwf : RingWf lw r)
    (hfr : ring.Ring.free_runs_mut bR bM r = ok (o, back)) :
    back o = r := by
  obtain ⟨o0, back0, hfr0, hnone, hsome⟩ := free_runs_write_spec lw r [] hwf
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hfr.symm.trans hfr0)
  cases o with
  | none => exact (hnone rfl).2
  | some p =>
    obtain ⟨a, b⟩ := p
    have hwa : writtenOver a [] = a := by apply Slice.ext; simp [writtenOver]
    have hwb : writtenOver b (([] : List U8).drop a.val.length) = b := by
      apply Slice.ext; simp [writtenOver]
    have hs := hsome a b rfl
    dsimp only at hs
    rw [hwa, hwb] at hs
    obtain ⟨hEq, _, hLen', hGet⟩ := hs
    have hView : lw.view (back (some (a, b))).storage = lw.view r.storage := by
      apply Slice.ext
      apply List.ext_getElem?
      intro idx
      by_cases hlt : idx < (lw.view r.storage).length
      · have hg := hGet idx hlt
        have hF1 : ¬ ((r.start.val + r.len.val) % (lw.view r.storage).length ≤ idx ∧
            idx < (r.start.val + r.len.val) % (lw.view r.storage).length) := by omega
        simp only [List.length_nil, Nat.zero_min, Nat.add_zero, Nat.sub_self, Nat.not_lt_zero,
          hF1, ↓reduceIte] at hg
        exact hg
      · have h1 : (lw.view (back (some (a, b))).storage).val[idx]? = none :=
          List.getElem?_eq_none (by rw [← Slice.length, hLen']; exact Nat.not_lt.mp hlt)
        have h2 : (lw.view r.storage).val[idx]? = none :=
          List.getElem?_eq_none (Nat.not_lt.mp hlt)
        rw [h1, h2]
    have hStor : (back (some (a, b))).storage = r.storage :=
      inj (by rw [← hView]; exact lw.as_ref _) (lw.as_ref _)
    rw [hEq, hStor]

/-- Writing back the unchanged runs returned by `stream.Tcp.send_room` preserves
`RowsAgree` and all non-row host fields. -/
theorem stream_send_room_unchanged_rows_agree
    (laws : TcpStorageLaws mem)
    (inj : BufferAsRefInjective mem.coreconvertAsRefSelf_BufferSliceU8Inst)
    {host : fictionet_layer_tcp.Tcp M B G C O} {nm : fictionet_interface_streams.tcp.TcpName}
    {o : Option (Slice U8 × Slice U8)}
    {back : Option (Slice U8 × Slice U8) → fictionet_layer_tcp.Tcp M B G C O}
    (hwf : ∀ row,
      layer.Rows.row mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst host.rows nm.row =
        ok (some row) → RingWf (bufLaw laws) row.send_buffer)
    (hRun : stream.Tcp.send_room mem host nm = ok (o, back)) :
    back o = { host with rows := (back o).rows } ∧
    RowsAgree mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst (back o).rows host.rows := by
  unfold stream.Tcp.send_room at hRun
  obtain ⟨⟨oNm, nmBack⟩, hNm, hRun⟩ := Library.bind_ok_inv hRun; simp only [Std.uncurry_apply_pair] at hRun
  unfold stream.Tcp.named_mut at hNm
  obtain ⟨⟨oRow, rowBack⟩, hRowMut, hNm⟩ := Library.bind_ok_inv hNm; simp only [Std.uncurry_apply_pair] at hNm
  have hRead := rowsLawful_row_of_row_mut laws.rows hRowMut
  cases oRow with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hNm; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hRun
    exact ⟨rfl, rowsLawful_row_mut_unchanged laws.rows hRowMut⟩
  | some row =>
    obtain ⟨b, _, hNm⟩ := Library.bind_ok_inv hNm
    obtain ⟨b1, _, hNm⟩ := Library.bind_ok_inv hNm
    split at hNm
    · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hNm; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hRun
      exact ⟨rfl, rowsLawful_row_mut_unchanged laws.rows hRowMut⟩
    · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hNm
      obtain ⟨⟨o1, fBack⟩, hFr, hRun⟩ := Library.bind_ok_inv hRun; simp only [Std.uncurry_apply_pair] at hRun
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hRun
      have hEqBuf := free_runs_write_empty_eq (bufLaw laws) inj (hwf row hRead) hFr
      have hSame : ({ row with send_buffer := fBack o1 } : conn.Conn B G) = row := by
        cases row; simp only [hEqBuf]
      dsimp only; rw [hSame]
      exact ⟨rfl, rowsLawful_row_mut_unchanged laws.rows hRowMut⟩

end TcpSendRoomRowsHeld

section TcpSendInPlaceRefusals

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type}
variable {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
variable {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
variable {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop} {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
variable {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
variable {bk₂ : fictionet_interface_datagrams.PortUnreachable (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
variable {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
variable {sz₂ : fictionet_interface_datagrams.IpSend U32 Unit → Nat → Prop}
variable {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {r₃ : Rfc E₃ B₃ U₃ W₃ D₃} {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpSettleCall TcpSettleAnswer} {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ → List (PollTcpEv TcpSettleCall TcpSettleAnswer) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄} {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer} {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List UdpPullHistoryItem → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}

local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "TcpBundleAt" devMtu:max init:max guard:max =>
  AdmittedClockJoinedBundle R MB tcp udp
    (tcpHostApiWithSettleOn TcpMem devMtu)
    (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
      (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
    r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
    r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ init guard
local notation "IoLive" b:max ll:max i:max m:max a:max s:max ss:max c:max j:max =>
  PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp m a)
    (AdmittedNativeEmptyRoutesStagedLive b ll) i s ss c j

/-- Helper: updating `ss.tcp` to a state whose host agrees with `ss.tcp.host`
via `RowsAgree` preserves `PollLiveStateByRows` with `final = joined`. -/
theorem tcp_rows_agree_update_preserves_live
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : TcpBundleAt deviceMtu bundleInitial headerGuard} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss : Socks} {ts' : TcpSocks} {control : Control}
    (live : IoLive bundle linkLaws initial deviceMtu allowTcp s ss control joined)
    (hFields : ts'.host = { ss.tcp.host with rows := ts'.host.rows })
    (hAgree : RowsAgree TcpRows ts'.host.rows ss.tcp.host.rows) :
    IoLive bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ts' }) control joined := by
  have hRel1 : RowsAgree TcpRows ts'.host.rows joined.upper.first.rows :=
    hAgree.trans live.related.1
  have hRel2 : joined = withTcpRows (joinedView s ({ ss with tcp := ts' }) control)
      joined.upper.first.rows := by
    have h2 := live.related.2
    have hHost : ({ ss.tcp.host with rows := joined.upper.first.rows } :
        fictionet_layer_tcp.Tcp TM B G C O) =
        { ts'.host with rows := joined.upper.first.rows } := by
      rw [hFields]
    simpa only [withTcpRows, joinedView, hHost] using h2
  have hTooBig : ts'.host.too_big = none := by rw [hFields]; exact live.quiet.1
  exact PollLiveStateByRows.of_parts ⟨hRel1, hRel2⟩ live.prior live.ifaceInvariants ⟨hTooBig, live.quiet.2⟩
    ⟨⟨live.startLive.1.socketsReady, live.startLive.1.lowerReady,
      live.startLive.1.lastNowLeMax, live.startLive.1.udpSources⟩, live.startLive.2⟩

/-- Exact row and host characterization for every refused `TcpSockets.send_room`
call (`Err .InvalidHandle`, `Err .InvalidState`, or `Err .WouldBlock`) on the
actual returned socket state `back w`. -/
theorem tcp_send_room_refused_rows_agree
    (laws : TcpStorageLaws TcpMem)
    (inj : BufferAsRefInjective (TcpMem).coreconvertAsRefSelf_BufferSliceU8Inst)
    {ts : TcpSocks} {h : sockets.TcpHandle} {err : sockets.tcp.SendError}
    {back : core.result.Result (Slice U8) sockets.tcp.SendError → TcpSocks}
    (hwf : ∀ at_ row, layer.Rows.row TcpRows ts.host.rows at_ = ok (some row) →
      RingWf (bufLaw laws) row.send_buffer)
    (hRoom : sockets.tcp_data.TcpSockets.send_room tcp ts h = ok (.Err err, back))
    (w : core.result.Result (Slice U8) sockets.tcp.SendError) :
    (back w).host = { ts.host with rows := (back w).host.rows } ∧
    RowsAgree TcpRows (back w).host.rows ts.host.rows := by
  unfold sockets.tcp_data.TcpSockets.send_room at hRoom
  obtain ⟨r, _, hRoom⟩ := Library.bind_ok_inv hRoom
  cases r with
  | Err _ => obtain ⟨_, rfl⟩ := Library.ok_pair_inj hRoom; exact ⟨rfl, RowsAgree.refl TcpRows ts.host.rows⟩
  | Ok at_ =>
    obtain ⟨r1, _, hRoom⟩ := Library.bind_ok_inv hRoom
    cases r1 with
    | Err _ => obtain ⟨_, rfl⟩ := Library.ok_pair_inj hRoom; exact ⟨rfl, RowsAgree.refl TcpRows ts.host.rows⟩
    | Ok nm =>
      obtain ⟨_, _, hRoom⟩ := Library.bind_ok_inv hRoom
      split at hRoom
      · obtain ⟨⟨o, srBack⟩, hSr, hRoom⟩ := Library.bind_ok_inv hRoom; simp only [Std.uncurry_apply_pair] at hRoom
        cases o with
        | none =>
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj hRoom
          exact stream_send_room_unchanged_rows_agree laws inj (hwf nm.row) hSr
        | some p =>
          obtain ⟨first, second⟩ := p
          obtain ⟨_, _, hRoom⟩ := Library.bind_ok_inv hRoom
          split at hRoom
          · obtain ⟨_, rfl⟩ := Library.ok_pair_inj hRoom
            exact stream_send_room_unchanged_rows_agree laws inj (hwf nm.row) hSr
          · obtain ⟨⟨_, _⟩, _, hRoom⟩ := Library.bind_ok_inv hRoom; simp only [Std.uncurry_apply_pair] at hRoom
            obtain ⟨⟨o1, _⟩, _, hRoom⟩ := Library.bind_ok_inv hRoom; simp only [Std.uncurry_apply_pair] at hRoom
            cases o1 <;> cases (Library.ok_pair_inj hRoom).1
      · obtain ⟨_, rfl⟩ := Library.ok_pair_inj hRoom; exact ⟨rfl, RowsAgree.refl TcpRows ts.host.rows⟩

/-- Every refused `TcpSockets.send_room` (`Err .InvalidHandle`, `Err .InvalidState`,
or `Err .WouldBlock`) preserves `PollLiveStateByRows` on the actual returned
socket state `back w` with `final = joined` (zero protocol step). -/
theorem public_tcp_send_room_refused_preserves_live
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : TcpBundleAt deviceMtu bundleInitial headerGuard} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    (laws : TcpStorageLaws TcpMem)
    (inj : BufferAsRefInjective (TcpMem).coreconvertAsRefSelf_BufferSliceU8Inst)
    {s : iface.InterfaceOf R MB} {ss : Socks} {control : Control}
    {h : sockets.TcpHandle} {err : sockets.tcp.SendError}
    {back : core.result.Result (Slice U8) sockets.tcp.SendError → TcpSocks}
    (hwf : ∀ at_ row, layer.Rows.row TcpRows ss.tcp.host.rows at_ = ok (some row) →
      RingWf (bufLaw laws) row.send_buffer)
    (live : IoLive bundle linkLaws initial deviceMtu allowTcp s ss control joined)
    (hRoom : sockets.tcp_data.TcpSockets.send_room tcp ss.tcp h = ok (.Err err, back))
    (w : core.result.Result (Slice U8) sockets.tcp.SendError) :
    IoLive bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := back w }) control joined := by
  obtain ⟨hFields, hAgree⟩ := tcp_send_room_refused_rows_agree laws inj hwf hRoom w
  exact tcp_rows_agree_update_preserves_live live hFields hAgree

/-- Uncommitted `TcpSockets.send_room` (`.Ok first` followed by an arbitrary
free-room write `writtenOver first payload.val` with `payload.val.length ≤ first.val.length`)
preserves `RowsHeld` (hence `OpenResolutionRelWithSettle` at the exact same
log and history), and when `payload.val = []` preserves `RowsAgree` and
`PollLiveStateByRows` directly with `final = joined`. -/
theorem public_tcp_send_room_uncommitted_rowsHeld
    (laws : TcpStorageLaws TcpMem)
    (inj : BufferAsRefInjective (TcpMem).coreconvertAsRefSelf_BufferSliceU8Inst)
    {ts : TcpSocks} {h : sockets.TcpHandle} {first payload : Slice U8}
    {back : core.result.Result (Slice U8) sockets.tcp.SendError → TcpSocks}
    (hwf : ∀ at_ row, layer.Rows.row TcpRows ts.host.rows at_ = ok (some row) →
      RingWf (bufLaw laws) row.send_buffer)
    (hFits : payload.val.length ≤ first.val.length)
    (hRoom : sockets.tcp_data.TcpSockets.send_room tcp ts h = ok (.Ok first, back)) :
    let tsMid := back (.Ok (writtenOver first payload.val))
    tsMid.host = { ts.host with rows := tsMid.host.rows } ∧
    tsMid.host.too_big = ts.host.too_big ∧
    RowsHeld TcpMem laws ts.host tsMid.host.rows ∧
    (payload.val = [] → RowsAgree TcpRows tsMid.host.rows ts.host.rows) := by
  unfold sockets.tcp_data.TcpSockets.send_room at hRoom
  obtain ⟨r, _, hRoom⟩ := Library.bind_ok_inv hRoom
  cases r with
  | Err _ => cases (Library.ok_pair_inj hRoom).1
  | Ok at_ =>
    obtain ⟨r1, _, hRoom⟩ := Library.bind_ok_inv hRoom
    cases r1 with
    | Err _ => cases (Library.ok_pair_inj hRoom).1
    | Ok nm =>
      obtain ⟨_, _, hRoom⟩ := Library.bind_ok_inv hRoom
      split at hRoom
      · obtain ⟨⟨o, srBack⟩, hSr, hRoom⟩ := Library.bind_ok_inv hRoom; simp only [Std.uncurry_apply_pair] at hRoom
        cases o with
        | none => cases (Library.ok_pair_inj hRoom).1
        | some p =>
          obtain ⟨first0, second0⟩ := p
          obtain ⟨_, _, hRoom⟩ := Library.bind_ok_inv hRoom
          split at hRoom
          · cases (Library.ok_pair_inj hRoom).1
          · obtain ⟨⟨_, _⟩, _, hRoom⟩ := Library.bind_ok_inv hRoom; simp only [Std.uncurry_apply_pair] at hRoom
            obtain ⟨⟨o1, _⟩, _, hRoom⟩ := Library.bind_ok_inv hRoom; simp only [Std.uncurry_apply_pair] at hRoom
            have hRoomFin : first0 = first ∧
                (back (.Ok (writtenOver first payload.val))).host =
                  srBack (some (writtenOver first payload.val, second0)) := by
              cases o1 <;>
              · obtain ⟨hFirstEq, hBackEq⟩ := Library.ok_pair_inj hRoom
                have hF : first0 = first := core.result.Result.Ok.inj hFirstEq
                subst hF; subst hBackEq
                exact ⟨rfl, rfl⟩
            obtain ⟨hF, hHostBack⟩ := hRoomFin
            subst hF
            obtain ⟨oW, backW, hSrW, rows₁, hRwEq, hHeld, _⟩ :=
              send_room_write_spec TcpMem laws ts.host nm payload (hwf nm.row)
            obtain ⟨hOEq, hBkEq⟩ := Library.ok_pair_inj (hSr.symm.trans hSrW)
            subst hOEq hBkEq
            have hDrop : payload.val.drop first0.val.length = [] := List.drop_eq_nil_of_le hFits
            have hSecSame : writtenOver second0 (payload.val.drop first0.val.length) = second0 := by
              rw [hDrop]; apply Slice.ext; simp [writtenOver]
            have hHostEq : srBack (some (writtenOver first0 payload.val, second0)) =
                { ts.host with rows := rows₁ } := by
              have h1 := hRwEq
              dsimp only [TcpLayerTopDataSendRoom.roomWritten] at h1
              rw [hSecSame] at h1
              exact h1
            have hHostFinal : (back (.Ok (writtenOver first0 payload.val))).host =
                { ts.host with rows := rows₁ } := hHostBack.trans hHostEq
            refine ⟨by rw [hHostFinal], by rw [hHostFinal], by rw [hHostFinal]; exact hHeld, ?_⟩
            intro hNil
            have hFirstSame : writtenOver first0 payload.val = first0 := by
              rw [hNil]; apply Slice.ext; simp [writtenOver]
            rw [hHostBack, hFirstSame]
            exact (stream_send_room_unchanged_rows_agree laws inj (hwf nm.row) hSr).2
      · cases (Library.ok_pair_inj hRoom).1

end TcpSendInPlaceRefusals

#print axioms openResolutionRelWithSettle_of_rowsHeld
#print axioms stream_send_room_unchanged_rows_agree
#print axioms tcp_send_room_refused_rows_agree
#print axioms public_tcp_send_room_refused_preserves_live
#print axioms public_tcp_send_room_uncommitted_rowsHeld

end StackGlue.Poll
