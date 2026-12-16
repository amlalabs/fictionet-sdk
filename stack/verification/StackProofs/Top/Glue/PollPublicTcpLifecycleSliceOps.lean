/-
Public TCP slice I/O (`TcpSockets.send_slice` and `TcpSockets.recv_slice`)
preservation on `PollLiveStateByRows` over `AdmittedNativeEmptyRoutesStagedLive`.
-/

import StackProofs.Top.Glue.PollPublicTcpLifecycleRingBridge
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_send_slice
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_read_into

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

local notation "TcpBundleAt" devMtu:max init:max guard:max =>
  AdmittedClockJoinedBundle R MB tcp udp
    (tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst devMtu)
    (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
      (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
    r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
    r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ init guard

local notation "SlLive" b:max ll:max i:max m:max a:max s:max ss:max c:max j:max =>
  PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp m a)
    (AdmittedNativeEmptyRoutesStagedLive b ll) i s ss c j

private theorem slice_related_first_host_eq
    {s : iface.InterfaceOf R MB} {ss : Socks} {control : Control} {joined : Layers}
    (rel : RelatedByRows TcpRows s ss control joined) :
    joined.upper.first = { ss.tcp.host with rows := joined.upper.first.rows } :=
  congrArg (fun j : Layers => j.upper.first) rel.2

private theorem tcp_step_clock_zero (host : fictionet_layer_tcp.Tcp TM B G C O) :
    Tcp.step_clock TcpMem host 0#u64 = ok (host.clock, host) := by
  unfold Tcp.step_clock seq.clock_at seq.FAR
  rw [ite_eq_left (by decide), Std.bind_ok]
  have h0 : ¬ (0#u64 > host.clock) := by
    intro h; change host.clock.val < (0#u64).val at h
    have : (0#u64).val = 0 := rfl; omega
  rw [ite_eq_right h0]

/-- `TcpSockets.send_slice` preserves `PollLiveStateByRows` when `Buffer` has
injective `AsRef`, the target row's send ring is well-formed, and (if positive
bytes are written) the row is live (`orphaned = false`) with
`host.clock.val ≤ row.now.val`. -/
theorem public_tcp_send_slice_preserves_live (law : RowsLawful TcpRows)
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    (bufLw : PoolProofs.Lawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst)
    (bufInj : BufferAsRefInjective
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : TcpBundleAt deviceMtu bundleInitial headerGuard} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss : Socks} {ts' : TcpSocks} {control : Control}
    {h : sockets.TcpHandle} {data : Slice U8}
    {res : core.result.Result Usize sockets.tcp.SendError}
    (live : SlLive bundle linkLaws initial deviceMtu allowTcp s ss control joined)
    (hRowReady : ∀ at_ row,
      layer.Rows.row TcpRows ss.tcp.host.rows at_ = ok (some row) →
      RingWf bufLw row.send_buffer ∧
      (∀ n, res = .Ok n → 0 < n.val →
        row.orphaned = false ∧ ss.tcp.host.clock.val ≤ row.now.val))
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
    obtain ⟨⟨r1, t⟩, hws, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    have hts'Host : ts'.host = t := by
      cases r1 with
      | Err _ => dsimp only at run; obtain ⟨_, hts⟩ := Library.ok_pair_inj run; rw [← hts]
      | Ok count =>
        dsimp only at run
        split at run
        · obtain ⟨ts2, hmk, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, hts⟩ := Library.ok_pair_inj run
          rw [← hts]; simpa using tcp_mark_input_host hmk
        · obtain ⟨_, hts⟩ := Library.ok_pair_inj run; rw [← hts]
    rw [hts1Host] at hws
    unfold stream.Tcp.write_send_at at hws
    obtain ⟨val, putL, putR, brL, brR, hbk⟩ := live.related.1.borrow law at_
    rw [brL, Std.bind_ok, Std.uncurry_apply_pair] at hws
    have hSameKeep : ∀ (hEq : t = { ss.tcp.host with rows := putL val }),
        ∃ final, SlLive bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ts' }) control final := by
      intro hEq
      have hAg : RowsAgree TcpRows ts'.host.rows joined.upper.first.rows := by
        rw [hts'Host, hEq]; exact (rowsLawful_row_mut_unchanged law brL).trans live.related.1
      refine ⟨joined, ⟨⟨hAg, ?_⟩, live.prior, live.lastNowLeMax, live.clockMicros, live.linkDue,
        ⟨by rw [hts'Host, hEq]; exact live.quiet.1, live.quiet.2⟩,
        ⟨⟨live.startLive.1.socketsReady, live.startLive.1.lowerReady,
          live.startLive.1.lastNowLeMax, live.startLive.1.udpSources⟩,
          live.startLive.2.1, live.startLive.2.2.1, live.startLive.2.2.2⟩⟩⟩
      conv_lhs => rw [live.related.2]
      simp only [joinedView, withTcpRows, hts'Host, hEq]
    cases val with
    | none =>
      dsimp only at hws
      exact hSameKeep (Library.ok_pair_inj hws).2.symm
    | some row =>
      dsimp only at hws
      have hRowRead : layer.Rows.row TcpRows ss.tcp.host.rows at_ = ok (some row) :=
        rowsLawful_row_of_row_mut law brL
      obtain ⟨hRingWf, hRowPos⟩ := hRowReady at_ row hRowRead
      obtain ⟨o1, ho1, hws⟩ := Library.bind_ok_inv hws
      cases o1 with
      | some e =>
        dsimp only at hws
        obtain ⟨_, _, hws⟩ := Library.bind_ok_inv hws
        exact hSameKeep (Library.ok_pair_inj hws).2.symm
      | none =>
        dsimp only at hws
        obtain ⟨bPast, hbPast, hws⟩ := Library.bind_ok_inv hws
        split at hws
        · exact hSameKeep (Library.ok_pair_inj hws).2.symm
        · rename_i hNotPast
          obtain ⟨⟨count, rNext⟩, hRingW, hws⟩ := Library.bind_ok_inv hws
          simp only [Std.uncurry_apply_pair] at hws
          by_cases hPos : count > 0#usize
          · rw [ite_eq_left hPos] at hws
            obtain ⟨hr1Eq, htEq⟩ := Library.ok_pair_inj hws
            have hResOk : res = .Ok count := by
              rw [← hr1Eq] at run
              dsimp only at run
              rw [ite_eq_left hPos] at run
              obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
              exact (Library.ok_pair_inj run).1.symm
            have hPosNat : 0 < count.val := hPos
            obtain ⟨hNotOrph, hClkLe⟩ := hRowPos count hResOk hPosNat
            obtain ⟨a, b, fback, hFree, hMidEq, hCommit, hSliceLen⟩ :=
              ring_write_pos_eq_free_runs_commit bufLw bufInj hRingWf hPosNat hRingW
            let payload : Slice U8 := Slice.from (data.val.take count.val) (by
              have hd := data.property; simp only [List.length_take]; omega)
            let nm : fictionet_interface_streams.tcp.TcpName := ⟨at_, row.generation⟩
            have hMatch : conn.Conn.matches_name
                tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
                row row.generation = ok true := by
              unfold conn.Conn.matches_name; simp [hNotOrph]
            let rowMid : conn.Conn B G := { row with send_buffer := { row.send_buffer with storage := rNext.storage } }
            let rowFinal : conn.Conn B G := { row with owes := true, send_buffer := rNext }
            have hMatchMid : conn.Conn.matches_name
                tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
                rowMid row.generation = ok true := by
              unfold conn.Conn.matches_name; simp [rowMid, hNotOrph]
            have hWriteSpec := ring_write_spec bufLw row.send_buffer data hRingWf
            have hCapLenEq : (bufLw.view rNext.storage).length = (bufLw.view row.send_buffer.storage).length := by
              obtain ⟨_, _, hw1, _, hlenEq, _, _, _, _, _⟩ := hWriteSpec
              obtain ⟨_, hrn⟩ := Library.ok_pair_inj (hw1.symm.trans hRingW)
              rw [← hrn]; exact hlenEq
            have hPastMid : user.Conn.send_past_limit
                tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
                rowMid = ok false := by
              have hbF : bPast = false := by
                cases hb : bPast
                · rfl
                · exfalso; exact hNotPast hb
              rw [hbF] at hbPast
              unfold user.Conn.send_past_limit ring.Ring.capacity at hbPast ⊢
              rw [bufLw.as_ref rNext.storage, Std.bind_ok]
              rw [bufLw.as_ref row.send_buffer.storage, Std.bind_ok] at hbPast
              have hSlEq : Slice.len (bufLw.view rNext.storage) = Slice.len (bufLw.view row.send_buffer.storage) :=
                UScalar.eq_of_val_eq (by rw [Slice.len_val, Slice.len_val]; exact hCapLenEq)
              rw [hSlEq]
              exact hbPast
            have hRoomMid : ∃ rm, ring.Ring.room
                tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                rowMid.send_buffer = ok rm ∧ ¬ (count > rm) := by
              unfold ring.Ring.room
              rw [bufLw.as_ref rNext.storage, Std.bind_ok]
              obtain ⟨_, _, hw1, _, _, htk, _, _, _, _⟩ := hWriteSpec
              obtain ⟨hct, _⟩ := Library.ok_pair_inj (hw1.symm.trans hRingW)
              have hCapEq : (Slice.len (bufLw.view rNext.storage)).val = (bufLw.view row.send_buffer.storage).length := by
                rw [Slice.len_val]; exact hCapLenEq
              obtain ⟨rm, hrm, hrmv, -⟩ := TcpLayerAcceptable.ok_of_spec
                (UScalar.sub_spec (x := Slice.len (bufLw.view rNext.storage)) (y := row.send_buffer.len)
                  (by have := hRingWf.2.1; omega))
              refine ⟨rm, hrm, ?_⟩
              intro hgt; change rm.val < count.val at hgt
              have : count.val = min data.length ((bufLw.view row.send_buffer.storage).length - row.send_buffer.len.val) := by
                rw [← hct]; exact htk
              omega
            obtain ⟨rm, hRm, hNotGt⟩ := hRoomMid
            obtain ⟨oR, nPutR, hbrR2, hoREq, hAgFin⟩ :
                ∃ oR nPutR, layer.Rows.row_mut TcpRows (putR (some rowMid)) at_ = ok (oR, nPutR) ∧
                  oR = some rowMid ∧ RowsAgree TcpRows (putL (some rowFinal)) (nPutR (some rowFinal)) := by
              obtain ⟨val2, pR2, hRd2, brR2⟩ := law.1 (putR (some rowMid)) at_
              obtain ⟨hCntM, hRowM⟩ := law.2.1 joined.upper.first.rows at_ row putR brR rowMid
              have hRdMid : layer.Rows.row TcpRows (putR (some rowMid)) at_ = ok (some rowMid) := by
                simpa using hRowM at_
              have hval2 : val2 = some rowMid := Library.ok_inj (hRd2.symm.trans hRdMid)
              subst val2
              obtain ⟨hCntF1, hRowF1⟩ := law.2.1 joined.upper.first.rows at_ row putR brR rowFinal
              obtain ⟨hCntF2, hRowF2⟩ := law.2.1 (putR (some rowMid)) at_ rowMid pR2 brR2 rowFinal
              have hAg2 : RowsAgree TcpRows (putR (some rowFinal)) (pR2 (some rowFinal)) := by
                refine ⟨hCntF1.trans (hCntM.symm.trans hCntF2.symm), fun j => ?_⟩
                rw [hRowF1 j, hRowF2 j]
                by_cases hj : j = at_
                · rw [ite_eq_left hj, ite_eq_left hj]
                · rw [ite_eq_right hj, ite_eq_right hj, hRowM j, ite_eq_right hj]
              exact ⟨some rowMid, pR2, brR2, rfl, (hbk rowFinal).trans hAg2⟩
            have hInPlace : (tcpHostApiWithSettleOn TcpMem deviceMtu).call joined.upper.first 0#u64
                (.inl (.SendWritten nm count false, payload)) =
                ok (.inl (.Taken, []), { ts'.host with rows := nPutR (some rowFinal) }) := by
              rw [hHostEq]
              dsimp only [tcpHostApiWithSettleOn, TcpProtoSpec.HostCalls.inPlaceCall]
              have hSr : stream.Tcp.send_room TcpMem { ss.tcp.host with rows := joined.upper.first.rows } nm =
                  ok (some (a, b), fun o => { ss.tcp.host with rows := putR (some { row with send_buffer := fback o }) }) := by
                unfold stream.Tcp.send_room stream.Tcp.named_mut
                rw [brR, Std.bind_ok, Std.uncurry_apply_pair]
                dsimp only
                dsimp only [nm]
                cases hs : row.incarnation.state
                · unfold user.Conn.send_refusal at ho1; rw [hs] at ho1
                  cases hf : row.incarnation.send.fin with
                  | None => rw [hf, Std.bind_ok, ite_eq_left rfl] at ho1; cases Library.ok_inj ho1
                  | Queued => rw [hf, Std.bind_ok, ite_eq_right (by decide)] at ho1; cases Library.ok_inj ho1
                  | Sent _ => rw [hf, Std.bind_ok, ite_eq_right (by decide)] at ho1; cases Library.ok_inj ho1
                all_goals
                  simp only [Std.bind_ok]
                  rw [hMatch, Std.bind_ok, ite_eq_right (by decide),
                    Std.bind_ok, Std.uncurry_apply_pair]
                  dsimp only
                  rw [hFree, Std.bind_ok, Std.uncurry_apply_pair]
              rw [hSr, Std.bind_ok, Std.uncurry_apply_pair]
              dsimp only
              rw [hMidEq, hSliceLen, TcpEffect.Tcp.host_call_eq, tcp_step_clock_zero, Std.bind_ok,
                Std.uncurry_apply_pair]
              dsimp only [Tcp.host_send]
              rw [hbrR2, Std.bind_ok, Std.uncurry_apply_pair, hoREq]
              dsimp only [nm]
              rw [hMatchMid, Std.bind_ok, ite_eq_left rfl]
              have hNotClk : ¬ (ss.tcp.host.clock > rowMid.now) := by
                intro hgt; change row.now.val < ss.tcp.host.clock.val at hgt; omega
              rw [ite_eq_right hNotClk, Std.bind_ok]
              have hRowMidNow : ({ rowMid with now := rowMid.now } : conn.Conn B G) = rowMid := rfl
              rw [hRowMidNow]
              unfold user.Conn.send_written_urgent
              have hRefMid : user.Conn.send_refusal rowMid = ok none := ho1
              rw [hRefMid, Std.bind_ok, hPastMid, Std.bind_ok, ite_eq_right (by decide),
                hRm, Std.bind_ok, ite_eq_right hNotGt]
              have hCommit' : ring.Ring.commit
                  tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                  tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                  rowMid.send_buffer count = ok rNext := by
                dsimp only [rowMid]; rw [← hMidEq]; exact hCommit
              rw [hCommit', Std.bind_ok, ite_eq_right (by decide), Std.bind_ok, Std.uncurry_apply_pair]
              have hOwes : (rowMid.owes || decide (count > 0#usize)) = true := by simp [hPos]
              rw [hOwes]
              simp only [Std.bind_ok, Std.uncurry_apply_pair, hts'Host, ← htEq]
              rfl
            have hAgFinal : RowsAgree TcpRows ts'.host.rows (nPutR (some rowFinal)) := by
              rw [hts'Host, ← htEq]; exact hAgFin
            have htbFinal : ts'.host.too_big = ss.tcp.host.too_big := by
              rw [hts'Host, ← htEq]
            exact tcp_settle_call_preserves_live live rfl htbFinal trivial hInPlace hAgFinal
          · rw [ite_eq_right hPos] at hws
            obtain ⟨_, htEq⟩ := Library.ok_pair_inj hws
            have hCount0 : count = 0#usize := UScalar.eq_of_val_eq (by
              have : ¬ (0#usize).val < count.val := hPos
              have h0 : (0#usize).val = 0 := rfl; omega)
            subst count
            have hrEq := ring_write_zero_eq bufLw bufInj hRingWf hRingW
            subst rNext
            exact hSameKeep (by simpa using htEq.symm)

/-- `TcpSockets.recv_slice` preserves `PollLiveStateByRows` when the target
row's receive ring is well-formed and (if positive bytes are read)
`host.clock.val ≤ row.now.val`. -/
theorem public_tcp_recv_slice_preserves_live (law : RowsLawful TcpRows)
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    (bufLw : PoolProofs.Lawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst)
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : TcpBundleAt deviceMtu bundleInitial headerGuard} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss : Socks} {ts' : TcpSocks} {control : Control}
    {h : sockets.TcpHandle} {out out' : Slice U8}
    {res : core.result.Result Usize sockets.tcp.RecvError}
    (live : SlLive bundle linkLaws initial deviceMtu allowTcp s ss control joined)
    (hRowReady : ∀ at_ row,
      layer.Rows.row TcpRows ss.tcp.host.rows at_ = ok (some row) →
      RingWf bufLw row.recv_buffer ∧
      (∀ n, res = .Ok n → 0 < n.val → ss.tcp.host.clock.val ≤ row.now.val))
    (run : sockets.tcp_data.TcpSockets.recv_slice tcp ss.tcp h out = ok (res, ts', out')) :
    ∃ final, SlLive bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ts' }) control final := by
  have hHostEq := slice_related_first_host_eq live.related
  have handleReadInto : ∀ {at_ : Usize},
      sockets.tcp_data.TcpSockets.read_into tcp ss.tcp at_ out = ok (res, ts', out') →
      ∃ final, SlLive bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ts' }) control final := by
    intro at_ hri
    unfold sockets.tcp_data.TcpSockets.read_into at hri
    obtain ⟨⟨r1, t, out1⟩, hrr, hri⟩ := Library.bind_ok_inv hri
    simp only [Std.uncurry_apply_pair] at hri
    have hts'Host : ts'.host = t := by
      cases r1 with
      | Err te =>
        dsimp only at hri
        cases te <;> (obtain ⟨_, h2⟩ := Library.ok_pair_inj hri; exact congrArg (fun x => x.host) (Prod.mk.inj h2).1.symm)
      | Ok p =>
        obtain ⟨count0, owes0⟩ := p
        cases owes0 with
        | true =>
          change (if true = true then _ else _) = _ at hri
          simp only [↓reduceIte] at hri
          obtain ⟨ts1, hmk, hri⟩ := Library.bind_ok_inv hri
          obtain ⟨_, h2⟩ := Library.ok_pair_inj hri
          rw [← (Prod.mk.inj h2).1]; simpa using tcp_mark_input_host hmk
        | false =>
          change (if false = true then _ else _) = _ at hri
          simp only [Bool.false_eq_true, ↓reduceIte] at hri
          obtain ⟨_, h2⟩ := Library.ok_pair_inj hri
          exact congrArg (fun x => x.host) (Prod.mk.inj h2).1.symm
    unfold stream.Tcp.read_recv_at at hrr
    obtain ⟨val, putL, putR, brL, brR, hbk⟩ := live.related.1.borrow law at_
    rw [brL, Std.bind_ok, Std.uncurry_apply_pair] at hrr
    have hSameKeep : ∀ (hEq : t = { ss.tcp.host with rows := putL val }),
        ∃ final, SlLive bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ts' }) control final := by
      intro hEq
      have hAg : RowsAgree TcpRows ts'.host.rows joined.upper.first.rows := by
        rw [hts'Host, hEq]; exact (rowsLawful_row_mut_unchanged law brL).trans live.related.1
      refine ⟨joined, ⟨⟨hAg, ?_⟩, live.prior, live.lastNowLeMax, live.clockMicros, live.linkDue,
        ⟨by rw [hts'Host, hEq]; exact live.quiet.1, live.quiet.2⟩,
        ⟨⟨live.startLive.1.socketsReady, live.startLive.1.lowerReady,
          live.startLive.1.lastNowLeMax, live.startLive.1.udpSources⟩,
          live.startLive.2.1, live.startLive.2.2.1, live.startLive.2.2.2⟩⟩⟩
      conv_lhs => rw [live.related.2]
      simp only [joinedView, withTcpRows, hts'Host, hEq]
    cases val with
    | none =>
      dsimp only at hrr
      obtain ⟨_, h2⟩ := Library.ok_pair_inj hrr
      exact hSameKeep (Prod.mk.inj h2).1.symm
    | some row =>
      dsimp only at hrr
      have hRowRead : layer.Rows.row TcpRows ss.tcp.host.rows at_ = ok (some row) :=
        rowsLawful_row_of_row_mut law brL
      obtain ⟨hRingWf, hRowClk⟩ := hRowReady at_ row hRowRead
      obtain ⟨⟨st, bClosed⟩, hst, hrr⟩ := Library.bind_ok_inv hrr
      simp only [Std.uncurry_apply_pair] at hrr
      have hstEq : st = row.incarnation.state := by
        cases h : row.incarnation.state <;>
          simp only [h, ok.injEq, Prod.mk.injEq] at hst <;> exact hst.1.symm
      subst hstEq
      have hRowSelf : ({ row with incarnation := { row.incarnation with state := row.incarnation.state } } :
          conn.Conn B G) = row := rfl
      rw [hRowSelf] at hrr
      split at hrr
      · obtain ⟨_, h2⟩ := Library.ok_pair_inj hrr
        exact hSameKeep (Prod.mk.inj h2).1.symm
      · rename_i hLive
        have hNotClosed : bClosed = false := by
          cases hc : bClosed
          · rfl
          · exfalso; exact hLive (by simp [hc])
        have hNotOrph : row.orphaned = false := by
          cases ho : row.orphaned
          · rfl
          · exfalso; exact hLive (by simp [ho])
        obtain ⟨bOutEmpty, hbOutEmpty, hrr⟩ := Library.bind_ok_inv hrr
        split at hrr
        · rename_i hHasData
          have hHasPair : (row.recv_buffer.len > 0#usize) ∧ bOutEmpty = false := by
            have hB : decide (row.recv_buffer.len > 0#usize) = true ∧ (!bOutEmpty) = true :=
              Bool.and_eq_true_iff.mp hHasData
            refine ⟨of_decide_eq_true hB.1, ?_⟩
            cases hb : bOutEmpty
            · rfl
            · simp [hb] at hB
          have hRecvPos : 0 < row.recv_buffer.len.val := hHasPair.1
          have hOutPos : 0 < out.val.length := by
            have hne : bOutEmpty = false := hHasPair.2
            unfold core.slice.Slice.is_empty at hbOutEmpty
            rw [hne] at hbOutEmpty
            have hlen0 : decide (out.length = 0) = false := Library.ok_inj hbOutEmpty
            have hnz : out.length ≠ 0 := of_decide_eq_false hlen0
            have hvl : out.val.length = out.length := rfl
            omega
          obtain ⟨⟨first, second⟩, hready, hrr⟩ := Library.bind_ok_inv hrr
          simp only [Std.uncurry_apply_pair] at hrr
          obtain ⟨⟨taken, outA⟩, hcp1, hrr⟩ := Library.bind_ok_inv hrr
          simp only [Std.uncurry_apply_pair] at hrr
          obtain ⟨_, _, hrr⟩ := Library.bind_ok_inv hrr
          obtain ⟨⟨outB, count⟩, hcp2, hrr⟩ := Library.bind_ok_inv hrr
          simp only [Std.uncurry_apply_pair] at hrr
          obtain ⟨row1, hcons, hrr⟩ := Library.bind_ok_inv hrr
          obtain ⟨hr1Eq, h2⟩ := Library.ok_pair_inj hrr
          obtain ⟨htEq, _⟩ := Prod.mk.inj h2
          have hCapPos : 0 < (bufLw.view row.recv_buffer.storage).length := by
            by_contra h0
            have hle := hRingWf.2.1
            omega
          have hFront : first.val.length + second.val.length = row.recv_buffer.len.val := by
            unfold stream.ready_of user.Conn.readable at hready
            obtain ⟨a0, b0, hfr, hab⟩ := ring_front_spec bufLw row.recv_buffer hRingWf
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hfr.symm.trans hready)
            have hlen := congrArg List.length hab
            rw [List.length_append, ringBytes, ringSlice_length _ _ _ hCapPos] at hlen
            exact hlen
          have hCpLen : ∀ {dst src dst' : Slice U8} {n : Usize},
              stream.copy_prefix dst src = ok (n, dst') →
              n.val = min src.val.length dst.val.length := by
            intro dst src dst' n hcp
            unfold stream.copy_prefix at hcp
            obtain ⟨n0, hn0, hcp⟩ := Library.bind_ok_inv hcp
            have hn0v : n0.val = min src.val.length dst.val.length := by
              split at hn0
              · rename_i hlt; cases Library.ok_inj hn0
                have hs : (Slice.len src).val = src.val.length := Slice.len_val src
                have hd : (Slice.len dst).val = dst.val.length := Slice.len_val dst
                have hlt' : (Slice.len src).val < (Slice.len dst).val := hlt
                omega
              · rename_i hlt; cases Library.ok_inj hn0
                have hs : (Slice.len src).val = src.val.length := Slice.len_val src
                have hd : (Slice.len dst).val = dst.val.length := Slice.len_val dst
                have hlt' : ¬ (Slice.len src).val < (Slice.len dst).val := hlt
                omega
            split at hcp
            · obtain ⟨⟨_, _⟩, _, hcp⟩ := Library.bind_ok_inv hcp
              simp only [Std.uncurry_apply_pair] at hcp
              obtain ⟨_, _, hcp⟩ := Library.bind_ok_inv hcp
              obtain ⟨_, _, hcp⟩ := Library.bind_ok_inv hcp
              obtain ⟨rfl, _⟩ := Library.ok_pair_inj hcp; exact hn0v
            · obtain ⟨rfl, _⟩ := Library.ok_pair_inj hcp; exact hn0v
          have hTakenVal := hCpLen hcp1
          have hFirstPos : 0 < first.val.length := by
            unfold stream.ready_of user.Conn.readable at hready
            have hFr := (TcpEffect.front_effect _ _ _ _ _).mp hready
            cases hFr with
            | empty _ hz =>
              have : row.recv_buffer.len.val = 0 := by rw [hz]; rfl
              omega
            | whole _ _ _ _ _ =>
              have hse : TcpEffect.emptyRun.val.length = 0 := rfl
              omega
            | split view _ _ _ toEnd _ _ =>
              have hst := Library.ok_inj ((bufLw.as_ref row.recv_buffer.storage).symm.trans view)
              subst hst
              have hstLt : row.recv_buffer.start.val < (bufLw.view row.recv_buffer.storage).length :=
                hRingWf.2.2.1 hCapPos
              obtain ⟨s1, hs1, _, hs1l⟩ := TcpLayerAcceptable.ok_of_spec
                (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
                  { start := row.recv_buffer.start } (bufLw.view row.recv_buffer.storage)
                  (by show row.recv_buffer.start.val ≤ (bufLw.view row.recv_buffer.storage).length; omega))
              have hs1' : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
                  (bufLw.view row.recv_buffer.storage) { start := row.recv_buffer.start } = ok s1 := by
                simpa only [Slice.index_SliceIndexRangeFromUsizeSliceInst] using hs1
              have hfEq := Library.ok_inj (hs1'.symm.trans toEnd)
              rw [← hfEq]
              have hs1v : s1.val.length = s1.length := rfl
              have hsl : s1.length = (bufLw.view row.recv_buffer.storage).length - row.recv_buffer.start.val := hs1l
              omega
          have hCountBounds : 0 < count.val ∧ count.val ≤ row.recv_buffer.len.val := by
            split at hcp2
            · rename_i hwrap
              obtain ⟨⟨_, _⟩, _, hcp2⟩ := Library.bind_ok_inv hcp2
              simp only [Std.uncurry_apply_pair] at hcp2
              obtain ⟨⟨i2, _⟩, hcp2b, hcp2⟩ := Library.bind_ok_inv hcp2
              simp only [Std.uncurry_apply_pair] at hcp2
              obtain ⟨c1, hc1, hcp2⟩ := Library.bind_ok_inv hcp2
              obtain ⟨_, rfl⟩ := Library.ok_pair_inj hcp2
              have hi2v := hCpLen hcp2b
              have hsum := UScalar.add_equiv taken i2
              rw [hc1] at hsum
              have htakenEq : taken.val = first.val.length := by
                have hB := Bool.and_eq_true_iff.mp hwrap
                have hB1 := Bool.and_eq_true_iff.mp hB.1
                have h2 : taken = Slice.len first := of_decide_eq_true hB1.1
                rw [h2, Slice.len_val]
              have hc1v : c1.val = taken.val + i2.val := hsum.2.1
              omega
            · obtain ⟨_, rfl⟩ := Library.ok_pair_inj hcp2; omega
          have hResOk : res = .Ok count := by
            rw [← hr1Eq] at hri
            cases hOw : row1.owes with
            | true =>
              rw [hOw] at hri
              change (if true = true then _ else _) = _ at hri
              simp only [↓reduceIte] at hri
              obtain ⟨_, _, hri⟩ := Library.bind_ok_inv hri
              exact (Library.ok_pair_inj hri).1.symm
            | false =>
              rw [hOw] at hri
              change (if false = true then _ else _) = _ at hri
              simp only [Bool.false_eq_true, ↓reduceIte] at hri
              exact (Library.ok_pair_inj hri).1.symm
          have hClkLe := hRowClk count hResOk hCountBounds.1
          have hConsEq := user_conn_consume_eq_nonempty bufLw hCountBounds.1 hCountBounds.2 hcons
          let nm : fictionet_interface_streams.tcp.TcpName := ⟨at_, row.generation⟩
          have hMatch : conn.Conn.matches_name
              tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
              tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
              tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
              tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
              row row.generation = ok true := by
            unfold conn.Conn.matches_name; simp [hNotOrph]
          have hRecvReady : user.Conn.receive
              tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
              tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
              tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
              tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
              row = ok user.Receive.Ready := by
            unfold user.Conn.receive
            have hGt0 : row.recv_buffer.len > 0#usize := hRecvPos
            cases hs : row.incarnation.state <;>
              simp only [hs, ok.injEq, Prod.mk.injEq] at hst <;>
              simp only [Std.bind_ok, Std.uncurry_apply_pair]
            all_goals
              try (have hbc := hst.2; rw [hNotClosed] at hbc; cases hbc)
              try (rw [ite_eq_right (by decide), ite_eq_left hGt0])
          have hReadableR : stream.Tcp.readable TcpMem { ss.tcp.host with rows := joined.upper.first.rows } nm =
              ok (first, second) := by
            unfold stream.Tcp.readable stream.Tcp.named
            rw [rowsLawful_row_of_row_mut law brR, Std.bind_ok]
            dsimp only
            dsimp only [nm]
            cases hs : row.incarnation.state
            · simp only [hs, ok.injEq, Prod.mk.injEq] at hst
              have hbc := hst.2; rw [hNotClosed] at hbc; cases hbc
            all_goals
              simp only [Std.bind_ok]
              rw [hMatch, Std.bind_ok, ite_eq_right (by decide), Std.bind_ok]
              exact hready
          have hInPlace : (tcpHostApiWithSettleOn TcpMem deviceMtu).call joined.upper.first 0#u64
              (.inl (.ReceiveRead nm count, emptyByteSlice)) =
              ok (.inl (.Received count, first.val ++ second.val), { ts'.host with rows := putR (some row1) }) := by
            rw [hHostEq]
            dsimp only [tcpHostApiWithSettleOn, TcpProtoSpec.HostCalls.inPlaceCall]
            rw [hReadableR, Std.bind_ok, Std.uncurry_apply_pair]
            rw [TcpEffect.Tcp.host_call_eq, tcp_step_clock_zero, Std.bind_ok, Std.uncurry_apply_pair]
            dsimp only [Tcp.host_receive]
            rw [brR, Std.bind_ok, Std.uncurry_apply_pair]
            dsimp only [nm]
            rw [hMatch, Std.bind_ok, ite_eq_left rfl]
            have hNotClk : ¬ (ss.tcp.host.clock > row.now) := by
              intro hgt; change row.now.val < ss.tcp.host.clock.val at hgt; omega
            rw [ite_eq_right hNotClk, Std.bind_ok]
            have hRowNow : ({ row with now := row.now } : conn.Conn B G) = row := rfl
            rw [hRowNow, hRecvReady, Std.bind_ok]
            have hMin : (if count < row.recv_buffer.len then ok count else ok row.recv_buffer.len) = ok count := by
              by_cases hlt : count < row.recv_buffer.len
              · rw [ite_eq_left hlt]
              · rw [ite_eq_right hlt]
                have : row.recv_buffer.len = count := UScalar.eq_of_val_eq (by
                  have : ¬ count.val < row.recv_buffer.len.val := hlt; omega)
                rw [this]
            rw [hMin, Std.bind_ok, hConsEq, Std.bind_ok, Std.bind_ok]
            simp only [Std.bind_ok, Std.uncurry_apply_pair, hts'Host, ← htEq]
          have hAgFinal : RowsAgree TcpRows ts'.host.rows (putR (some row1)) := by
            rw [hts'Host, ← htEq]; exact hbk row1
          have htbFinal : ts'.host.too_big = ss.tcp.host.too_big := by
            rw [hts'Host, ← htEq]
          exact tcp_settle_call_preserves_live live rfl htbFinal trivial hInPlace hAgFinal
        · split at hrr
          · obtain ⟨_, h2⟩ := Library.ok_pair_inj hrr; exact hSameKeep (Prod.mk.inj h2).1.symm
          · obtain ⟨o1, _, hrr⟩ := Library.bind_ok_inv hrr
            cases o1 with
            | none =>
              dsimp only at hrr
              obtain ⟨_, h2⟩ := Library.ok_pair_inj hrr
              exact hSameKeep (Prod.mk.inj h2).1.symm
            | some _ =>
              dsimp only at hrr
              obtain ⟨_, h2⟩ := Library.ok_pair_inj hrr
              exact hSameKeep (Prod.mk.inj h2).1.symm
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
      · unfold sockets.tcp_data.TcpSockets.recv_none at run
        exact handleReadInto run

end SliceOps

#print axioms public_tcp_send_slice_preserves_live
#print axioms public_tcp_recv_slice_preserves_live

end StackGlue.Poll
