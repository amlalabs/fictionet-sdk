import StackProofs.Top.Glue.PollTcpSendInPlaceRefusalsCore

/-! # Standalone `send_written` and paired `send_room` / `send_written` outcome transitions -/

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

private theorem list_set_opt_some_ref {α : Type} (l : List α) (i : Nat) (x : α) :
    l.set_opt i (some x) = l.set i x := by
  induction l generalizing i with
  | nil => cases i <;> rfl
  | cons _ _ ih =>
    cases i with
    | zero => rfl
    | succ k => simp [List.set_opt, ih]

/-- Every outcome of `TcpSockets.send_written` (`Ok ()` at `n = 0`, `Err .InvalidHandle`,
`Err .InvalidCount` with `drop_room`, `Err .InvalidState` from `send_name`, and
`Err .InvalidState` or `Ok ()` from `host_call .SendWritten`) preserves
`PollLiveStateByRows` on the actual returned socket state `ts'`. -/
theorem public_tcp_send_written_outcome_preserves_live
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : TcpBundleAt deviceMtu bundleInitial headerGuard} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    (laws : TcpStorageLaws TcpMem)
    (inj : BufferAsRefInjective (TcpMem).coreconvertAsRefSelf_BufferSliceU8Inst)
    {s : iface.InterfaceOf R MB} {ss : Socks} {ts' : TcpSocks} {control : Control}
    {h : sockets.TcpHandle} {n : Usize}
    {res : core.result.Result Unit sockets.tcp.SendError}
    (hwf : ∀ at_ row, layer.Rows.row TcpRows ss.tcp.host.rows at_ = ok (some row) →
      RingWf (bufLaw laws) row.send_buffer)
    (live : IoLive bundle linkLaws initial deviceMtu allowTcp s ss control joined)
    (hWritten : sockets.tcp_data.TcpSockets.send_written tcp ss.tcp h n = ok (res, ts')) :
    ∃ final,
      IoLive bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ts' }) control final ∧
      ((res = .Err .InvalidHandle ∨ n = 0#usize ∨ res = .Err .InvalidCount) →
        ts'.host = ss.tcp.host ∧ final = joined) := by
  unfold sockets.tcp_data.TcpSockets.send_written at hWritten
  obtain ⟨r, _, hWritten⟩ := Library.bind_ok_inv hWritten
  cases r with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hWritten
    exact ⟨joined, live, fun _ => ⟨rfl, rfl⟩⟩
  | Ok at_ =>
    obtain ⟨⟨_, _⟩, _, hWritten⟩ := Library.bind_ok_inv hWritten; simp only [Std.uncurry_apply_pair] at hWritten
    obtain ⟨ts1, hDrop, hWritten⟩ := Library.bind_ok_inv hWritten
    have hTs1Host : ts1.host = ss.tcp.host := tcp_drop_room_host hDrop
    by_cases hZero : n = 0#usize
    · rw [ite_eq_left hZero] at hWritten
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hWritten
      exact ⟨joined, tcp_meta_update_preserves_live live hTs1Host rfl, fun _ => ⟨hTs1Host, rfl⟩⟩
    · rw [ite_eq_right hZero] at hWritten
      split at hWritten
      · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hWritten
        exact ⟨joined, tcp_meta_update_preserves_live live hTs1Host rfl, fun _ => ⟨hTs1Host, rfl⟩⟩
      · obtain ⟨r1, _, hWritten⟩ := Library.bind_ok_inv hWritten
        obtain ⟨cf, hCf, hWritten⟩ := Library.bind_ok_inv hWritten
        cases r1 with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hCf
          cases Library.ok_inj hCf
          dsimp only at hWritten
          obtain ⟨rErr, hFr, hWritten⟩ := Library.bind_ok_inv hWritten
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hWritten
          exact ⟨joined, tcp_meta_update_preserves_live live hTs1Host rfl, fun _ => ⟨hTs1Host, rfl⟩⟩
        | Ok nm =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hCf
          cases Library.ok_inj hCf
          dsimp only at hWritten
          obtain ⟨ts2, hMk, hWritten⟩ := Library.bind_ok_inv hWritten
          obtain ⟨⟨tha, t⟩, hCall, hWritten⟩ := Library.bind_ok_inv hWritten; simp only [Std.uncurry_apply_pair] at hWritten
          have hResNe : res ≠ .Err .InvalidHandle ∧ res ≠ .Err .InvalidCount := by
            cases tha <;>
            · obtain ⟨hR, _⟩ := Library.ok_pair_inj hWritten
              rw [← hR]
              exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
          have hTs' : ts' = { ts2 with host := t } := by
            cases tha <;> exact (Library.ok_pair_inj hWritten).2.symm
          subst hTs'
          have hTs2Host : ts2.host = ss.tcp.host := (tcp_mark_input_host hMk).trans hTs1Host
          have hHostEq : joined.upper.first = { ss.tcp.host with rows := joined.upper.first.rows } :=
            congrArg (fun j : Layers => j.upper.first) live.related.2
          have hJoinedWf : ∀ row,
              layer.Rows.row TcpRows joined.upper.first.rows nm.row = ok (some row) →
              RingWf (bufLaw laws) row.send_buffer := by
            intro row hRow; rw [← live.related.1.row nm.row] at hRow; exact hwf nm.row row hRow
          obtain ⟨oR, srBackR, hSrR, _, _, _⟩ :=
            send_room_write_spec TcpMem laws joined.upper.first nm emptyByteSlice hJoinedWf
          obtain ⟨hUnchFields, hUnchAgree⟩ :=
            stream_send_room_unchanged_rows_agree laws inj hJoinedWf hSrR
          have hAgreeBack : RowsAgree TcpRows ss.tcp.host.rows (srBackR oR).rows :=
            live.related.1.trans hUnchAgree.symm
          obtain ⟨outRows, hCall', hAgreeOut, hTooBig⟩ :=
            tcp_host_call_rows laws.rows (hTs2Host.symm ▸ hAgreeBack) hCall
          have hCallRest : { ts2.host with rows := (srBackR oR).rows } = srBackR oR := by
            rw [hTs2Host, hUnchFields, hHostEq]
          rw [hCallRest] at hCall'
          let payList : List U8 := match oR with
            | none => List.replicate n.val 0#u8
            | some (a, b) => ((a.val ++ b.val) ++ List.replicate n.val 0#u8).take n.val
          have hPayLen : payList.length = n.val := by
            cases oR with
            | none => simp [payList]
            | some p => simp only [payList, List.length_take, List.length_append, List.length_replicate]; omega
          let paySlice : Slice U8 := Slice.from payList (by
            rw [hPayLen]; simpa [Usize.max, UScalar.max, Usize.numBits] using Nat.le_sub_one_of_lt n.hmax)
          have hSliceLen : Slice.len paySlice = n :=
            UScalar.eq_of_val_eq (by
              have : (Slice.len paySlice).val = paySlice.val.length := rfl
              rw [this]; simpa [paySlice] using hPayLen)
          have hInPlace : (tcpHostApiWithSettleOn TcpMem deviceMtu).call
              joined.upper.first ts2.now (.inl (.SendWritten nm n false, paySlice)) =
              ok (.inl (tha, []), { t with rows := outRows }) := by
            dsimp only [tcpHostApiWithSettleOn, TcpProtoSpec.HostCalls.inPlaceCall]
            rw [hSrR, Std.bind_ok, Std.uncurry_apply_pair]
            cases oR with
            | none => dsimp only; rw [hSliceLen, hCall']; simp only [Std.bind_ok, Std.uncurry_apply_pair]
            | some p =>
              obtain ⟨a, b⟩ := p; dsimp only
              have ha : writtenOver a paySlice.val = a := by
                apply Slice.ext; simp only [writtenOver, paySlice, payList, Slice.from_val]
                apply List.ext_getElem (by simp; omega)
                intro i hi1 hi2
                rw [List.getElem_append]
                split_ifs with h1
                · simp only [List.getElem_take]
                  have hiA : i < a.val.length := hi2
                  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hiA]
                · simp only [List.getElem_drop]
                  congr 1; simp only [List.length_take] at h1 ⊢; omega
              have hb : writtenOver b (paySlice.val.drop a.length) = b := by
                apply Slice.ext; simp only [writtenOver, paySlice, payList, Slice.from_val, Slice.length]
                apply List.ext_getElem (by simp; omega)
                intro i hi1 hi2
                rw [List.getElem_append]
                split_ifs with h1
                · simp only [List.getElem_take, List.getElem_drop]
                  have hiB : i < b.val.length := hi2
                  rw [List.getElem_append_left (by simp; omega),
                    List.getElem_append_right (by omega)]
                  congr 1; omega
                · simp only [List.getElem_drop]
                  congr 1; simp only [List.length_take, List.length_drop] at h1 ⊢; omega
              rw [ha, hb, hSliceLen, hCall']; simp only [Std.bind_ok, Std.uncurry_apply_pair]
          obtain ⟨final, hLiveFinal⟩ :=
            tcp_settle_call_preserves_live (ss' := { ss with tcp := { ts2 with host := t } })
              live rfl (hTooBig.trans (by rw [hTs2Host])) trivial hInPlace hAgreeOut
          exact ⟨final, hLiveFinal, fun hImp => by
            rcases hImp with h1 | h2 | h3
            · exact (hResNe.1 h1).elim
            · exact (hZero h2).elim
            · exact (hResNe.2 h3).elim⟩

/-- Paired `TcpSockets.send_room = ok (.Ok first, back)` + `writtenOver` +
`TcpSockets.send_written` covering all outcomes on the actual returned state. -/
theorem public_tcp_send_inplace_all_outcomes_preserves_live
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : TcpBundleAt deviceMtu bundleInitial headerGuard} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    (laws : TcpStorageLaws TcpMem)
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (inj : BufferAsRefInjective (TcpMem).coreconvertAsRefSelf_BufferSliceU8Inst)
    {s : iface.InterfaceOf R MB} {ss : Socks} {ts' : TcpSocks} {control : Control}
    {h : sockets.TcpHandle} {first payload : Slice U8} {n : Usize}
    {back : core.result.Result (Slice U8) sockets.tcp.SendError → TcpSocks}
    {res : core.result.Result Unit sockets.tcp.SendError}
    (hwf : ∀ at_ row, layer.Rows.row TcpRows ss.tcp.host.rows at_ = ok (some row) →
      RingWf (bufLaw laws) row.send_buffer)
    (hFits : payload.val.length ≤ first.val.length)
    (hCommitLen : 0 < n.val → n.val ≤ first.val.length → n = Slice.len payload)
    (live : IoLive bundle linkLaws initial deviceMtu allowTcp s ss control joined)
    (hRoom : sockets.tcp_data.TcpSockets.send_room tcp ss.tcp h = ok (.Ok first, back))
    (hWritten : sockets.tcp_data.TcpSockets.send_written tcp
      (back (.Ok (writtenOver first payload.val))) h n = ok (res, ts')) :
    (∃ final, IoLive bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ts' }) control final) ∨
    (((∃ e, res = .Err e) ∨ n = 0#usize) ∧
      ts'.host = { ss.tcp.host with rows := ts'.host.rows } ∧
      ts'.host.too_big = ss.tcp.host.too_big ∧
      RowsHeld TcpMem laws ss.tcp.host ts'.host.rows ∧
      (payload.val = [] →
        IoLive bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ts' }) control joined)) := by
  have hUncomm := public_tcp_send_room_uncommitted_rowsHeld laws inj hwf hFits hRoom
  set tsMid := back (.Ok (writtenOver first payload.val)) with hTsMidDef
  obtain ⟨hMidFields, hMidTb, hMidHeld, hMidNil⟩ := hUncomm
  have hEarly (hTag : (∃ e, res = .Err e) ∨ n = 0#usize) (hHostSame : ts'.host = tsMid.host) :
      ((∃ e, res = .Err e) ∨ n = 0#usize) ∧
      ts'.host = { ss.tcp.host with rows := ts'.host.rows } ∧
      ts'.host.too_big = ss.tcp.host.too_big ∧
      RowsHeld TcpMem laws ss.tcp.host ts'.host.rows ∧
      (payload.val = [] →
        IoLive bundle linkLaws initial deviceMtu allowTcp s ({ ss with tcp := ts' }) control joined) := by
    refine ⟨hTag, by rw [hHostSame]; exact hMidFields, by rw [hHostSame]; exact hMidTb,
      by rw [hHostSame]; exact hMidHeld, fun hNil => ?_⟩
    exact tcp_rows_agree_update_preserves_live live (by rw [hHostSame]; exact hMidFields)
      (by rw [hHostSame]; exact hMidNil hNil)
  unfold sockets.tcp_data.TcpSockets.send_written at hWritten
  obtain ⟨rwR, hrwR, hWritten⟩ := Library.bind_ok_inv hWritten
  cases rwR with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hWritten
    exact Or.inr (hEarly (Or.inl ⟨_, rfl⟩) rfl)
  | Ok at2 =>
    obtain ⟨⟨roomVal, _⟩, hRoomRead, hWritten⟩ := Library.bind_ok_inv hWritten; simp only [Std.uncurry_apply_pair] at hWritten
    obtain ⟨ts1, hDrop, hWritten⟩ := Library.bind_ok_inv hWritten
    have hTs1Host : ts1.host = tsMid.host := tcp_drop_room_host hDrop
    by_cases hZero : n = 0#usize
    · rw [ite_eq_left hZero] at hWritten
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hWritten
      exact Or.inr (hEarly (Or.inr hZero) hTs1Host)
    · rw [ite_eq_right hZero] at hWritten
      split at hWritten
      · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hWritten
        exact Or.inr (hEarly (Or.inl ⟨_, rfl⟩) hTs1Host)
      · rename_i hNotGt
        obtain ⟨r2, hr2, hWritten⟩ := Library.bind_ok_inv hWritten
        obtain ⟨cf, hCf, hWritten⟩ := Library.bind_ok_inv hWritten
        cases r2 with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hCf
          cases Library.ok_inj hCf
          dsimp only at hWritten
          obtain ⟨rErr, hFr, hWritten⟩ := Library.bind_ok_inv hWritten
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hWritten
          unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            core.convert.FromSame core.convert.FromSame.from at hFr
          dsimp only at hFr
          obtain ⟨_, _, hFr⟩ := Library.bind_ok_inv hFr
          have hErrTag : (∃ e', rErr = .Err e') ∨ n = 0#usize := by
            cases Library.ok_inj hFr; exact Or.inl ⟨_, rfl⟩
          exact Or.inr (hEarly hErrTag hTs1Host)
        | Ok nm2 =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hCf
          cases Library.ok_inj hCf
          dsimp only at hWritten
          obtain ⟨ts2, hMk, hWritten⟩ := Library.bind_ok_inv hWritten
          obtain ⟨⟨tha, t⟩, hCall, hWritten⟩ := Library.bind_ok_inv hWritten; simp only [Std.uncurry_apply_pair] at hWritten
          have hTs' : ts' = { ts2 with host := t } := by
            cases tha <;> exact (Library.ok_pair_inj hWritten).2.symm
          subst hTs'
          have hTs2Host : ts2.host = tsMid.host := (tcp_mark_input_host hMk).trans hTs1Host
          have hHostEq : joined.upper.first = { ss.tcp.host with rows := joined.upper.first.rows } :=
            congrArg (fun j : Layers => j.upper.first) live.related.2
          unfold sockets.tcp_data.TcpSockets.send_room at hRoom
          obtain ⟨r0, hr0, hRoom⟩ := Library.bind_ok_inv hRoom
          cases r0 with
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
                | some p =>
                  obtain ⟨first0, second0⟩ := p
                  obtain ⟨_, _, hRoom⟩ := Library.bind_ok_inv hRoom
                  split at hRoom
                  · cases (Library.ok_pair_inj hRoom).1
                  · obtain ⟨⟨es, asMutBack⟩, hAsMut, hRoom⟩ := Library.bind_ok_inv hRoom; simp only [Std.uncurry_apply_pair] at hRoom
                    obtain ⟨⟨eo, getMutBack⟩, hGetMut, hRoom⟩ := Library.bind_ok_inv hRoom; simp only [Std.uncurry_apply_pair] at hRoom
                    obtain ⟨es0, ab0, hRef0, hMut0, hBackRef0⟩ := entriesLaw ss.tcp.entries
                    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hMut0.symm.trans hAsMut)
                    unfold sockets.tcp.TcpSockets.row_of at hr0
                    obtain ⟨atCast, hCast, hr0⟩ := Library.bind_ok_inv hr0
                    rw [hRef0, Std.bind_ok] at hr0
                    obtain ⟨eoRef, hGetRef, hr0⟩ := Library.bind_ok_inv hr0
                    have heoSome : ∃ e0, eoRef = some e0 ∧ atCast = at_ := by
                      cases eoRef with
                      | none => dsimp only at hr0; cases Library.ok_inj hr0
                      | some e0 =>
                        dsimp only at hr0; split at hr0
                        · exact ⟨e0, rfl, core.result.Result.Ok.inj (Library.ok_inj hr0)⟩
                        · cases Library.ok_inj hr0
                    obtain ⟨e0, heoRefEq, hatEq⟩ := heoSome; subst atCast
                    simp only [core.slice.Slice.get, core.slice.index.Usize.get] at hGetRef
                    simp only [core.slice.Slice.get_mut] at hGetMut
                    have hIdx : es0.val[at_.val]? = some e0 := by
                      have h1 := Library.ok_inj hGetRef; rw [heoRefEq] at h1; simpa using h1
                    have hAtLt : at_.val < es0.val.length := (List.getElem?_eq_some_iff.mp hIdx).1
                    obtain ⟨heoEq, hGbEq⟩ := Library.ok_pair_inj hGetMut
                    have heoEq' : eo = some e0 := by rw [← heoEq]; simpa using hIdx
                    subst heoEq'; subst getMutBack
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
                    let eMid : sockets.TcpEntry := { e0 with room := Slice.len first, room_epoch := ss.tcp.epoch }
                    let esMid : Slice sockets.TcpEntry := es0.set_opt at_ (some eMid)
                    have hEsMidLen : esMid.length = es0.length := by simp [esMid, Slice.set_opt, Slice.length]
                    have hMidRef : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref tsMid.entries =
                        ok esMid := by simpa only [hTsMidDef, esMid, eMid] using hBackRef0 esMid hEsMidLen
                    have hat2 : at2 = at_ := by
                      unfold sockets.tcp.TcpSockets.row_of at hrwR
                      rw [hCast, Std.bind_ok] at hrwR
                      obtain ⟨_, _, hrwR⟩ := Library.bind_ok_inv hrwR
                      obtain ⟨eo2, _, hrwR⟩ := Library.bind_ok_inv hrwR
                      cases eo2 with
                      | none => dsimp only at hrwR; cases Library.ok_inj hrwR
                      | some _ =>
                        dsimp only at hrwR; split at hrwR
                        · exact (core.result.Result.Ok.inj (Library.ok_inj hrwR)).symm
                        · cases Library.ok_inj hrwR
                    subst at2
                    have hNm2 : nm2 = nm := by
                      unfold sockets.tcp_calls.TcpSockets.send_name sockets.tcp.TcpSockets.name_at at hr2
                      unfold sockets.tcp_calls.TcpSockets.drop_room at hDrop
                      obtain ⟨es1, ab1, hRef1, hMut1, hBackRef1⟩ := entriesLaw tsMid.entries
                      obtain rfl := Library.ok_inj (hRef1.symm.trans hMidRef)
                      rw [hMut1, Std.bind_ok, Std.uncurry_apply_pair] at hDrop
                      simp only [core.slice.Slice.get_mut, Std.bind_ok, Std.uncurry_apply_pair] at hDrop
                      have hMidIdx : esMid[at_]? = some eMid := by
                        show esMid.val[at_.val]? = some eMid
                        rw [show esMid.val = es0.val.set at_.val eMid from by
                          simp only [esMid, Slice.set_opt_val_eq, list_set_opt_some_ref]]
                        exact List.getElem?_set_self hAtLt
                      rw [hMidIdx] at hDrop; cases Library.ok_inj hDrop
                      let eDrop : sockets.TcpEntry := { eMid with room := 0#usize }
                      let esDrop : Slice sockets.TcpEntry := esMid.set_opt at_ (some eDrop)
                      have hRef2 : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref (ab1 esDrop) =
                          ok esDrop := hBackRef1 esDrop (by simp [esDrop, Slice.set_opt, Slice.length])
                      rw [hRef2, Std.bind_ok] at hr2
                      simp only [core.slice.Slice.get, core.slice.index.Usize.get] at hr2
                      have hAtLtMid : at_.val < esMid.val.length := by
                        simpa [esMid, Slice.set_opt_val_eq] using hAtLt
                      have hDropIdx : esDrop[at_]? = some eDrop := by
                        show esDrop.val[at_.val]? = some eDrop
                        rw [show esDrop.val = esMid.val.set at_.val eDrop from by
                          simp only [esDrop, Slice.set_opt_val_eq, list_set_opt_some_ref]]
                        exact List.getElem?_set_self hAtLtMid
                      rw [hDropIdx, Std.bind_ok] at hr2
                      change Std.bind (match e0.opened with
                          | none => ok none
                          | some g => ok (some ({ row := at_, generation := g } :
                              fictionet_interface_streams.tcp.TcpName))) _ = _ at hr2
                      rw [hOpenedEq.1, Std.bind_ok] at hr2
                      obtain ⟨_, _, hr2⟩ := Library.bind_ok_inv hr2
                      split at hr2
                      · have h2 := core.result.Result.Ok.inj (Library.ok_inj hr2)
                        rw [← h2]; cases nm; congr 1; exact hOpenedEq.2.symm
                      · cases Library.ok_inj hr2
                    subst nm2
                    have hRoomVal : roomVal = Slice.len first := by
                      unfold sockets.tcp_data.TcpSockets.room_at at hRoomRead
                      rw [hMidRef, Std.bind_ok] at hRoomRead
                      simp only [core.slice.Slice.get, core.slice.index.Usize.get] at hRoomRead
                      have hMidIdx : esMid[at_]? = some eMid := by
                        show esMid.val[at_.val]? = some eMid
                        rw [show esMid.val = es0.val.set at_.val eMid from by
                          simp only [esMid, Slice.set_opt_val_eq, list_set_opt_some_ref]]
                        exact List.getElem?_set_self hAtLt
                      rw [hMidIdx, Std.bind_ok] at hRoomRead
                      exact (Prod.mk.inj (Library.ok_inj hRoomRead)).1.symm
                    have hNPos : 0 < n.val := by
                      by_contra h0
                      have hEq0 : n.val = 0 := by omega
                      exact hZero (UScalar.eq_of_val_eq hEq0)
                    have hNLe : n.val ≤ first.val.length := by
                      have hNotGtN : ¬ (n > roomVal) := by
                        intro hGt
                        exact hNotGt (by simp [hGt])
                      have hLe : n.val ≤ roomVal.val := by
                        by_contra hContra
                        have hGt : n > roomVal := by show roomVal.val < n.val; omega
                        exact hNotGtN hGt
                      rw [hRoomVal] at hLe; exact hLe
                    have hNEqPay : n = Slice.len payload := hCommitLen hNPos hNLe
                    obtain ⟨srBackR, hsrR, hsrProp⟩ := tcp_send_room_rows laws.rows live.related.1 hsrL
                    have hSecondSame : writtenOver second0 (payload.val.drop first.val.length) = second0 := by
                      rw [List.drop_eq_nil_of_le hFits]; apply Slice.ext; simp [writtenOver]
                    let midArg := some (writtenOver first payload.val, second0)
                    obtain ⟨hL0, hR0, hAg0⟩ := hsrProp midArg
                    have hMidHostDef : tsMid.host = srBackL midArg := by simp only [hTsMidDef, midArg]
                    have hMidAgree : RowsAgree TcpRows ts2.host.rows (srBackR midArg).rows := by
                      rw [hTs2Host, hMidHostDef]; exact hAg0
                    have hMidRest : { ts2.host with rows := (srBackR midArg).rows } = srBackR midArg := by
                      rw [hTs2Host, hMidHostDef, hL0, hR0]
                    obtain ⟨outRows, hCall', hAgreeOut, hTbOut⟩ := tcp_host_call_rows laws.rows hMidAgree hCall
                    rw [hMidRest, hNEqPay] at hCall'
                    have hInPlace : (tcpHostApiWithSettleOn TcpMem deviceMtu).call joined.upper.first ts2.now
                        (.inl (.SendWritten nm (Slice.len payload) false, payload)) =
                        ok (.inl (tha, []), { t with rows := outRows }) := by
                      rw [hHostEq]; dsimp only [tcpHostApiWithSettleOn, TcpProtoSpec.HostCalls.inPlaceCall]
                      rw [hsrR, Std.bind_ok, Std.uncurry_apply_pair]; dsimp only
                      rw [hSecondSame, hCall']; simp only [Std.bind_ok, Std.uncurry_apply_pair]
                    exact Or.inl (tcp_settle_call_preserves_live (ss' := { ss with tcp := { ts2 with host := t } })
                      live rfl (hTbOut.trans (by rw [hTs2Host, hMidHostDef, hL0])) trivial hInPlace hAgreeOut)
              · cases (Library.ok_pair_inj hRoom).1

end TcpSendInPlaceRefusals

#print axioms public_tcp_send_written_outcome_preserves_live
#print axioms public_tcp_send_inplace_all_outcomes_preserves_live

end StackGlue.Poll
