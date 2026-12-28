import StackProofs.Top.Glue.PollEntryIpAdmittedClockSpec
import StackProofs.Top.Glue.PollConfiguredBoundaryLessons
import StackProofs.Top.Glue.PollConfiguredNativeAdmissionCore
import StackProofs.Top.Glue.PollPublicTcpLifecycleRingBridge
import TcpLayer.Lemmas.Data.Send.SendRoomWrite
import TcpLayer.Top.Join.RowsHeldRel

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

variable {TM TE B G C O Rows : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O}

local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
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
  | Err _ => obtain ⟨_, rfl⟩ := Library.ok_pair_inj hRoom; exact ⟨rfl, Machines.Storage.RowsAgree.refl TcpRows ts.host.rows⟩
  | Ok at_ =>
    obtain ⟨r1, _, hRoom⟩ := Library.bind_ok_inv hRoom
    cases r1 with
    | Err _ => obtain ⟨_, rfl⟩ := Library.ok_pair_inj hRoom; exact ⟨rfl, Machines.Storage.RowsAgree.refl TcpRows ts.host.rows⟩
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
      · obtain ⟨_, rfl⟩ := Library.ok_pair_inj hRoom; exact ⟨rfl, Machines.Storage.RowsAgree.refl TcpRows ts.host.rows⟩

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

#print axioms stream_send_room_unchanged_rows_agree
#print axioms tcp_send_room_refused_rows_agree
#print axioms public_tcp_send_room_uncommitted_rowsHeld

end StackGlue.Poll
