import StackProofs.Top.Accept.TellsTcpIoCore
import StackProofs.Top.Glue.PollPublicTcpSplitSendRoom
import StackProofs.Top.Glue.PollTcpTableHostKept
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_send_slice
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_send_room

/-! # `TellsTcp`: `send_slice` and `send_room`

Arms of `TellsTcp` for `.tcpSend` (`send_slice`: `Ok`, `Err .InvalidHandle`, and `Err .InvalidState`
including sequence-position exhaustion via `PositionsUsed`) and `.tcpRoom` (`send_room`: `Ok`,
`Err .InvalidHandle`, `Err .WouldBlock`, and `Err .InvalidState` outside `SynSent`/`SynReceived`).

NOT PROVED here:
* `.tcpWritten` (`send_written`): waiting for the send-room readback work, left open with no premise.
* `.tcpRoom _ (.Err .InvalidState)` in `SynSent` or `SynReceived` (`row_may_send` returns `false`
  while `takesData` holds).

Arms of the clause, not the clause. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName TcpError)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {m m' : PublicModel p} {n : Nat}
  {s : Settings} {g : Program} {r r' : Records}

/-- The `Ok` arm of `TellsTcp` for `tcpSendSlice`: zero octets make no host call (`calls = []`),
and positive octets match one `SendWritten` host call carrying `data.val.take count.val`. -/
theorem tellsTcp_sendSlice_ok (reached : PublicReached p before m) (records : RecordsOf n m r)
    (base : BaseAsAsked s m) (program : ProgramOf codeOffsets s before g r)
    {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64) {data : Slice U8}
    {count : Usize} {next : p.TcpTable} {nm : TcpName}
    (hasNm : g.nm handle = some nm)
    (owns : TcpTop.RowOwnsName p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host nm)
    (ran : sockets.tcp_data.TcpSockets.send_slice p.tcp before.sockets.tcp handle data = ok (.Ok count, next))
    (reached' : PublicReached p (before.withTcp next) m') (records' : RecordsOf n m' r')
    (base' : BaseAsAsked s m')
    (calls : List (TcpSettleCall × TcpSettleAnswer))
    (hCalls : (count = 0#usize → calls = []) ∧
      (0 < count.val → ∃ payload : Slice U8, payload.val = data.val.take count.val ∧
        calls = [(.inl (.SendWritten nm count false, payload), .inl (.Taken, []))]))
    (step : Step) :
    TellsTcp codeOffsets s r' step (userCalls (tcpHostEvents calls)) g
      { g with room := put g.room handle [], gave := put g.gave handle (g.gave handle ++ data.val.take count.val) }
      (.tcpSend handle data.val (.Ok count)) := by
  unfold sockets.tcp_data.TcpSockets.send_slice at ran
  obtain ⟨found, hRow, ran⟩ := Library.bind_ok_inv ran
  cases found with
  | Err _ => cases (Library.ok_pair_inj ran).1
  | Ok slot =>
    obtain ⟨entry, selected⟩ := TcpEntryAt.of_row_of hRow
    have hSock := program.tcp handle entry (tcpNamed_of_selected minted selected)
    have hSlotEq : UScalar.cast .Usize handle.row = slot :=
      UScalar.eq_of_val_eq ((handleRow_val handle.row).trans selected.row.symm)
    have hNmRow : nm.row = slot := by
      rw [hSock.nm] at hasNm
      cases hOp : entry.opened with
      | none => rw [hOp] at hasNm; cases hasNm
      | some gen =>
        rw [hOp] at hasNm; obtain ⟨rfl⟩ := Option.some.inj hasNm; exact hSlotEq
    subst hNmRow
    obtain ⟨ts1, hDrop, ran⟩ := Library.bind_ok_inv ran
    have hHost1 : ts1.host = before.sockets.tcp.host := by
      split at hDrop
      · exact tcp_drop_room_host hDrop
      · cases Library.ok_inj hDrop; rfl
    obtain ⟨⟨said, host'⟩, hWrite, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    rw [hHost1] at hWrite
    cases said with
    | Err _ => cases (Library.ok_pair_inj ran).1
    | Ok c0 =>
      dsimp only at ran
      have hC0 : c0 = count ∧ next.host = host' := by
        split at ran
        · obtain ⟨ts2, hMark, ran⟩ := Library.bind_ok_inv ran
          obtain ⟨hOk, rfl⟩ := Library.ok_pair_inj ran
          exact ⟨core.result.Result.Ok.inj hOk, by simpa using tcp_mark_input_host hMark⟩
        · obtain ⟨hOk, rfl⟩ := Library.ok_pair_inj ran
          exact ⟨core.result.Result.Ok.inj hOk, rfl⟩
      obtain ⟨rfl, hNextHost⟩ := hC0
      have rel := tcpRel_of_reached reached records base
      have rel' : TcpTop.TcpRel p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer s.tcp s.tcpKey
          s.cookieKey s.mtu (tcpAtMtu host' s.mtu) r'.tcpLog r'.tcpEvents := by
        rw [← hNextHost]; exact tcpRel_of_reached reached' records' base'
      have hWrite' : fictionet_layer_tcp.stream.Tcp.write_send_at p.tcp.fictionet_layer_tcpmemoryMemoryInst
          (tcpAtMtu before.sockets.tcp.host s.mtu) nm.row data = ok (.Ok count, tcpAtMtu host' s.mtu) := by
        simpa [tcpAtMtu] using congrArg (Result.map fun x => (x.1, tcpAtMtu x.2 s.mtu)) hWrite
      obtain ⟨hLe, hOpenAll, hFull⟩ := TcpTop.write_send_at_ok_log rel owns hWrite'
      refine ⟨g_over_none_of_not_ended program hasNm hOpenAll, hLe, rfl, ?_, nm, hasNm, ?_⟩
      · by_cases hAll : count.val = data.length
        · exact .inl hAll
        · right
          exact ⟨nm, hasNm, connectionNow_of_log (hFull rel' (by omega))⟩
      · rcases Nat.eq_zero_or_pos count.val with hZero | hPos
        · have hC0 : count = 0#usize := UScalar.eq_of_val_eq hZero
          subst hC0
          rw [hCalls.1 rfl]
          exact ⟨[], rfl, by simp⟩
        · obtain ⟨payload, hPay, hEq⟩ := hCalls.2 hPos
          rw [hEq, userCalls_single_inl]
          exact ⟨[data.val.take count.val], by simp [userCallOf, hPay], by simp⟩

/-- The `Err .InvalidHandle` arm of `TellsTcp` for `tcpSendSlice`. -/
theorem tellsTcp_sendSlice_refused_handle (program : ProgramOf codeOffsets s before g r)
    {handle : sockets.TcpHandle} {data : Slice U8} {next : p.TcpTable}
    (ran : sockets.tcp_data.TcpSockets.send_slice p.tcp before.sockets.tcp handle data =
      ok (.Err .InvalidHandle, next))
    (step : Step) :
    TellsTcp codeOffsets s r step [] g { g with room := put g.room handle [] }
      (.tcpSend handle data.val (.Err .InvalidHandle)) := by
  refine ⟨fun _ hc => nomatch hc, rfl, ?_⟩
  unfold sockets.tcp_data.TcpSockets.send_slice at ran
  obtain ⟨found, hRow, ran⟩ := Library.bind_ok_inv ran
  cases found with
  | Err _ => exact .handle fun held => program.tcp_not_refused held hRow
  | Ok _ =>
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨⟨said, _⟩, _, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    cases said with
    | Err _ => cases (Library.ok_pair_inj ran).1
    | Ok _ =>
      dsimp only at ran
      split at ran
      · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran; cases (Library.ok_pair_inj ran).1
      · cases (Library.ok_pair_inj ran).1

/-- The `Err .InvalidState` arm of `TellsTcp` for `tcpSendSlice`: covers both connections that take
no data (`SendRefused.state`) and connections at the sequence-position limit
(`SendRefused.positions`). -/
theorem tellsTcp_sendSlice_refused_state (reached : PublicReached p before m)
    (records : RecordsOf n m r) (base : BaseAsAsked s m) (program : ProgramOf codeOffsets s before g r)
    {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64) {data : Slice U8} {next : p.TcpTable}
    (owns : ∀ nm, g.nm handle = some nm →
      TcpTop.RowOwnsName p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host nm)
    (sized : ∀ nm, g.nm handle = some nm →
      TcpTop.RowSendSized p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host nm.row s.tcp.send_bytes)
    (ran : sockets.tcp_data.TcpSockets.send_slice p.tcp before.sockets.tcp handle data =
      ok (.Err .InvalidState, next))
    (step : Step) :
    TellsTcp codeOffsets s r step [] g { g with room := put g.room handle [] }
      (.tcpSend handle data.val (.Err .InvalidState)) := by
  refine ⟨fun _ hc => nomatch hc, rfl, ?_⟩
  cases hNm : g.nm handle with
  | none =>
    exact .state fun nm hasNm => by rw [hNm] at hasNm; cases hasNm
  | some nm =>
    unfold sockets.tcp_data.TcpSockets.send_slice at ran
    obtain ⟨found, hRow, ran⟩ := Library.bind_ok_inv ran
    cases found with
    | Err _ => cases (Library.ok_pair_inj ran).1
    | Ok slot =>
      obtain ⟨entry, selected⟩ := TcpEntryAt.of_row_of hRow
      have hSock := program.tcp handle entry (tcpNamed_of_selected minted selected)
      have hSlotEq : UScalar.cast .Usize handle.row = slot :=
        UScalar.eq_of_val_eq ((handleRow_val handle.row).trans selected.row.symm)
      have hNmRow : nm.row = slot := by
        rw [hSock.nm] at hNm
        cases hOp : entry.opened with
        | none => rw [hOp] at hNm; cases hNm
        | some gen =>
          rw [hOp] at hNm; obtain ⟨rfl⟩ := Option.some.inj hNm; exact hSlotEq
      subst hNmRow
      obtain ⟨ts1, hDrop, ran⟩ := Library.bind_ok_inv ran
      have hHost1 : ts1.host = before.sockets.tcp.host := by
        split at hDrop
        · exact tcp_drop_room_host hDrop
        · cases Library.ok_inj hDrop; rfl
      obtain ⟨⟨said, host'⟩, hWrite, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair] at ran
      rw [hHost1] at hWrite
      cases said with
      | Ok _ =>
        dsimp only at ran
        split at ran
        · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran; cases (Library.ok_pair_inj ran).1
        · cases (Library.ok_pair_inj ran).1
      | Err err =>
        have hWrite' : fictionet_layer_tcp.stream.Tcp.write_send_at p.tcp.fictionet_layer_tcpmemoryMemoryInst
            (tcpAtMtu before.sockets.tcp.host s.mtu) nm.row data = ok (.Err err, tcpAtMtu host' s.mtu) := by
          simpa [tcpAtMtu] using congrArg (Result.map fun x => (x.1, tcpAtMtu x.2 s.mtu)) hWrite
        rcases TcpTop.write_send_at_err_refused (tcpRel_of_reached reached records base)
            (owns nm hNm) (sized nm hNm) hWrite' with hNoData | hPositions
        · refine .state fun nm' hasNm' => ?_
          rw [hNm] at hasNm'
          obtain rfl := Option.some.inj hasNm'
          exact connectionNow_of_log hNoData
        · exact .positions ⟨nm, hNm, connectionNow_of_log hPositions⟩

/-- The `Ok` arm of `TellsTcp` for `tcpSendRoom`. -/
theorem tellsTcp_sendRoom_ok (reached : PublicReached p before m) (records : RecordsOf n m r)
    (base : BaseAsAsked s m) (program : ProgramOf codeOffsets s before g r)
    {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64) {lent written : Slice U8}
    {back : core.result.Result (Slice U8) sockets.tcp.SendError → p.TcpTable}
    (owns : ∀ nm, g.nm handle = some nm →
      TcpTop.RowOwnsName p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host nm)
    (ran : sockets.tcp_data.TcpSockets.send_room p.tcp before.sockets.tcp handle = ok (.Ok lent, back))
    (sameLen : written.length = lent.length) (step : Step) :
    TellsTcp codeOffsets s r step [] g { g with room := put g.room handle written.val }
      (.tcpRoom handle (.Ok written.val)) := by
  have call := TcpSendRoomCall.of_run p.storage.tcpEntries ran
  cases call with
  | room selected names state _ pos _ _ =>
    have hSock := program.tcp handle _ (tcpNamed_of_selected minted selected)
    have hSlotEq : UScalar.cast .Usize handle.row = _ :=
      UScalar.eq_of_val_eq ((handleRow_val handle.row).trans selected.row.symm)
    have hasNm : g.nm handle = some _ := by
      rw [hSock.nm, names.opened, hSlotEq]
      cases names.connection; cases names.row; rfl
    have hOwns := owns _ hasNm
    have hMay : fictionet_layer_tcp.stream.Tcp.row_may_send p.tcp.fictionet_layer_tcpmemoryMemoryInst
        (tcpAtMtu before.sockets.tcp.host s.mtu) _ = ok true := by
      rw [names.row]; exact state
    obtain ⟨hTakes, hOpenAll⟩ := TcpTop.row_may_send_takes_data (tcpRel_of_reached reached records base) hOwns hMay
    have hWrittenNe : written.val ≠ [] := List.ne_nil_of_length_pos (by change 0 < written.length; omega)
    exact ⟨rfl, g_over_none_of_not_ended program hasNm hOpenAll, hWrittenNe,
      ⟨_, hasNm, connectionNow_of_log hTakes⟩, rfl⟩

/-- The `Err .InvalidHandle` arm of `TellsTcp` for `tcpSendRoom`. -/
theorem tellsTcp_sendRoom_refused_handle (program : ProgramOf codeOffsets s before g r)
    {handle : sockets.TcpHandle}
    {back : core.result.Result (Slice U8) sockets.tcp.SendError → p.TcpTable}
    (ran : sockets.tcp_data.TcpSockets.send_room p.tcp before.sockets.tcp handle =
      ok (.Err .InvalidHandle, back))
    (step : Step) :
    TellsTcp codeOffsets s r step [] g { g with room := put g.room handle [] }
      (.tcpRoom handle (.Err .InvalidHandle)) := by
  have call := TcpSendRoomCall.of_run p.storage.tcpEntries ran
  cases call with
  | invalidHandle hRow =>
    exact ⟨rfl, rfl, .handle fun held => program.tcp_not_refused held hRow⟩

/-- The `Err .WouldBlock` arm of `TellsTcp` for `tcpSendRoom`. -/
theorem tellsTcp_sendRoom_refused_full (reached : PublicReached p before m)
    (records : RecordsOf n m r) (base : BaseAsAsked s m) (program : ProgramOf codeOffsets s before g r)
    {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64)
    {back : core.result.Result (Slice U8) sockets.tcp.SendError → p.TcpTable}
    (owns : ∀ nm, g.nm handle = some nm →
      TcpTop.RowOwnsName p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host nm)
    (ran : sockets.tcp_data.TcpSockets.send_room p.tcp before.sockets.tcp handle =
      ok (.Err .WouldBlock, back))
    (step : Step) :
    TellsTcp codeOffsets s r step [] g { g with room := put g.room handle [] }
      (.tcpRoom handle (.Err .WouldBlock)) := by
  have call := TcpSendRoomCall.of_run p.storage.tcpEntries ran
  cases call with
  | full selected names state lent empty =>
    have hSock := program.tcp handle _ (tcpNamed_of_selected minted selected)
    have hSlotEq : UScalar.cast .Usize handle.row = _ :=
      UScalar.eq_of_val_eq ((handleRow_val handle.row).trans selected.row.symm)
    have hasNm : g.nm handle = some _ := by
      rw [hSock.nm, names.opened, hSlotEq]
      cases names.connection; cases names.row; rfl
    have hOwns := owns _ hasNm
    have hMay : fictionet_layer_tcp.stream.Tcp.row_may_send p.tcp.fictionet_layer_tcpmemoryMemoryInst
        (tcpAtMtu before.sockets.tcp.host s.mtu) _ = ok true := by
      rw [names.row]; exact state
    have hEmpty : _ = none ∨ ∃ a b, _ = some (a, b) ∧ a.length = 0 := by
      cases hR : _ with
      | none => exact .inl rfl
      | some pair => exact .inr ⟨pair.1, pair.2, rfl, empty pair.1 pair.2 hR⟩
    have hLent : fictionet_layer_tcp.stream.Tcp.send_room p.tcp.fictionet_layer_tcpmemoryMemoryInst
        (tcpAtMtu before.sockets.tcp.host s.mtu) _ =
        ok (_, fun o => tcpAtMtu (_ o) s.mtu) := by
      simpa [tcpAtMtu] using congrArg (Result.map fun x => (x.1, fun o => tcpAtMtu (x.2 o) s.mtu)) lent
    exact ⟨rfl, rfl, .full ⟨_, hasNm, connectionNow_of_log (TcpTop.send_room_full_log
      (tcpRel_of_reached reached records base) hOwns hMay hLent hEmpty)⟩ rfl⟩

/-- The `Err .InvalidState` arm of `TellsTcp` for `tcpSendRoom` outside `SynSent`/`SynReceived`. -/
theorem tellsTcp_sendRoom_refused_state (reached : PublicReached p before m)
    (records : RecordsOf n m r) (base : BaseAsAsked s m) (program : ProgramOf codeOffsets s before g r)
    {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64)
    {back : core.result.Result (Slice U8) sockets.tcp.SendError → p.TcpTable}
    (owns : ∀ nm, g.nm handle = some nm →
      TcpTop.RowOwnsName p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host nm)
    (notOpening : ∀ nm, g.nm handle = some nm →
      fictionet_layer_tcp.stream.Tcp.row_state p.tcp.fictionet_layer_tcpmemoryMemoryInst
        before.sockets.tcp.host nm.row ≠ ok (some .SynSent) ∧
      fictionet_layer_tcp.stream.Tcp.row_state p.tcp.fictionet_layer_tcpmemoryMemoryInst
        before.sockets.tcp.host nm.row ≠ ok (some .SynReceived))
    (ran : sockets.tcp_data.TcpSockets.send_room p.tcp before.sockets.tcp handle =
      ok (.Err .InvalidState, back))
    (step : Step) :
    TellsTcp codeOffsets s r step [] g { g with room := put g.room handle [] }
      (.tcpRoom handle (.Err .InvalidState)) := by
  refine ⟨rfl, rfl, .state fun nm hasNm => ?_⟩
  have call := TcpSendRoomCall.of_run p.storage.tcpEntries ran
  cases call with
  | noConnection selected hSendName =>
    have hSock := program.tcp handle _ (tcpNamed_of_selected minted selected)
    have hSlotEq : UScalar.cast .Usize handle.row = _ :=
      UScalar.eq_of_val_eq ((handleRow_val handle.row).trans selected.row.symm)
    obtain ⟨entries, hRead, hAt⟩ := selected.read
    unfold sockets.tcp_calls.TcpSockets.send_name sockets.tcp.TcpSockets.name_at at hSendName
    simp only [hRead, Std.bind_ok, core.slice.Slice.get, hAt] at hSendName
    cases hOp : _.opened with
    | none => rw [hSock.nm, hOp] at hasNm; cases hasNm
    | some gen =>
      rw [hSock.nm, hOp, hSlotEq] at hasNm
      obtain ⟨rfl⟩ := Option.some.inj hasNm
      simp only [hOp, Std.bind_ok] at hSendName
      obtain ⟨st, hSt, hSendName⟩ := Library.bind_ok_inv hSendName
      cases st with
      | some _ => simp at hSendName
      | none =>
        have hClosed := TcpTop.status_none_closed_log (tcpRel_of_reached reached records base)
          (owns _ hasNm) hSt
        obtain ⟨cs, c, clog, inNames, reads, now, first, endedTrue⟩ := hClosed
        exact connectionNow_of_log ⟨cs, c, clog, inNames, reads, now, first,
          fun hTakes => by rw [endedTrue] at hTakes; cases hTakes.2.1⟩
  | notSending selected names state =>
    have hSock := program.tcp handle _ (tcpNamed_of_selected minted selected)
    have hSlotEq : UScalar.cast .Usize handle.row = _ :=
      UScalar.eq_of_val_eq ((handleRow_val handle.row).trans selected.row.symm)
    have hNmEq : nm = _ := by
      rw [hSock.nm, names.opened, hSlotEq] at hasNm
      obtain ⟨rfl⟩ := Option.some.inj hasNm
      cases names.connection; cases names.row; rfl
    subst hNmEq
    have hNotMay : fictionet_layer_tcp.stream.Tcp.row_may_send p.tcp.fictionet_layer_tcpmemoryMemoryInst
        (tcpAtMtu before.sockets.tcp.host s.mtu) _ = ok false := by
      rw [names.row]; exact state
    exact connectionNow_of_log (TcpTop.row_may_send_false_takes_no_data
      (tcpRel_of_reached reached records base) (owns _ hasNm) hNotMay (notOpening _ hasNm))

#print axioms tellsTcp_sendSlice_ok
#print axioms tellsTcp_sendSlice_refused_handle
#print axioms tellsTcp_sendSlice_refused_state
#print axioms tellsTcp_sendRoom_ok
#print axioms tellsTcp_sendRoom_refused_handle
#print axioms tellsTcp_sendRoom_refused_full
#print axioms tellsTcp_sendRoom_refused_state

end StackAccept
