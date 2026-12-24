import StackProofs.Top.Accept.TellsTcpIoCore
import StackProofs.Top.Glue.PollTcpReadInPlaceCall
import StackProofs.Top.Glue.PollTcpRecvNone
import StackProofs.Top.Glue.PollTcpTableRanConsume
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_recv_slice

/-! # `TellsTcp`: `recv_slice` and `consume`

Arms of `TellsTcp` for `.tcpTaken` (`recv_slice`, both `Ok` and `Err`) and `.tcpConsume`
(`consume`: `Ok ()`, plus `Err .InvalidHandle`, `Err .InvalidState`, and `Err .InvalidCount`
when the requested count exceeds all unread octets).

NOT PROVED here: `.tcpConsume _ _ (.Err .InvalidCount)` where the unread octets wrap in the ring,
`first.len < count ≤ first.len + second.len`, which `overAll` leaves out.

Premises that are open facts:
* `owns`: the connection the program knows for the handle still has its row, numbered with its name and not
  released. No fact about a reached state says so yet, so an arm that takes it is not proved of a run.
* `unowned`: the row of a socket that opened no connection holds none that is not released.
* `hCalls`, `hSameBefore`: which host calls a `recv_slice` that answered `Ok` made. The record of the call must
  name them.

Arms of the clause, not the clause. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName TcpHostAnswer)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {m : PublicModel p} {n : Nat}
  {s : Settings} {g : Program} {r : Records}

/-- The `Ok` arm of `TellsTcp` for `tcpRecvSlice`: zero octets make no host call (`calls = []`),
and positive octets match one `ReceiveRead` host call taking those octets from `Tcp::readable`. -/
theorem tellsTcp_recvSlice_ok (reached : PublicReached p before m) (records : RecordsOf n m r)
    (base : BaseAsAsked s m) (program : ProgramOf codeOffsets s before g r)
    {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64) {out filled : Slice U8}
    {count : Usize} {next : p.TcpTable} {nm : TcpName} {first second : Slice U8}
    (hasNm : g.nm handle = some nm)
    (owns : TcpTop.RowOwnsName p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host nm)
    (runs : fictionet_layer_tcp.stream.Tcp.readable p.tcp.fictionet_layer_tcpmemoryMemoryInst
      before.sockets.tcp.host nm = ok (first, second))
    (ran : sockets.tcp_data.TcpSockets.recv_slice p.tcp before.sockets.tcp handle out = ok (.Ok count, next, filled))
    (r' : Records) (step : Step)
    (calls : List (TcpSettleCall × TcpSettleAnswer))
    (hCalls : (count = 0#usize → calls = []) ∧
      (0 < count.val →
        calls = [(.inl (.ReceiveRead nm count, tcpNoOctets), .inl (.Received count, first.val ++ second.val))]))
    (hSameBefore : count = 0#usize → r' = r) :
    TellsTcp codeOffsets s r' step (userCalls (tcpHostEvents calls)) g
      { g with shown := put g.shown handle ((g.shown handle).drop (filled.val.take count.val).length) }
      (.tcpTaken handle out.length (.Ok (filled.val.take count.val))) := by
  unfold sockets.tcp_data.TcpSockets.recv_slice at ran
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
        rw [hOp] at hasNm
        obtain ⟨rfl⟩ := Option.some.inj hasNm
        exact hSlotEq
    subst hNmRow
    obtain ⟨ready, hReady, ran⟩ := Library.bind_ok_inv ran
    have hReadInto : ∀ (hInto : sockets.tcp_data.TcpSockets.read_into p.tcp before.sockets.tcp nm.row out =
          ok (.Ok count, next, filled)),
        TellsTcp codeOffsets s r' step (userCalls (tcpHostEvents calls)) g
          { g with shown := put g.shown handle ((g.shown handle).drop (filled.val.take count.val).length) }
          (.tcpTaken handle out.length (.Ok (filled.val.take count.val))) := by
      intro hInto
      obtain ⟨said, _, hRecvAt, -, hOk⟩ := tcp_read_into_outcome hInto
      have hOut := TcpTop.read_recv_at_outcome_top (tcpRel_of_reached reached records base) owns hRecvAt
      cases said with
      | Err err =>
        unfold sockets.tcp_data.TcpSockets.read_into at hInto
        rw [hRecvAt, Std.bind_ok, Std.uncurry_apply_pair] at hInto
        obtain ⟨_, _, hInto⟩ := Library.bind_ok_inv hInto
        cases (Library.ok_pair_inj hInto).1
      | Ok pair =>
        obtain ⟨c0, owes⟩ := pair
        obtain rfl : c0 = count := core.result.Result.Ok.inj (hOk c0 owes rfl)
        rcases Nat.eq_zero_or_pos count.val with hZero | hPos
        · have hC0 : count = 0#usize := UScalar.eq_of_val_eq hZero
          subst hC0
          rw [hCalls.1 rfl, hSameBefore rfl]
          refine ⟨by simp, nm, hasNm, .inl (by simp), ⟨[], rfl, by simp⟩, ?_, rfl⟩
          intro _
          rcases Nat.eq_zero_or_pos out.length with hOut0 | hOutPos
          · exact .inl hOut0
          · obtain ⟨hNoRef, hEmpty⟩ := hOut.2.1 owes rfl hOutPos
            exact .inr (noneYet_of_read_refusal_none reached records base program hasNm runs (hEmpty first second runs) hNoRef)
        · obtain ⟨hLeOut, hBytes⟩ := hOut.2.2 count owes rfl hPos
          obtain ⟨hTaken, hLeAvail⟩ := hBytes first second runs
          have hPref : filled.val.take count.val <+: first.val ++ second.val := by
            rw [hTaken]; exact List.take_prefix _ _
          have hOctLen : (filled.val.take count.val).length = count.val := by
            rw [hTaken, List.length_take]; omega
          rw [hCalls.2 hPos, userCalls_single_inl]
          refine ⟨by rw [hOctLen]; exact hLeOut, nm, hasNm,
            agree_with_shown reached records base program hasNm owns runs hPref,
            ⟨[filled.val.take count.val], ?_, by simp⟩,
            fun hNil => absurd hNil (List.ne_nil_of_length_pos (by omega)), rfl⟩
          simp only [List.map_cons, List.map_nil, userCallOf, hTaken]
    cases ready with
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ran
      exact hReadInto ran
    | false =>
      simp only [Bool.not_false, ↓reduceIte] at ran
      obtain ⟨may, hMay, ran⟩ := Library.bind_ok_inv ran
      cases may with
      | true =>
        simp only [↓reduceIte] at ran
        obtain ⟨hOk, rest⟩ := Library.ok_pair_inj ran
        obtain rfl := core.result.Result.Ok.inj hOk
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj rest
        rw [hCalls.1 rfl, hSameBefore rfl]
        obtain ⟨hEmpty, going, hLog⟩ :=
          TcpTop.row_may_recv_none_yet (tcpRel_of_reached reached records base) owns hReady hMay
        have hNoneWaits := noneWaits_of_empty_readable reached records base owns runs (hEmpty first second runs)
        refine ⟨by simp, nm, hasNm, .inl (by simp), ⟨[], rfl, by simp⟩, ?_, rfl⟩
        intro _
        exact .inr ⟨shown_nil_of_noneWaits program hasNm hNoneWaits going, hNoneWaits, connectionNow_of_log hLog⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at ran
        rcases tcp_recv_none_cases ran with ⟨_, hErr, _, _⟩ | ⟨_, hInto⟩
        · cases hErr
        · exact hReadInto hInto

/-- The `Err` arm of `TellsTcp` for `tcpRecvSlice`. -/
theorem tellsTcp_recvSlice_refused (reached : PublicReached p before m) (records : RecordsOf n m r)
    (base : BaseAsAsked s m) (program : ProgramOf codeOffsets s before g r)
    {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64) {out filled : Slice U8}
    {e : sockets.tcp.RecvError} {next : p.TcpTable}
    (owns : ∀ nm, g.nm handle = some nm →
      TcpTop.RowOwnsName p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host nm)
    (unowned : g.nm handle = none →
      TcpTop.RowUnowned p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host (UScalar.cast .Usize handle.row))
    (ran : sockets.tcp_data.TcpSockets.recv_slice p.tcp before.sockets.tcp handle out = ok (.Err e, next, filled))
    (step : Step) :
    TellsTcp codeOffsets s r step [] g g (.tcpTaken handle out.length (.Err e)) := by
  refine ⟨fun _ hc => nomatch hc, rfl, ?_⟩
  unfold sockets.tcp_data.TcpSockets.recv_slice at ran
  obtain ⟨found, hRow, ran⟩ := Library.bind_ok_inv ran
  cases found with
  | Err _ =>
    obtain ⟨hErr, -⟩ := Library.ok_pair_inj ran
    obtain rfl := core.result.Result.Err.inj hErr
    exact .handle fun held => program.tcp_not_refused held hRow
  | Ok slot =>
    obtain ⟨entry, selected⟩ := TcpEntryAt.of_row_of hRow
    have hSock := program.tcp handle entry (tcpNamed_of_selected minted selected)
    have hSlotEq : UScalar.cast .Usize handle.row = slot :=
      UScalar.eq_of_val_eq ((handleRow_val handle.row).trans selected.row.symm)
    have hReadInto : ∀ (hInto : sockets.tcp_data.TcpSockets.read_into p.tcp before.sockets.tcp slot out =
          ok (.Err e, next, filled)), ReceiveRefused codeOffsets s r g handle none e := by
      intro hInto
      obtain ⟨said, host', hRecvAt, hHostEq, _⟩ := tcp_read_into_outcome hInto
      cases said with
      | Ok pair =>
        obtain ⟨c0, owes⟩ := pair
        unfold sockets.tcp_data.TcpSockets.read_into at hInto
        rw [hRecvAt, Std.bind_ok, Std.uncurry_apply_pair] at hInto
        cases owes <;> simp only [Bool.false_eq_true, ↓reduceIte] at hInto
        · cases (Library.ok_pair_inj hInto).1
        · obtain ⟨_, _, hInto⟩ := Library.bind_ok_inv hInto
          cases (Library.ok_pair_inj hInto).1
      | Err err =>
        have hMapped : sockets.tcp_data.recv_error err = ok e := by
          unfold sockets.tcp_data.TcpSockets.read_into at hInto
          rw [hRecvAt, Std.bind_ok, Std.uncurry_apply_pair] at hInto
          obtain ⟨re, hMap, hInto⟩ := Library.bind_ok_inv hInto
          obtain rfl := core.result.Result.Err.inj (Library.ok_pair_inj hInto).1
          exact hMap
        cases hNm : g.nm handle with
        | none =>
          have hUn : TcpTop.RowUnowned p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host slot := by
            rw [← hSlotEq]; exact unowned hNm
          have hErrEq := TcpTop.read_recv_at_unowned_err (tcpRel_of_reached reached records base) hUn hRecvAt
          rw [hErrEq] at hMapped
          unfold sockets.tcp_data.recv_error at hMapped
          obtain rfl := Library.ok_inj hMapped
          exact .never hNm
        | some nm =>
          have hNmRow : nm.row = slot := by
            rw [hSock.nm] at hNm
            cases hOp : entry.opened with
            | none => rw [hOp] at hNm; cases hNm
            | some gen =>
              rw [hOp] at hNm; obtain ⟨rfl⟩ := Option.some.inj hNm; exact hSlotEq
          subst hNmRow
          obtain ⟨hRef, hEmpty⟩ := (TcpTop.read_recv_at_outcome_top (tcpRel_of_reached reached records base)
            (owns nm hNm) hRecvAt).1 err rfl
          obtain ⟨first, second, hRuns⟩ := readable_ok reached records base nm
          exact receiveRefused_of_read_refusal reached records base hNm (owns nm hNm) hRuns
            (hEmpty first second hRuns) hRef hMapped none
    obtain ⟨ready, _, ran⟩ := Library.bind_ok_inv ran
    cases ready with
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ran
      exact hReadInto ran
    | false =>
      simp only [Bool.not_false, ↓reduceIte] at ran
      obtain ⟨may, _, ran⟩ := Library.bind_ok_inv ran
      cases may with
      | true =>
        simp only [↓reduceIte] at ran
        cases (Library.ok_pair_inj ran).1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at ran
        rcases tcp_recv_none_cases ran with ⟨hLis, hErr, _, _⟩ | ⟨_, hInto⟩
        · obtain rfl := core.result.Result.Err.inj hErr
          cases hNm : g.nm handle with
          | none => exact .never hNm
          | some nm =>
            have hNmRow : nm.row = slot := by
              rw [hSock.nm] at hNm
              cases hOp : entry.opened with
              | none => rw [hOp] at hNm; cases hNm
              | some gen =>
                rw [hOp] at hNm; obtain ⟨rfl⟩ := Option.some.inj hNm; exact hSlotEq
            subst hNmRow
            obtain ⟨first, second, hRuns⟩ := readable_ok reached records base nm
            exact receiveRefused_of_listen reached records base hNm (owns nm hNm) hRuns hLis none
        · exact hReadInto hInto

/-- The `Ok ()` arm of `TellsTcp` for `tcpConsume`, for the exact host calls named by
`tcpConsumeCalls`. -/
theorem tellsTcp_consume_ok (reached : PublicReached p before m) (records : RecordsOf n m r)
    (base : BaseAsAsked s m) (program : ProgramOf codeOffsets s before g r)
    {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64) {count : Usize}
    {next : p.TcpTable} {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (ran : sockets.tcp_data.TcpSockets.consume p.tcp before.sockets.tcp handle count = ok (.Ok (), next))
    (named : tcpConsumeCalls p.tcp before.sockets.tcp handle count = ok calls)
    (r' : Records) (step : Step) :
    TellsTcp codeOffsets s r' step (userCalls (tcpHostEvents calls)) g
      { g with shown := put g.shown handle ((g.shown handle).drop count.val) }
      (.tcpConsume handle count (.Ok ())) := by
  unfold sockets.tcp_data.TcpSockets.consume at ran
  unfold tcpConsumeCalls at named
  obtain ⟨found, hRow, ran⟩ := Library.bind_ok_inv ran
  rw [hRow, Std.bind_ok] at named
  cases found with
  | Err _ => cases (Library.ok_pair_inj ran).1
  | Ok slot =>
    obtain ⟨entry, selected⟩ := TcpEntryAt.of_row_of hRow
    obtain ⟨said, hName, ran⟩ := Library.bind_ok_inv ran
    rw [hName, Std.bind_ok] at named
    rcases recv_name_at_selected program minted selected hName with ⟨rfl, _⟩ | ⟨nm, rfl, -, hasNm⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at ran
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran named
      by_cases hZero : count = 0#usize
      · subst hZero
        simp only [↓reduceIte] at named
        obtain rfl := Library.ok_inj named
        exact ⟨nm, [], hasNm, rfl, .inl List.nil_prefix, ⟨[], rfl, rfl⟩, rfl⟩
      · rw [ite_eq_right hZero] at ran named
        obtain ⟨⟨first, second⟩, hRuns, ran⟩ := Library.bind_ok_inv ran
        rw [hRuns, Std.bind_ok] at named
        simp only [Std.uncurry_apply_pair] at ran
        by_cases hOver : count > Slice.len first
        · rw [ite_eq_left hOver] at ran; cases (Library.ok_pair_inj ran).1
        · rw [ite_eq_right hOver] at ran named
          have hPos : 0 < count.val := Nat.pos_of_ne_zero fun h0 => hZero (UScalar.eq_of_val_eq h0)
          have hLeFirst : count.val ≤ first.val.length := by
            have : ¬ (Slice.len first).val < count.val := hOver
            rw [Slice.len_val] at this; exact Nat.le_of_not_lt this
          have hFirstNe : first.val ≠ [] := List.ne_nil_of_length_pos (by omega)
          have owns := TcpTop.readable_nonempty_owns (tcpRel_of_reached reached records base) hRuns hFirstNe
          obtain ⟨marked, hMark, ran⟩ := Library.bind_ok_inv ran
          rw [hMark, Std.bind_ok] at named
          obtain ⟨⟨ans, host'⟩, hCall, ran⟩ := Library.bind_ok_inv ran
          rw [hCall, Std.bind_ok] at named
          obtain rfl := Library.ok_inj named
          have hHostSame : marked.host = before.sockets.tcp.host := tcp_mark_input_host hMark
          rw [hHostSame] at hCall
          have hAnsEq : ans = .Received count :=
            TcpTop.host_receive_answer_of_readable (tcpRel_of_reached reached records base) hRuns hPos hLeFirst hCall
          subst hAnsEq
          have hPref : (first.val ++ second.val).take count.val <+: first.val ++ second.val :=
            List.take_prefix _ _
          have hLen : ((first.val ++ second.val).take count.val).length = count.val := by
            rw [List.length_take, List.length_append]; omega
          refine ⟨nm, (first.val ++ second.val).take count.val, hasNm, hLen,
            agree_with_shown reached records base program hasNm owns hRuns hPref,
            ⟨[(first.val ++ second.val).take count.val], ?_, by simp⟩, rfl⟩
          rw [userCalls_single_inl]; rfl

/-- The `Err .InvalidHandle` arm of `TellsTcp` for `tcpConsume`. -/
theorem tellsTcp_consume_refused_handle (program : ProgramOf codeOffsets s before g r)
    {handle : sockets.TcpHandle} {count : Usize} {next : p.TcpTable}
    (ran : sockets.tcp_data.TcpSockets.consume p.tcp before.sockets.tcp handle count = ok (.Err .InvalidHandle, next))
    (step : Step) :
    TellsTcp codeOffsets s r step [] g g (.tcpConsume handle count (.Err .InvalidHandle)) := by
  refine ⟨fun _ hc => nomatch hc, rfl, ?_⟩
  unfold sockets.tcp_data.TcpSockets.consume at ran
  obtain ⟨found, hRow, ran⟩ := Library.bind_ok_inv ran
  cases found with
  | Err _ => exact .handle fun held => program.tcp_not_refused held hRow
  | Ok slot =>
    obtain ⟨said, hName, ran⟩ := Library.bind_ok_inv ran
    cases said with
    | Err e =>
      obtain rfl : e = .InvalidState := by
        unfold sockets.tcp_data.TcpSockets.recv_name at hName
        obtain ⟨found, _, hName⟩ := Library.bind_ok_inv hName
        cases found <;> cases Library.ok_inj hName
        rfl
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, Std.bind_ok] at ran
      cases (Library.ok_pair_inj ran).1
    | Ok nm =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
      by_cases hZero : count = 0#usize
      · rw [ite_eq_left hZero] at ran; cases (Library.ok_pair_inj ran).1
      · rw [ite_eq_right hZero] at ran
        obtain ⟨⟨first, second⟩, _, ran⟩ := Library.bind_ok_inv ran
        simp only [Std.uncurry_apply_pair] at ran
        split at ran
        · cases (Library.ok_pair_inj ran).1
        · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
          obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
          cases (Library.ok_pair_inj ran).1

/-- The `Err .InvalidState` arm of `TellsTcp` for `tcpConsume`. -/
theorem tellsTcp_consume_refused_never (program : ProgramOf codeOffsets s before g r)
    {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64) {count : Usize} {next : p.TcpTable}
    (ran : sockets.tcp_data.TcpSockets.consume p.tcp before.sockets.tcp handle count = ok (.Err .InvalidState, next))
    (step : Step) :
    TellsTcp codeOffsets s r step [] g g (.tcpConsume handle count (.Err .InvalidState)) := by
  refine ⟨fun _ hc => nomatch hc, rfl, ?_⟩
  unfold sockets.tcp_data.TcpSockets.consume at ran
  obtain ⟨found, hRow, ran⟩ := Library.bind_ok_inv ran
  cases found with
  | Err _ => cases (Library.ok_pair_inj ran).1
  | Ok slot =>
    obtain ⟨entry, selected⟩ := TcpEntryAt.of_row_of hRow
    obtain ⟨said, hName, ran⟩ := Library.bind_ok_inv ran
    rcases recv_name_at_selected program minted selected hName with ⟨rfl, hNone⟩ | ⟨nm, rfl, -, _⟩
    · exact .never hNone
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
      by_cases hZero : count = 0#usize
      · rw [ite_eq_left hZero] at ran; cases (Library.ok_pair_inj ran).1
      · rw [ite_eq_right hZero] at ran
        obtain ⟨⟨first, second⟩, _, ran⟩ := Library.bind_ok_inv ran
        simp only [Std.uncurry_apply_pair] at ran
        split at ran
        · cases (Library.ok_pair_inj ran).1
        · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
          obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
          cases (Library.ok_pair_inj ran).1

/-- The `Err .InvalidCount` arm of `TellsTcp` for `tcpConsume` when `count` exceeds the total
unread octets (both runs of `Tcp::readable`), excluding the ring-wraparound case where
`first.length < count ≤ first.length + second.length`. -/
theorem tellsTcp_consume_refused_over_unread (reached : PublicReached p before m)
    (records : RecordsOf n m r) (base : BaseAsAsked s m) (program : ProgramOf codeOffsets s before g r)
    {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64) {count : Usize} {next : p.TcpTable}
    (owns : ∀ nm, g.nm handle = some nm →
      TcpTop.RowOwnsName p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host nm)
    (overAll : ∀ nm first second, g.nm handle = some nm →
      fictionet_layer_tcp.stream.Tcp.readable p.tcp.fictionet_layer_tcpmemoryMemoryInst
        before.sockets.tcp.host nm = ok (first, second) →
      (first.val ++ second.val).length < count.val)
    (ran : sockets.tcp_data.TcpSockets.consume p.tcp before.sockets.tcp handle count = ok (.Err .InvalidCount, next))
    (step : Step) :
    TellsTcp codeOffsets s r step [] g g (.tcpConsume handle count (.Err .InvalidCount)) := by
  refine ⟨fun _ hc => nomatch hc, rfl, .count count rfl fun nm hasNm octets hLen => .inl fun may => ?_⟩
  obtain ⟨first, second, hRuns⟩ := readable_ok reached records base nm
  have hPref := readable_prefix_of_receivable reached records base (owns nm hasNm) hRuns may
  have hLe := hPref.length_le
  have hLt := overAll nm first second hasNm hRuns
  omega

#print axioms tellsTcp_recvSlice_ok
#print axioms tellsTcp_recvSlice_refused
#print axioms tellsTcp_consume_ok
#print axioms tellsTcp_consume_refused_handle
#print axioms tellsTcp_consume_refused_never
#print axioms tellsTcp_consume_refused_over_unread

end StackAccept
