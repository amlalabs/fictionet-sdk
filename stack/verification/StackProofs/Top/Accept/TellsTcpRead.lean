import StackProofs.Top.Accept.TellsTcpIoCore
import StackProofs.Top.Glue.PollCopyRuns
import StackProofs.Top.Glue.PollTcpRecvNone

/-! # `TellsTcp`: `readable`, `peek` and `peek_slice`

All six arms (`Ok` and `Err`) of `TellsTcp` for `.tcpShown`: `tcpReadable`, `tcpPeek` and
`tcpPeekSlice`. Each call is layer-free (`calls = []`).

Premise that is an open fact, in every arm but `tellsTcp_readable_ok`:
* `owns`: the connection the program knows for the handle still has its row, numbered with its name and not
  released. No fact about a reached state says so yet, so an arm that takes it is not proved of a run.

Arms of the clause, not the clause. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {m : PublicModel p} {n : Nat}
  {s : Settings} {g : Program} {r : Records}

/-- Unwrap `recv_empty` returning `Err e` on an owned empty row into `ReceiveRefused`. -/
private theorem recv_empty_err_refused (reached : PublicReached p before m) (records : RecordsOf n m r)
    (base : BaseAsAsked s m) {handle : sockets.TcpHandle} {nm : TcpName}
    (hasNm : g.nm handle = some nm)
    (owns : TcpTop.RowOwnsName p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host nm)
    {first second : Slice U8}
    (runs : fictionet_layer_tcp.stream.Tcp.readable p.tcp.fictionet_layer_tcpmemoryMemoryInst
      before.sockets.tcp.host nm = ok (first, second))
    (empty : first.val = [] ∧ second.val = [])
    {e : sockets.tcp.RecvError}
    (ran : sockets.tcp_data.TcpSockets.recv_empty p.tcp before.sockets.tcp nm = ok (.Err e)) :
    ReceiveRefused codeOffsets s r g handle none e := by
  unfold sockets.tcp_data.TcpSockets.recv_empty at ran
  obtain ⟨listens, hLis, ran⟩ := Library.bind_ok_inv ran
  cases listens with
  | true =>
    simp only [↓reduceIte] at ran
    obtain rfl := core.result.Result.Err.inj (Library.ok_inj ran)
    exact receiveRefused_of_listen reached records base hasNm owns runs hLis none
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at ran
    obtain ⟨refusal, hRef, ran⟩ := Library.bind_ok_inv ran
    cases refusal with
    | none => cases Library.ok_inj ran
    | some err =>
      dsimp only at ran
      obtain ⟨re, hMap, ran⟩ := Library.bind_ok_inv ran
      obtain rfl := core.result.Result.Err.inj (Library.ok_inj ran)
      exact receiveRefused_of_read_refusal reached records base hasNm owns runs empty hRef hMap none

/-- Unwrap `recv_empty` returning `Ok ()` on an empty row into `NoneYet`. -/
private theorem recv_empty_ok_noneYet (reached : PublicReached p before m) (records : RecordsOf n m r)
    (base : BaseAsAsked s m) (program : ProgramOf codeOffsets s before g r)
    {handle : sockets.TcpHandle} {nm : TcpName} (hasNm : g.nm handle = some nm)
    {first second : Slice U8}
    (runs : fictionet_layer_tcp.stream.Tcp.readable p.tcp.fictionet_layer_tcpmemoryMemoryInst
      before.sockets.tcp.host nm = ok (first, second))
    (empty : first.val = [] ∧ second.val = [])
    (ran : sockets.tcp_data.TcpSockets.recv_empty p.tcp before.sockets.tcp nm = ok (.Ok ())) :
    NoneYet codeOffsets s r g handle nm := by
  unfold sockets.tcp_data.TcpSockets.recv_empty at ran
  obtain ⟨listens, _, ran⟩ := Library.bind_ok_inv ran
  cases listens with
  | true => cases Library.ok_inj ran
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at ran
    obtain ⟨refusal, hRef, ran⟩ := Library.bind_ok_inv ran
    cases refusal with
    | none => exact noneYet_of_read_refusal_none reached records base program hasNm runs empty hRef
    | some _ =>
      dsimp only at ran
      obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      cases Library.ok_inj ran

/-- When `Tcp::readable` returns an empty first run, its second run is also empty. -/
private theorem readable_second_nil_of_first_nil (reached : PublicReached p before m)
    (records : RecordsOf n m r) (base : BaseAsAsked s m) {nm : TcpName}
    {first second : Slice U8}
    (runs : fictionet_layer_tcp.stream.Tcp.readable p.tcp.fictionet_layer_tcpmemoryMemoryInst
      before.sockets.tcp.host nm = ok (first, second))
    (empty : first.val = []) : second.val = [] :=
  TcpTop.readable_second_nil_of_first_nil (tcpRel_of_reached reached records base) runs empty

/-- The `Ok` arm of `TellsTcp` for `tcpReadable`. -/
theorem tellsTcp_readable_ok (reached : PublicReached p before m) (records : RecordsOf n m r)
    (base : BaseAsAsked s m) (program : ProgramOf codeOffsets s before g r)
    {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64) {lent : Slice U8}
    (ran : sockets.tcp_data.TcpSockets.readable p.tcp before.sockets.tcp handle = ok (.Ok lent))
    (step : Step) :
    TellsTcp codeOffsets s r step [] g
      { g with shown := put g.shown handle (if lent.val.length ≤ (g.shown handle).length then g.shown handle else lent.val) }
      (.tcpShown handle Usize.max (.Ok lent.val)) := by
  unfold sockets.tcp_data.TcpSockets.readable at ran
  obtain ⟨found, hRow, ran⟩ := Library.bind_ok_inv ran
  cases found with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at ran
  | Ok slot =>
    obtain ⟨entry, selected⟩ := TcpEntryAt.of_row_of hRow
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
    obtain ⟨said, hName, ran⟩ := Library.bind_ok_inv ran
    rcases recv_name_at_selected program minted selected hName with ⟨rfl, _⟩ | ⟨nm, rfl, -, hasNm⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at ran
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
      obtain ⟨⟨first, second⟩, hRuns, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair, core.slice.Slice.is_empty, Std.bind_ok] at ran
      by_cases hEmpty : decide (first.length = 0) = true
      · rw [ite_eq_left hEmpty] at ran
        obtain ⟨res, _, ran⟩ := Library.bind_ok_inv ran
        cases res <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at ran
      · rw [ite_eq_right hEmpty] at ran
        obtain rfl := core.result.Result.Ok.inj (Library.ok_inj ran)
        have hNe : first.val ≠ [] := fun h0 => hEmpty (by simp [Slice.length, h0])
        have owns := TcpTop.readable_nonempty_owns (tcpRel_of_reached reached records base) hRuns hNe
        have pref : first.val <+: first.val ++ second.val := List.prefix_append _ _
        refine ⟨rfl, first.property, nm, hasNm, agree_with_shown reached records base program hasNm owns hRuns pref, ?_, rfl⟩
        rw [ite_eq_right hNe]
        exact receivable_of_readable reached records base hRuns pref hNe

/-- The `Err` arm of `TellsTcp` for `tcpReadable`. -/
theorem tellsTcp_readable_refused (reached : PublicReached p before m) (records : RecordsOf n m r)
    (base : BaseAsAsked s m) (program : ProgramOf codeOffsets s before g r)
    {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64) {e : sockets.tcp.RecvError}
    (owns : ∀ nm, g.nm handle = some nm →
      TcpTop.RowOwnsName p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host nm)
    (ran : sockets.tcp_data.TcpSockets.readable p.tcp before.sockets.tcp handle = ok (.Err e))
    (step : Step) :
    TellsTcp codeOffsets s r step [] g g (.tcpShown handle Usize.max (.Err e)) := by
  refine ⟨fun _ hc => nomatch hc, rfl, ?_⟩
  unfold sockets.tcp_data.TcpSockets.readable at ran
  obtain ⟨found, hRow, ran⟩ := Library.bind_ok_inv ran
  cases found with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, Std.bind_ok] at ran
    obtain rfl := core.result.Result.Err.inj (Library.ok_inj ran)
    exact .handle fun held => program.tcp_not_refused held hRow
  | Ok slot =>
    obtain ⟨entry, selected⟩ := TcpEntryAt.of_row_of hRow
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
    obtain ⟨said, hName, ran⟩ := Library.bind_ok_inv ran
    rcases recv_name_at_selected program minted selected hName with ⟨rfl, hNone⟩ | ⟨nm, rfl, -, hasNm⟩
    · simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, Std.bind_ok] at ran
      obtain rfl := core.result.Result.Err.inj (Library.ok_inj ran)
      exact .never hNone
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
      obtain ⟨⟨first, second⟩, hRuns, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair, core.slice.Slice.is_empty, Std.bind_ok] at ran
      by_cases hEmpty : decide (first.length = 0) = true
      · rw [ite_eq_left hEmpty] at ran
        have hFirstNil : first.val = [] := List.eq_nil_of_length_eq_zero (of_decide_eq_true hEmpty)
        have hSecNil := readable_second_nil_of_first_nil reached records base hRuns hFirstNil
        obtain ⟨res, hEmp, ran⟩ := Library.bind_ok_inv ran
        cases res with
        | Err err =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, Std.bind_ok] at ran
          obtain rfl := core.result.Result.Err.inj (Library.ok_inj ran)
          exact recv_empty_err_refused reached records base hasNm (owns nm hasNm) hRuns ⟨hFirstNil, hSecNil⟩ hEmp
        | Ok _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
          obtain rfl := core.result.Result.Err.inj (Library.ok_inj ran)
          exact .none_ nm hasNm (recv_empty_ok_noneYet reached records base program hasNm hRuns ⟨hFirstNil, hSecNil⟩ hEmp)
      · rw [ite_eq_right hEmpty] at ran
        cases Library.ok_inj ran

/-- The `Ok` arm of `TellsTcp` for `tcpPeek`. -/
theorem tellsTcp_peek_ok (reached : PublicReached p before m) (records : RecordsOf n m r)
    (base : BaseAsAsked s m) (program : ProgramOf codeOffsets s before g r)
    {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64) {most : Usize} {lent : Slice U8}
    (owns : ∀ nm, g.nm handle = some nm →
      TcpTop.RowOwnsName p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host nm)
    (ran : sockets.tcp_data.TcpSockets.peek p.tcp before.sockets.tcp handle most = ok (.Ok lent))
    (step : Step) :
    TellsTcp codeOffsets s r step [] g
      { g with shown := put g.shown handle (if lent.val.length ≤ (g.shown handle).length then g.shown handle else lent.val) }
      (.tcpShown handle most.val (.Ok lent.val)) := by
  unfold sockets.tcp_data.TcpSockets.peek at ran
  obtain ⟨found, hRow, ran⟩ := Library.bind_ok_inv ran
  cases found with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at ran
  | Ok slot =>
    obtain ⟨entry, selected⟩ := TcpEntryAt.of_row_of hRow
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
    obtain ⟨said, hName, ran⟩ := Library.bind_ok_inv ran
    rcases recv_name_at_selected program minted selected hName with ⟨rfl, _⟩ | ⟨nm, rfl, -, hasNm⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at ran
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
      obtain ⟨⟨first, second⟩, hRuns, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair, core.slice.Slice.is_empty, Std.bind_ok] at ran
      by_cases hEmpty : decide (first.length = 0) = true
      · rw [ite_eq_left hEmpty] at ran
        have hFirstNil : first.val = [] := List.eq_nil_of_length_eq_zero (of_decide_eq_true hEmpty)
        have hSecNil := readable_second_nil_of_first_nil reached records base hRuns hFirstNil
        obtain ⟨res, hEmp, ran⟩ := Library.bind_ok_inv ran
        cases res with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at ran
        | Ok _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
          obtain rfl := core.result.Result.Ok.inj (Library.ok_inj ran)
          refine ⟨rfl, by simp [hFirstNil], nm, hasNm, .inl (by simp [hFirstNil]), ?_, rfl⟩
          rw [ite_eq_left hFirstNil]
          exact .inr (recv_empty_ok_noneYet reached records base program hasNm hRuns ⟨hFirstNil, hSecNil⟩ hEmp)
      · rw [ite_eq_right hEmpty] at ran
        have hNe : first.val ≠ [] := fun h0 => hEmpty (by simp [Slice.length, h0])
        have hOwns := owns nm hasNm
        by_cases hLt : most < Slice.len first
        · rw [ite_eq_left hLt] at ran
          have hLe : most.val ≤ first.length := by
            have : most.val < (Slice.len first).val := hLt
            rw [Slice.len_val] at this; omega
          obtain ⟨part, hCut, hPartVal⟩ := Library.ok_of_spec
            (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
              ({ «end» := most } : core.ops.range.RangeTo Usize) first hLe)
          rw [Slice.index_SliceIndexRangeToUsizeSliceInst, hCut, Std.bind_ok] at ran
          obtain rfl := core.result.Result.Ok.inj (Library.ok_inj ran)
          have hPref : part.val <+: first.val ++ second.val := by
            rw [hPartVal]; exact (List.take_prefix _ _).trans (List.prefix_append _ _)
          have hLen : part.val.length = most.val := by rw [hPartVal, List.length_take]; omega
          refine ⟨rfl, by omega, nm, hasNm, agree_with_shown reached records base program hasNm hOwns hRuns hPref, ?_, rfl⟩
          by_cases hPart0 : part.val = []
          · rw [ite_eq_left hPart0]; left; rw [← hLen, hPart0]; rfl
          · rw [ite_eq_right hPart0]; exact receivable_of_readable reached records base hRuns hPref hPart0
        · rw [ite_eq_right hLt] at ran
          obtain rfl := core.result.Result.Ok.inj (Library.ok_inj ran)
          have hLe : first.val.length ≤ most.val := by
            have : ¬ most.val < (Slice.len first).val := hLt
            rw [Slice.len_val] at this; exact Nat.le_of_not_lt this
          have hPref : first.val <+: first.val ++ second.val := List.prefix_append _ _
          refine ⟨rfl, hLe, nm, hasNm, agree_with_shown reached records base program hasNm hOwns hRuns hPref, ?_, rfl⟩
          rw [ite_eq_right hNe]
          exact receivable_of_readable reached records base hRuns hPref hNe

/-- The `Err` arm of `TellsTcp` for `tcpPeek`. -/
theorem tellsTcp_peek_refused (reached : PublicReached p before m) (records : RecordsOf n m r)
    (base : BaseAsAsked s m) (program : ProgramOf codeOffsets s before g r)
    {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64) {most : Usize} {e : sockets.tcp.RecvError}
    (owns : ∀ nm, g.nm handle = some nm →
      TcpTop.RowOwnsName p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host nm)
    (ran : sockets.tcp_data.TcpSockets.peek p.tcp before.sockets.tcp handle most = ok (.Err e))
    (step : Step) :
    TellsTcp codeOffsets s r step [] g g (.tcpShown handle most.val (.Err e)) := by
  refine ⟨fun _ hc => nomatch hc, rfl, ?_⟩
  unfold sockets.tcp_data.TcpSockets.peek at ran
  obtain ⟨found, hRow, ran⟩ := Library.bind_ok_inv ran
  cases found with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, Std.bind_ok] at ran
    obtain rfl := core.result.Result.Err.inj (Library.ok_inj ran)
    exact .handle fun held => program.tcp_not_refused held hRow
  | Ok slot =>
    obtain ⟨entry, selected⟩ := TcpEntryAt.of_row_of hRow
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
    obtain ⟨said, hName, ran⟩ := Library.bind_ok_inv ran
    rcases recv_name_at_selected program minted selected hName with ⟨rfl, hNone⟩ | ⟨nm, rfl, -, hasNm⟩
    · simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, Std.bind_ok] at ran
      obtain rfl := core.result.Result.Err.inj (Library.ok_inj ran)
      exact .never hNone
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
      obtain ⟨⟨first, second⟩, hRuns, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair, core.slice.Slice.is_empty, Std.bind_ok] at ran
      by_cases hEmpty : decide (first.length = 0) = true
      · rw [ite_eq_left hEmpty] at ran
        have hFirstNil : first.val = [] := List.eq_nil_of_length_eq_zero (of_decide_eq_true hEmpty)
        have hSecNil := readable_second_nil_of_first_nil reached records base hRuns hFirstNil
        obtain ⟨res, hEmp, ran⟩ := Library.bind_ok_inv ran
        cases res with
        | Err err =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, Std.bind_ok] at ran
          obtain rfl := core.result.Result.Err.inj (Library.ok_inj ran)
          exact recv_empty_err_refused reached records base hasNm (owns nm hasNm) hRuns ⟨hFirstNil, hSecNil⟩ hEmp
        | Ok _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch] at ran
      · rw [ite_eq_right hEmpty] at ran
        by_cases hLt : most < Slice.len first
        · rw [ite_eq_left hLt] at ran
          obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
          cases Library.ok_inj ran
        · rw [ite_eq_right hLt] at ran
          cases Library.ok_inj ran

/-- The `Ok` arm of `TellsTcp` for `tcpPeekSlice`. -/
theorem tellsTcp_peekSlice_ok (reached : PublicReached p before m) (records : RecordsOf n m r)
    (base : BaseAsAsked s m) (program : ProgramOf codeOffsets s before g r)
    {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64) {out filled : Slice U8} {count : Usize}
    (owns : ∀ nm, g.nm handle = some nm →
      TcpTop.RowOwnsName p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host nm)
    (ran : sockets.tcp_data.TcpSockets.peek_slice p.tcp before.sockets.tcp handle out = ok (.Ok count, filled))
    (step : Step) :
    TellsTcp codeOffsets s r step [] g
      { g with shown := put g.shown handle
          (if (filled.val.take count.val).length ≤ (g.shown handle).length then g.shown handle
           else filled.val.take count.val) }
      (.tcpShown handle out.length (.Ok (filled.val.take count.val))) := by
  unfold sockets.tcp_data.TcpSockets.peek_slice at ran
  obtain ⟨found, hRow, ran⟩ := Library.bind_ok_inv ran
  cases found with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at ran
  | Ok slot =>
    obtain ⟨entry, selected⟩ := TcpEntryAt.of_row_of hRow
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
    obtain ⟨said, hName, ran⟩ := Library.bind_ok_inv ran
    rcases recv_name_at_selected program minted selected hName with ⟨rfl, _⟩ | ⟨nm, rfl, -, hasNm⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at ran
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
      obtain ⟨⟨first, second⟩, hRuns, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair, core.slice.Slice.is_empty, Std.bind_ok] at ran
      by_cases hEmpty : decide (first.length = 0) = true
      · rw [ite_eq_left hEmpty] at ran
        have hFirstNil : first.val = [] := List.eq_nil_of_length_eq_zero (of_decide_eq_true hEmpty)
        have hSecNil := readable_second_nil_of_first_nil reached records base hRuns hFirstNil
        obtain ⟨res, hEmp, ran⟩ := Library.bind_ok_inv ran
        cases res with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at ran
        | Ok _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
          obtain ⟨hOk, rfl⟩ := Library.ok_pair_inj ran
          obtain rfl := core.result.Result.Ok.inj hOk
          refine ⟨rfl, by simp, nm, hasNm, .inl (by simp), ?_, rfl⟩
          simp only [UScalar.ofNatCore_val_eq, List.take_zero, ↓reduceIte]
          exact .inr (recv_empty_ok_noneYet reached records base program hasNm hRuns ⟨hFirstNil, hSecNil⟩ hEmp)
      · rw [ite_eq_right hEmpty] at ran
        have hNe : first.val ≠ [] := fun h0 => hEmpty (by simp [Slice.length, h0])
        obtain ⟨c0, w0, hCopy, hCVal, hWVal⟩ := observed_copy_runs first second out
        rw [hCopy, Std.bind_ok, Std.uncurry_apply_pair] at ran
        obtain ⟨hOk, rfl⟩ := Library.ok_pair_inj ran
        obtain rfl := core.result.Result.Ok.inj hOk
        have hTaken : w0.val.take c0.val = (first.val ++ second.val).take c0.val := by
          rw [hWVal, List.take_append_of_le_length (by rw [List.length_take]; simp [Slice.length] at hCVal ⊢; omega),
            List.take_take, Nat.min_self]
        have hPref : w0.val.take c0.val <+: first.val ++ second.val := by
          rw [hTaken]; exact List.take_prefix _ _
        have hOwns := owns nm hasNm
        refine ⟨rfl, by rw [List.length_take]; omega, nm, hasNm,
          agree_with_shown reached records base program hasNm hOwns hRuns hPref, ?_, rfl⟩
        by_cases hOut0 : w0.val.take c0.val = []
        · rw [ite_eq_left hOut0]; left
          have hLen0 : (w0.val.take c0.val).length = 0 := by rw [hOut0]; rfl
          rw [hTaken, List.length_take, List.length_append] at hLen0
          have hFPos : 0 < first.val.length := List.length_pos_of_ne_nil hNe
          change min out.length (first.val.length + second.val.length) = c0.val at hCVal
          omega
        · rw [ite_eq_right hOut0]; exact receivable_of_readable reached records base hRuns hPref hOut0

/-- The `Err` arm of `TellsTcp` for `tcpPeekSlice`. -/
theorem tellsTcp_peekSlice_refused (reached : PublicReached p before m) (records : RecordsOf n m r)
    (base : BaseAsAsked s m) (program : ProgramOf codeOffsets s before g r)
    {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64) {out filled : Slice U8}
    {e : sockets.tcp.RecvError}
    (owns : ∀ nm, g.nm handle = some nm →
      TcpTop.RowOwnsName p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host nm)
    (ran : sockets.tcp_data.TcpSockets.peek_slice p.tcp before.sockets.tcp handle out = ok (.Err e, filled))
    (step : Step) :
    TellsTcp codeOffsets s r step [] g g (.tcpShown handle out.length (.Err e)) := by
  refine ⟨fun _ hc => nomatch hc, rfl, ?_⟩
  unfold sockets.tcp_data.TcpSockets.peek_slice at ran
  obtain ⟨found, hRow, ran⟩ := Library.bind_ok_inv ran
  cases found with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, Std.bind_ok] at ran
    obtain ⟨hErr, -⟩ := Library.ok_pair_inj ran
    obtain rfl := core.result.Result.Err.inj hErr
    exact .handle fun held => program.tcp_not_refused held hRow
  | Ok slot =>
    obtain ⟨entry, selected⟩ := TcpEntryAt.of_row_of hRow
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
    obtain ⟨said, hName, ran⟩ := Library.bind_ok_inv ran
    rcases recv_name_at_selected program minted selected hName with ⟨rfl, hNone⟩ | ⟨nm, rfl, -, hasNm⟩
    · simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, Std.bind_ok] at ran
      obtain ⟨hErr, -⟩ := Library.ok_pair_inj ran
      obtain rfl := core.result.Result.Err.inj hErr
      exact .never hNone
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
      obtain ⟨⟨first, second⟩, hRuns, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair, core.slice.Slice.is_empty, Std.bind_ok] at ran
      by_cases hEmpty : decide (first.length = 0) = true
      · rw [ite_eq_left hEmpty] at ran
        have hFirstNil : first.val = [] := List.eq_nil_of_length_eq_zero (of_decide_eq_true hEmpty)
        have hSecNil := readable_second_nil_of_first_nil reached records base hRuns hFirstNil
        obtain ⟨res, hEmp, ran⟩ := Library.bind_ok_inv ran
        cases res with
        | Err err =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, Std.bind_ok] at ran
          obtain ⟨hErr, -⟩ := Library.ok_pair_inj ran
          obtain rfl := core.result.Result.Err.inj hErr
          exact recv_empty_err_refused reached records base hasNm (owns nm hasNm) hRuns ⟨hFirstNil, hSecNil⟩ hEmp
        | Ok _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch] at ran
      · rw [ite_eq_right hEmpty] at ran
        obtain ⟨_, _, hCopy, _, _⟩ := observed_copy_runs first second out
        rw [hCopy, Std.bind_ok, Std.uncurry_apply_pair] at ran
        cases (Library.ok_pair_inj ran).1

#print axioms tellsTcp_readable_ok
#print axioms tellsTcp_readable_refused
#print axioms tellsTcp_peek_ok
#print axioms tellsTcp_peek_refused
#print axioms tellsTcp_peekSlice_ok
#print axioms tellsTcp_peekSlice_refused

end StackAccept
