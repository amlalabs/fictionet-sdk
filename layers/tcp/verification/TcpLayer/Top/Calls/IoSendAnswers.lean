import TcpLayer.Effect.Stream.WriteSendAt
import TcpLayer.Effect.User.SendRefusal
import TcpLayer.Lemmas.Data.Ring.RingCopyIntoFreeSpec
import TcpLayer.Lemmas.Data.Send.SendRoomWrite
import TcpLayer.Top.Answers.Send
import TcpLayer.Top.Calls.IoAnswersCore
import TcpLayer.Top.Calls.Status

/-! # What TCP's send reads and calls say against its RFC log

Boundary facts for `row_may_send`, `send_room`, `status`, and `write_send_at`, stated purely over
`TcpRel` and RFC log predicates so stack proofs never inspect internal row or ring fields. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls Machines.Storage
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin TcpLayerAcceptance TcpLayerRowAsLog
open fictionet_interface_streams.tcp (TcpName TcpError TcpState)

set_option autoImplicit false

namespace TcpTop

section SendFacts

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

/-- On an owned row where `row_may_send = true`, the connection takes data in every RFC reading. -/
theorem row_may_send_takes_data (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {nm : TcpName} (owns : RowOwnsName mem s nm)
    (may : stream.Tcp.row_may_send mem s nm.row = ok true) :
    ConnectionLog config key cookieKey deviceMtu l nm (fun _ log => takesDataLog log) ∧
    ∀ ds, HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (project l)) ds (tcpCookieTags cookieKey) →
      ∀ c log, current (ds (tcpNameId nm)) (subLog (tcpNameId nm) (toHostLog (project l))).length = some (c, log) →
        ended (proj (entries log)) = false ∧ userEndedLog log = false := by
  obtain ⟨-, row, read, named, held⟩ := owns
  rw [row_may_send_some read] at may
  have mayVal := Library.ok_inj may
  have hEst : row.incarnation.state = .Established ∨ row.incarnation.state = .CloseWait := by
    cases st : row.incarnation.state <;> rw [st] at mayVal <;> simp at mayVal
    · exact .inl rfl
    · exact .inr rfl
  have hFin : row.incarnation.send.fin = .None := by
    cases hf : row.incarnation.send.fin <;> rw [hf] at mayVal <;> simp at mayVal
    rfl
  have hOpen : row.incarnation.state ≠ .Closed := by rcases hEst with h | h <;> rw [h] <;> nofun
  constructor
  · refine open_connectionLog rel read named hOpen fun _ _ _ _ _ going state _ closed _ noEnd => ?_
    refine ⟨pastListen_of_state state (fun hs => by rcases hEst with h | h <;> rw [h] at hs <;> cases hs)
      (hEst.elim (.inr ∘ .inr ∘ .inl) (.inr ∘ .inr ∘ .inr)),
      going, userEnded_false_of_open hFin closed (noEnd held)⟩
  · intro ds reads c log now
    obtain ⟨-, -, all⟩ := open_row_core rel read named hOpen
    obtain ⟨c', log', now', going, -, -, closed, -, noEnd⟩ := all ds reads
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (now.symm.trans now'))
    exact ⟨going, userEnded_false_of_open hFin closed (noEnd held)⟩

/-- On an owned row where `row_may_send = true` and `send_room` gives no room, the send buffer is
full in the RFC log (`config.send_bytes + ackedStreamOffset ≤ written`). -/
theorem send_room_full_log (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {nm : TcpName} (owns : RowOwnsName mem s nm)
    (may : stream.Tcp.row_may_send mem s nm.row = ok true)
    {runs : Option (Slice U8 × Slice U8)} {back : Option (Slice U8 × Slice U8) → Tcp M Bf Rn Rw Ow}
    (room : stream.Tcp.send_room mem s nm = ok (runs, back))
    (empty : runs = none ∨ ∃ a b, runs = some (a, b) ∧ a.length = 0) :
    ConnectionLog config key cookieKey deviceMtu l nm fun c log =>
      config.send_bytes.val + ackedStreamOffset c.agreed (proj (entries log)) ≤ written (entries log) := by
  obtain ⟨-, row, read, named, held⟩ := owns
  rw [row_may_send_some read] at may
  have mayVal := Library.ok_inj may
  have hEst : row.incarnation.state = .Established ∨ row.incarnation.state = .CloseWait := by
    cases st : row.incarnation.state <;> rw [st] at mayVal <;> simp at mayVal
    · exact .inl rfl
    · exact .inr rfl
  have hOpen : row.incarnation.state ≠ .Closed := by rcases hEst with h | h <;> rw [h] <;> nofun
  have hNotListen : row.incarnation.state ≠ .Listen := by rcases hEst with h | h <;> rw [h] <;> nofun
  obtain ⟨wfSend, -, sendStorage⟩ := row_wf_of_rel rel read
  obtain ⟨found, rowBack, read', place⟩ := laws.rows.1 s.rows nm.row
  obtain rfl : found = some row := Library.ok_inj (read'.symm.trans read)
  have hLenFull : row.send_buffer.len.val = ((bufLaw laws).view row.send_buffer.storage).length := by
    obtain ⟨runs', back', hSr, hFull, -, hRoom⟩ :=
      TcpLayerTopDataSendRoom.send_room_write_spec mem laws s nm (Slice.from [] (by decide))
        fun r hr => (row_wf_of_rel rel hr).1
    obtain ⟨rfl, -⟩ := Library.ok_pair_inj (hSr.symm.trans room)
    have hZeroRoom : ((bufLaw laws).view row.send_buffer.storage).length - row.send_buffer.len.val = 0 := by
      rcases empty with rfl | ⟨a, b, rfl, ha0⟩
      · exact hFull row read ⟨named, held⟩ hOpen
      · have hPos := hRoom row read ⟨named, held⟩ hOpen a b rfl
        omega
    have := wfSend.2.1
    omega
  refine open_connectionLog rel read named hOpen fun _ c log _ _ _ state _ _ queued _ => ?_
  have hNotFinAcked : ourFinAcked c.agreed (proj (entries log)) = false := by
    unfold StateReads at state
    have hNone : ourFinSeq (proj (entries log)) = none := by
      rcases hEst with st | st <;> rw [st] at state
      · by_contra some_
        obtain ⟨_, fin⟩ := Option.ne_none_iff_exists'.mp some_
        have active := TcpLayerTopCloseArriveRfc.activeClose_of_ourFinSeq_some_peerFinSeq_none c.agreed _
          fin (Option.not_isSome_iff_eq_none.mp (by rw [state.2.2]; nofun))
        exact nomatch active.symm.trans state.2.1
      · exact Option.not_isSome_iff_eq_none.mp (by rw [state.2.2.2]; nofun)
    unfold ourFinAcked; rw [hNone]
  have hQ := queued hNotListen
  rw [hNotFinAcked, hLenFull] at hQ
  simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at hQ
  omega

/-- On an owned row where `status` is `none`, the connection is CLOSED and ended in the RFC log. -/
theorem status_none_closed_log (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {nm : TcpName} (owns : RowOwnsName mem s nm) (none_ : stream.Tcp.status mem s nm = ok none) :
    ConnectionLog config key cookieKey deviceMtu l nm fun _ log => ended (proj (entries log)) = true := by
  obtain ⟨numbered, row, read, named, held⟩ := owns
  have hClosed : row.incarnation.state = .Closed := by
    by_contra open_
    obtain ⟨st, run, _⟩ := status_live laws read ⟨named, held⟩ open_ (row_wf_of_rel rel read).1.2.1
    cases Library.ok_inj (run.symm.trans none_)
  exact closed_connectionLog rel read named numbered hClosed

private theorem ourFinAcked_false_of_send_open {row : conn.Conn Bf Rn} {c : Inc Msg} {log : List (Ev Msg)}
    (state : StateReads row c.agreed log)
    (hState : row.incarnation.state = .SynSent ∨ row.incarnation.state = .SynReceived ∨
      row.incarnation.state = .Established ∨ row.incarnation.state = .CloseWait) :
    ourFinAcked c.agreed (proj (entries log)) = false := by
  have noFin : ourFinSeq (proj (entries log)) = none := by
    unfold StateReads at state
    rcases hState with st | st | st | st <;> rw [st] at state
    · split at state
      · next sent =>
        by_contra some_
        obtain ⟨_, fin⟩ := Option.ne_none_iff_exists'.mp some_
        have := TcpLayerTopCloseArriveRfc.phase_synchronized_of_ourFinSeq_some c.agreed _ fin
        rw [state] at this; cases this
      · next unsent =>
        by_contra some_
        obtain ⟨_, fin⟩ := Option.ne_none_iff_exists'.mp some_
        have := TcpLayerTopCloseArriveRfc.phase_synchronized_of_ourFinSeq_some c.agreed _ fin
        rw [state.1] at this; cases this
    · by_contra some_
      obtain ⟨_, fin⟩ := Option.ne_none_iff_exists'.mp some_
      have := TcpLayerTopCloseArriveRfc.phase_synchronized_of_ourFinSeq_some c.agreed _ fin
      rw [state] at this; cases this
    · by_contra some_
      obtain ⟨_, fin⟩ := Option.ne_none_iff_exists'.mp some_
      have active := TcpLayerTopCloseArriveRfc.activeClose_of_ourFinSeq_some_peerFinSeq_none c.agreed _
        fin (Option.not_isSome_iff_eq_none.mp (by rw [state.2.2]; nofun))
      exact nomatch active.symm.trans state.2.1
    · exact Option.not_isSome_iff_eq_none.mp (by rw [state.2.2.2]; nofun)
  unfold ourFinAcked; rw [noFin]

/-- What `write_send_at` returning `Ok count` on an owned row guarantees: `count ≤ data.length`,
before the call the connection was not ended in any reading, and after the step if
`count < data.length` the send buffer is full in the RFC log (`BufferFull`). -/
theorem write_send_at_ok_log (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {nm : TcpName} (owns : RowOwnsName mem s nm) {data : Slice U8} {count : Usize}
    {s' : Tcp M Bf Rn Rw Ow}
    (ran : stream.Tcp.write_send_at mem s nm.row data = ok (.Ok count, s')) :
    count.val ≤ data.length ∧
    (∀ ds, HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (project l)) ds (tcpCookieTags cookieKey) →
      ∀ c log, current (ds (tcpNameId nm)) (subLog (tcpNameId nm) (toHostLog (project l))).length = some (c, log) →
        ended (proj (entries log)) = false ∧ userEndedLog log = false) ∧
    (∀ {l' h'}, TcpRel mem laws config key cookieKey deviceMtu s' l' h' →
      count.val < data.length →
      ConnectionLog config key cookieKey deviceMtu l' nm fun c log =>
        config.send_bytes.val + ackedStreamOffset c.agreed (proj (entries log)) ≤ written (entries log)) := by
  obtain ⟨numbered, row, read, named, held⟩ := owns
  obtain ⟨found, back, read', place⟩ := laws.rows.1 s.rows nm.row
  obtain rfl : found = some row := Library.ok_inj (read'.symm.trans read)
  obtain ⟨wfSend, -, sendStorage⟩ := row_wf_of_rel rel read
  have hUnfold := ran
  unfold stream.Tcp.write_send_at at hUnfold
  rw [place, Std.bind_ok, Std.uncurry_apply_pair] at hUnfold
  dsimp only at hUnfold
  rw [held, ite_eq_right (by decide), TcpEffect.send_refusal_eq, Std.bind_ok] at hUnfold
  cases hRef : TcpEffect.sendRefusal row with
  | some err =>
    rw [hRef] at hUnfold
    dsimp only at hUnfold
    obtain ⟨_, _, hUnfold⟩ := Library.bind_ok_inv hUnfold
    cases (Library.ok_pair_inj hUnfold).1
  | none =>
    rw [hRef] at hUnfold
    dsimp only at hUnfold
    obtain ⟨past, _, hUnfold⟩ := Library.bind_ok_inv hUnfold
    cases past with
    | true => cases (Library.ok_pair_inj hUnfold).1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hUnfold
      obtain ⟨taken, buffer, hWrite, _, hCap, hTakes, _, hBufLen, _, _⟩ :=
        TcpLayerTopDataRing.ring_write_spec (bufLaw laws) row.send_buffer data wfSend
      rw [hWrite, Std.bind_ok, Std.uncurry_apply_pair] at hUnfold
      have hFin : row.incarnation.send.fin = .None := by
        unfold TcpEffect.sendRefusal at hRef
        cases hf : row.incarnation.send.fin <;> simp [hf] at hRef; rfl
      have hState : row.incarnation.state = .SynSent ∨ row.incarnation.state = .SynReceived ∨
          row.incarnation.state = .Established ∨ row.incarnation.state = .CloseWait := by
        unfold TcpEffect.sendRefusal at hRef
        rw [hFin] at hRef
        cases st : row.incarnation.state <;> simp [st] at hRef
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inl rfl))
        · exact .inr (.inr (.inr rfl))
      have hOpen : row.incarnation.state ≠ .Closed := by
        rcases hState with h | h | h | h <;> rw [h] <;> nofun
      have hNotListen : row.incarnation.state ≠ .Listen := by
        rcases hState with h | h | h | h <;> rw [h] <;> nofun
      have hCountEq : taken = count := by
        split at hUnfold <;> exact core.result.Result.Ok.inj (Library.ok_pair_inj hUnfold).1
      subst hCountEq
      refine ⟨by omega, ?_, fun {l' h'} rel' hShort => ?_⟩
      · intro ds reads c log now
        obtain ⟨-, -, all⟩ := open_row_core rel read named hOpen
        obtain ⟨c', log', now', going, -, -, closed, -, noEnd⟩ := all ds reads
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (now.symm.trans now'))
        exact ⟨going, userEnded_false_of_open hFin closed (noEnd held)⟩
      · have hRow' : ∃ row' : conn.Conn Bf Rn,
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows nm.row = ok (some row') ∧
            row'.generation = nm.generation ∧ row'.incarnation = row.incarnation ∧
            row'.send_buffer.len.val = ((bufLaw laws).view row.send_buffer.storage).length := by
          have hFullAfter : buffer.len.val = ((bufLaw laws).view row.send_buffer.storage).length := by
            have := wfSend.2.1; omega
          split at hUnfold
          · obtain ⟨-, rfl⟩ := Library.ok_pair_inj hUnfold
            obtain ⟨-, hSet⟩ := laws.rows.2.1 s.rows nm.row row back place
              { row with owes := true, send_buffer := buffer }
            exact ⟨{ row with owes := true, send_buffer := buffer }, by simpa using hSet nm.row, named, rfl, hFullAfter⟩
          · rename_i hNotPos
            have hZero : taken.val = 0 := Nat.eq_zero_of_not_pos hNotPos
            obtain ⟨-, rfl⟩ := Library.ok_pair_inj hUnfold
            have hSame := rowsLawful_row_mut_unchanged laws.rows place
            have hRead' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row)) nm.row =
                ok (some row) := (hSame.2 nm.row).trans read
            exact ⟨row, hRead', named, rfl, by omega⟩
        obtain ⟨row', read'', named', incEq, lenFull⟩ := hRow'
        have hOpen' : row'.incarnation.state ≠ .Closed := by rw [incEq]; exact hOpen
        have hNotListen' : row'.incarnation.state ≠ .Listen := by rw [incEq]; exact hNotListen
        refine open_connectionLog rel' read'' named' hOpen' fun _ c log _ _ _ state _ _ queued _ => ?_
        have hNotFin := ourFinAcked_false_of_send_open state (by rw [incEq]; exact hState)
        have hQ := queued hNotListen'
        rw [hNotFin, lenFull] at hQ
        simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at hQ
        omega

/-- When `write_send_at` refuses on an owned, properly sized row, either the connection takes no
data in the RFC log (`TakesNoData`), or it has reached the sequence-position limit
(`PositionsUsed`). -/
theorem write_send_at_err_refused (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {nm : TcpName} (owns : RowOwnsName mem s nm)
    (sized : RowSendSized mem s nm.row config.send_bytes)
    {data : Slice U8} {e : TcpError} {s' : Tcp M Bf Rn Rw Ow}
    (ran : stream.Tcp.write_send_at mem s nm.row data = ok (.Err e, s')) :
    (ConnectionLog config key cookieKey deviceMtu l nm fun _ log => ¬ takesDataLog log) ∨
    (ConnectionLog config key cookieKey deviceMtu l nm fun c log =>
      2 ^ 62 - 3 * 2 ^ 32 - 4 ≤ ackedStreamOffset c.agreed (proj (entries log)) + config.send_bytes.val) := by
  obtain ⟨numbered, row, read, named, held⟩ := owns
  obtain ⟨found, back, read', place⟩ := laws.rows.1 s.rows nm.row
  obtain rfl : found = some row := Library.ok_inj (read'.symm.trans read)
  unfold stream.Tcp.write_send_at at ran
  rw [place, Std.bind_ok, Std.uncurry_apply_pair] at ran
  dsimp only at ran
  rw [held, ite_eq_right (by decide), TcpEffect.send_refusal_eq, Std.bind_ok] at ran
  cases hRef : TcpEffect.sendRefusal row with
  | none =>
    rw [hRef] at ran
    dsimp only at ran
    obtain ⟨past, hPastCall, ran⟩ := Library.bind_ok_inv ran
    cases past with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at ran
      obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair] at ran
      split at ran <;> cases (Library.ok_pair_inj ran).1
    | true =>
      right
      obtain ⟨bPast, hSpecCall, hSpecIff⟩ := TcpLayerTopDataUser.send_past_limit_spec
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) row
      have hPastTrue : bPast = true := Library.ok_inj (hSpecCall.symm.trans hPastCall)
      have hPastIneq : seq.LIMIT.val ≤ row.send.una.val + TcpLayerAnswers.sendSize laws row + 4 + seq.CYCLE.val := by
        by_contra hLt
        have hFalse := hSpecIff.mpr (Nat.lt_of_not_ge hLt)
        rw [hPastTrue] at hFalse; cases hFalse
      have hFin : row.incarnation.send.fin = .None := by
        unfold TcpEffect.sendRefusal at hRef
        cases hf : row.incarnation.send.fin <;> simp [hf] at hRef; rfl
      have hFour : HasFourTuple row.state := by
        change HasFourTuple row.incarnation.state
        unfold TcpEffect.sendRefusal at hRef
        rw [hFin] at hRef
        cases st : row.incarnation.state <;> simp [st, HasFourTuple] at hRef ⊢
      have hOpen : row.incarnation.state ≠ .Closed := fun hc => by
        change HasFourTuple row.incarnation.state at hFour
        rw [hc] at hFour; exact hFour
      have hSizeEq : TcpLayerAnswers.sendSize laws row = config.send_bytes.val :=
        sized row read _ ((bufLaw laws).as_ref row.send_buffer.storage)
      obtain ⟨-, _, base, -⟩ := rel
      obtain ⟨cs0, own, rows, -⟩ := base.witness
      have slot := slotSome_of_read laws (rows.rows.count_ok.imp fun _ => And.left) read
      obtain ⟨inc, active, -⟩ := active_of_open rows.rows slot hOpen
      obtain ⟨-, before⟩ := TcpLayerAnswers.send_connected own rows.rows active hFour
      obtain ⟨-, -, hStart⟩ := before hFin
      have hPosInc := TcpLayerAnswers.positions_used hStart (rows.rows.iss_lt nm.row row slot) hPastIneq
      rw [hSizeEq] at hPosInc
      obtain ⟨cs, reads, first⟩ := reading_takes_first rel (fun l => l.headD 0) (fun _ _ => rfl)
      obtain ⟨d, lastLog_, same, -, -, -, proto⟩ :=
        active_every_reading base.toRel own rows.rows reads active
      have is : slotRecordId nm.row row = tcpNameId nm := by unfold slotRecordId; rw [named]
      have inNames : tcpNameId nm ∈ HostForm.names (toHostLog (project l)) := is ▸ active.in_names
      have record := reads.1 _ inNames
      have going : ended d.proto = false := (Uniq.ended_protoRel proto).symm.trans active.2.2.2.not_ended
      rw [is] at lastLog_
      have inside : d ∈ cs (tcpNameId nm) := (List.mem_filter.mp (List.mem_of_getLast? lastLog_)).1
      obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp inside
      have last := Uniq.getLast_of_live record.2.1 at_ going
      have length : (subLog (tcpNameId nm) (toHostLog (project l))).length =
          ((cs (tcpNameId nm)).map fun z => z.own).flatten.length := by
        simpa using congrArg List.length record.2.2.2.2.2.1
      have now : current (cs (tcpNameId nm)) (subLog (tcpNameId nm) (toHostLog (project l))).length = some (d, d.log) :=
        length ▸ Uniq.current_last _ _ last
      refine ⟨cs, d, d.log, inNames, reads, now, first _ inNames d d.log now, ?_⟩
      rw [← same.acked]
      exact hPosInc
  | some err =>
    left
    by_cases hClosed : row.incarnation.state = .Closed
    · obtain ⟨cs, c, log, inNames, reads, now, first, endedTrue⟩ :=
        closed_connectionLog rel read named numbered hClosed
      exact ⟨cs, c, log, inNames, reads, now, first, fun hTakes => by rw [endedTrue] at hTakes; cases hTakes.2.1⟩
    · refine open_connectionLog rel read named hClosed fun cs c log reads now going state _ closed _ _ => ?_
      intro hTakes
      unfold TcpEffect.sendRefusal at hRef
      cases hFin : row.incarnation.send.fin with
      | None =>
        rw [hFin] at hRef
        cases hSt : row.incarnation.state <;> rw [hSt] at hRef state
        · exact hClosed hSt
        · have inNames := (open_row_core rel read named hClosed).1
          obtain ⟨inside, rfl⟩ := current_is_last (reads.1 _ inNames) now
          obtain ⟨net, -, -, ok⟩ := (reads.1 _ inNames).2.2.2.2.2.2.2.2 c inside
          have noAct := no_active_open ok.user_calls_state going state.2
          have noPeer := no_peerSyn_of_start state.1
          have hPL := hTakes.1
          unfold pastListenLog at hPL
          rw [noPeer, Bool.false_or] at hPL
          have : (entries c.log).any activeCall = true := by
            obtain ⟨x, hx, hit⟩ := List.any_eq_true.mp hPL
            refine List.any_eq_true.mpr ⟨x, hx, ?_⟩
            cases x with
            | user _ call => cases call <;> first | rfl | cases hit
            | _ => cases hit
          rw [noAct] at this; cases this
        · cases hRef
        · cases hRef
        · cases hRef
        · cases hRef
        all_goals
          have hCloseCall : (entries log).any Entry.closeCall = true := by
            have inNames := (open_row_core rel read named hClosed).1
            obtain ⟨inside, rfl⟩ := current_is_last (reads.1 _ inNames) now
            obtain ⟨net, -, -, ok⟩ := (reads.1 _ inNames).2.2.2.2.2.2.2.2 c inside
            have hFinSent : (ourFinSeq (proj (entries c.log))).isSome = true := by
              unfold StateReads at state
              rw [hSt] at state
              first
              | exact TcpLayerTopCloseArriveRfc.ourFinSeq_isSome_of_activeClose c.agreed _ state.2.1
              | exact state.2.2.2.2
            obtain ⟨seq, hseq⟩ := Option.isSome_iff_exists.mp hFinSent
            exact TcpLayerTopCloseArriveRfc.closeCall_of_ourFinSeq_some ok.fin_after_close hseq
          have hUE := userEnded_true_of_close hCloseCall
          rw [hUE] at hTakes; cases hTakes.2.2
      | Queued | Sent | Acked =>
        have hCloseCall : (entries log).any Entry.closeCall = true := closed.mp (by rw [hFin]; nofun)
        have hUE := userEnded_true_of_close hCloseCall
        rw [hUE] at hTakes; cases hTakes.2.2

/-- When `row_may_send = false` on an owned row outside `SynSent`/`SynReceived`, the connection
does not take data in the RFC log (`TakesNoData`). -/
theorem row_may_send_false_takes_no_data (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {nm : TcpName} (owns : RowOwnsName mem s nm)
    (notMay : stream.Tcp.row_may_send mem s nm.row = ok false)
    (notOpening : stream.Tcp.row_state mem s nm.row ≠ ok (some .SynSent) ∧
      stream.Tcp.row_state mem s nm.row ≠ ok (some .SynReceived)) :
    ConnectionLog config key cookieKey deviceMtu l nm fun _ log => ¬ takesDataLog log := by
  obtain ⟨numbered, row, read, named, held⟩ := owns
  rw [row_may_send_some read] at notMay
  have hFalse := Library.ok_inj notMay
  by_cases hClosed : row.incarnation.state = .Closed
  · obtain ⟨cs, c, log, inNames, reads, now, first, endedTrue⟩ :=
      closed_connectionLog rel read named numbered hClosed
    exact ⟨cs, c, log, inNames, reads, now, first, fun hTakes => by rw [endedTrue] at hTakes; cases hTakes.2.1⟩
  · refine open_connectionLog rel read named hClosed fun cs c log reads now going state _ closed _ _ => ?_
    intro hTakes
    cases hSt : row.incarnation.state with
    | Closed => exact hClosed hSt
    | Listen =>
      have inNames := (open_row_core rel read named hClosed).1
      obtain ⟨inside, rfl⟩ := current_is_last (reads.1 _ inNames) now
      obtain ⟨net, -, -, ok⟩ := (reads.1 _ inNames).2.2.2.2.2.2.2.2 c inside
      unfold StateReads at state; rw [hSt] at state
      have noAct := no_active_open ok.user_calls_state going state.2
      have noPeer := no_peerSyn_of_start state.1
      have hPL := hTakes.1
      unfold pastListenLog at hPL
      rw [noPeer, Bool.false_or] at hPL
      have : (entries c.log).any activeCall = true := by
        obtain ⟨x, hx, hit⟩ := List.any_eq_true.mp hPL
        refine List.any_eq_true.mpr ⟨x, hx, ?_⟩
        cases x with
        | user _ call => cases call <;> first | rfl | cases hit
        | _ => cases hit
      rw [noAct] at this; cases this
    | SynSent =>
      exact notOpening.1 (by rw [row_state_some read, hSt]; rfl)
    | SynReceived =>
      exact notOpening.2 (by rw [row_state_some read, hSt]; rfl)
    | Established | CloseWait =>
      rw [hSt] at hFalse
      have hFinNe : row.incarnation.send.fin ≠ .None := by
        intro hf; rw [hf] at hFalse; simp at hFalse
      have hUE := userEnded_true_of_close (closed.mp hFinNe)
      rw [hUE] at hTakes; cases hTakes.2.2
    | FinWait1 | FinWait2 | Closing | LastAck | TimeWait =>
      have hCloseCall : (entries log).any Entry.closeCall = true := by
        have inNames := (open_row_core rel read named hClosed).1
        obtain ⟨inside, rfl⟩ := current_is_last (reads.1 _ inNames) now
        obtain ⟨net, -, -, ok⟩ := (reads.1 _ inNames).2.2.2.2.2.2.2.2 c inside
        have hFinSent : (ourFinSeq (proj (entries c.log))).isSome = true := by
          unfold StateReads at state; rw [hSt] at state
          first
          | exact TcpLayerTopCloseArriveRfc.ourFinSeq_isSome_of_activeClose c.agreed _ state.2.1
          | exact state.2.2.2.2
        obtain ⟨seq, hseq⟩ := Option.isSome_iff_exists.mp hFinSent
        exact TcpLayerTopCloseArriveRfc.closeCall_of_ourFinSeq_some ok.fin_after_close hseq
      have hUE := userEnded_true_of_close hCloseCall
      rw [hUE] at hTakes; cases hTakes.2.2

end SendFacts

end TcpTop
