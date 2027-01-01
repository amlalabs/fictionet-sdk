import TcpLayer.Lemmas.Handshake.RowSpecs.CallSetRefused
import TcpLayer.Lemmas.Late.HostText
import TcpLayer.Lemmas.Late.Rest.Flushed
import TcpLayer.Top.Join.NamesSettle
import TcpLayer.Top.Join.OpenOthers
import TcpLayer.Top.Join.ResolutionHost
import TcpLayer.Top.Join.RowsKeptHost
import TcpLayer.Top.Wake.TextWaited

/-! # A call of the application keeps the time from which text waits

Text that rests after the call waits from the same time (`Called`). It rested before the call too, but for text that a
SEND brought: then a persist timer runs or the host marks the text. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLate

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h h' : List LayerEvSettle} {now : U64} {nm since : Nat}
  {sizes : Option RowPlaces}

/-- Text that rests in `row` waits from the same time as in `old`. It rested there too, or its timer runs, or the host
marks it. The sequence numbers of `old` are those of the invariant. -/
def Called (mark : Bool) (old row : conn.Conn Bf Rn) : Prop :=
  (HasFourTuple old.state → old.send.iss.val ≤ old.send.una.val) → TextRests row →
    TimeKept old row ∧ (mark = false → TextRests old ∨ row.timers.persist ≠ seq.FAR)

theorem _root_.TcpLayerLate.Resting.called {mark : Bool} {old row : conn.Conn Bf Rn} (kept : Resting old row) :
    Called mark old row := fun _ rests =>
  have ⟨before, time⟩ := kept rests
  ⟨time, fun _ => .inl before⟩

private theorem Called.refl {mark : Bool} (row : conn.Conn Bf Rn) : Called mark row row := (Resting.refl row).called

private theorem open_kept {mark : Bool} (same : OpenSame mem s s') : RowsRel mem (fun _ => Called mark) s s' :=
  same.mono fun _ old _ same => Resting.called <| by
    rcases same with shut | same | same
    · exact .of_not shut
    · exact same ▸ .refl old
    · exact same ▸ .of_flushed old

/-- A setting of such a row, and then its TIMESTAMP offset. -/
private theorem setting_kept {mark : Bool} {iR iM eR eM} {old row : conn.Conn Bf Rn} {at_ : U64} {setting} (ts_offset : U32)
    (later : old.now.val ≤ at_.val) (applied : conn.Conn.apply_setting iR iM eR eM { old with now := at_ } setting = ok row) :
    Called mark old row ∧ Called mark old { row with incarnation.send_cold.ts_offset := ts_offset } := by
  have kept (ordered : HasFourTuple old.state → old.send.iss.val ≤ old.send.una.val) : SameSend old row := by
    obtain ⟨_, shaped, kept, -⟩ := TcpLayerTopHandshakeRowSpecs.apply_setting_spec iR iM eR eM { old with now := at_ }
      setting ordered
    obtain rfl := Library.ok_inj (shaped.symm.trans applied)
    exact .trans { kept := .of_clock later } (.of_setting kept)
  have moved : SameSend row { row with incarnation.send_cold.ts_offset := ts_offset } :=
    { kept := fun _ waits => waits.of_frame id }
  exact ⟨fun ordered => (kept ordered).resting.called ordered, fun ordered =>
    ((kept ordered).trans moved).resting.called ordered⟩

/-- A SEND, at the time of the call. -/
theorem send_kept {mark : Bool} {iR iM eR eM} {old : conn.Conn Bf Rn} {at_ : U64} {count urgent answer}
    (later : old.now.val ≤ at_.val)
    (sent : user.Conn.send_written_urgent iR iM eR eM { old with now := at_ } count urgent = ok answer)
    (marked : count ≠ 0#usize → answer.1 = .Ok () → TcpEffect.textUntimed answer.2 = true → mark = true) :
    Called mark old answer.2 := fun _ rests => by
  have clocked : SameSend old { old with now := at_ } := { kept := .of_clock later }
  refine ⟨clocked.kept.trans (.of_send sent), fun off => ?_⟩
  rcases rests.before_send sent with before | ⟨some_, taken, timed⟩
  · exact .inl (clocked.resting before).1
  · refine .inr (timed (Bool.eq_false_iff.mpr fun untimed => ?_))
    exact nomatch off.symm.trans (marked some_ taken untimed)

private theorem host_call_kept (laws : TcpStorageLaws mem) {call answer}
    (run : Tcp.host_call mem s now call = ok (answer, s')) : RowsRel mem (fun _ => Called s'.text_untimed) s s' := by
  rw [TcpEffect.Tcp.host_call_eq] at run
  obtain ⟨⟨_, clocked⟩, clock, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  refine (RowsRel.of_rows (R := fun _ old row => row = old) (fun _ _ => rfl) (step_clock_rows clock).1).comp
    (S := fun _ => Called s'.text_untimed) ?_ fun _ _ _ _ same kept => same ▸ kept
  cases call <;> dsimp only at run
  case OpenActive => exact open_kept (open_active_same laws run)
  case OpenPassive => exact open_kept (open_passive_same laws run)
  case SendWritten =>
    exact .of_host_send laws (fun _ => .refl) (fun later sent marked => send_kept later sent fun _ => marked) run
  case ReceiveRead =>
    exact .of_host_receive laws (fun _ => .refl)
      (fun _ later consumed => (SameSend.trans { kept := .of_clock later } (.of_consume consumed)).resting.called)
      (fun later => (SameSend.resting { kept := .of_clock later }).called) run
  case Close =>
    exact .of_host_close laws (fun _ => .refl)
      (fun later closed => ((SameSend.resting { kept := .of_clock later }).trans (.of_close closed)).called) run
  case Abort => exact (RowsRel.of_host_abort laws (fun _ => .refl) (fun _ _ aborted => (Resting.of_abort aborted).called) run).1
  case Set => exact .of_host_set laws (fun _ => .refl) (fun offset later applied => setting_kept offset later applied) run
  case Status =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact .of_rows (fun _ => .refl) rfl
  case Release =>
    rw [TcpEffect.Tcp.host_release_eq] at run
    obtain ⟨⟨o, restore⟩, named, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    cases o with
    | none =>
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      exact .of_named_mut (R := fun _ => Called _) laws (fun _ => .refl) named none fun _ _ found => by cases found
    | some =>
      obtain ⟨next, released, run⟩ := Library.bind_ok_inv run
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      have kept := RowsRel.of_named_mut (R := fun _ => Called (restore (some next)).text_untimed) laws (fun _ => .refl) named (some next)
        fun _ _ found same => by
          cases found; cases same; exact (Resting.of_release released).called
      exact ⟨kept.back, kept.forth, kept.count⟩

private theorem settle_kept (laws : TcpStorageLaws mem)
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n) {at_ : Usize}
    {did : Bool} (run : settleWith mem memoryOf s at_ sizes = ok (did, s')) : RowsRel mem (fun _ => Called s'.text_untimed) s s' := by
  have others := settle_others laws run
  rcases settle_rows laws counted run with ⟨-, rfl, -⟩ | ⟨-, cleared, -⟩ | ⟨-, -, -, step⟩
  · exact .of_rows (fun _ => .refl) rfl
  · have held {i : Usize} {old row : conn.Conn Bf Rn} (slot : SlotSome mem s' i row) (same : i ≠ at_ → row = old) :
        Called s'.text_untimed old row := by
      by_cases here : i = at_
      · subst here; exact (Resting.of_closed (cleared.closed row slot)).called
      · rw [same here]; exact .refl old
    exact ⟨fun i row slot => (others.back i row slot).imp fun _ prior => ⟨prior.1, held slot prior.2⟩,
      fun i old slot => (others.forth i old slot).imp fun _ next => ⟨next.1, held next.1 next.2⟩, others.count⟩
  · exact step.rows.mono fun _ _ _ same => by
      obtain rfl | ⟨-, _, _, _, rfl⟩ := same
      · exact .refl _
      · refine Resting.called fun rests => ?_
        have text := rests.text
        simp only [TcpEffect.withMemory, TcpEffect.onStorage] at text
        split at text
        · next waits => exact absurd rests.opened (by simp [TcpEffect.withMemory, TcpEffect.Opened, waits.2])
        · exact absurd text (Nat.lt_irrefl 0)

/-- What a call of the application does to each row. -/
theorem call_kept (laws : TcpStorageLaws mem)
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    {q : TcpSettleCall} {a : TcpSettleAnswer} (run : (tcpHostApiWithSettleOn mem memoryOf deviceMtu).call s now q = ok (a, s')) :
    RowsRel mem (fun _ => Called s'.text_untimed) s s' := by
  match q with
  | .inr (.inl (_, _)) =>
    obtain ⟨⟨_, _⟩, settle, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact settle_kept laws counted settle
  | .inr (.inr ()) =>
    obtain ⟨⟨_, _⟩, pull, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact (RowsRel.of_pull laws pull).mono fun _ _ _ ⟨_, same⟩ => by
      subst same; exact Resting.called (SameSend.resting { kept := fun _ waits => waits.of_frame id })
  | .inl (call, data) =>
    obtain ⟨⟨_, _⟩, inner, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    unfold TcpProtoSpec.HostCalls.inPlaceCall at inner
    cases call <;> dsimp only at inner
    case SendWritten =>
      obtain ⟨⟨room, back⟩, roomRun, inner⟩ := Library.bind_ok_inv inner
      simp only [uncurry_apply_pair] at inner
      obtain ⟨⟨_, _⟩, host, inner⟩ := Library.bind_ok_inv inner
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj inner
      have written := RowsRel.of_send_room laws roomRun
      refine RowsRel.comp (by split <;> exact written _) (host_call_kept laws host) ?_
      rintro _ old _ row ⟨held, len, rfl⟩ kept ordered rests
      obtain ⟨time, before⟩ := kept ordered rests
      exact ⟨fun since waits => time since (waits.of_frame id), fun off => (before off).imp_left fun before =>
        ⟨before.opened, before.acked, before.una, before.next, len ▸ before.text, before.window⟩⟩
    case ReceiveRead =>
      obtain ⟨_, _, inner⟩ := Library.bind_ok_inv inner
      obtain ⟨⟨_, _⟩, host, inner⟩ := Library.bind_ok_inv inner
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj inner
      exact host_call_kept laws host
    all_goals
      obtain ⟨⟨_, _⟩, host, inner⟩ := Library.bind_ok_inv inner
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj inner
      exact host_call_kept laws host

/-- The invariant orders the sequence numbers of a row. -/
theorem una_ordered (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {i : Usize} {row : conn.Conn Bf Rn}
    (slot : SlotSome mem s i row) (four : HasFourTuple row.state) : row.send.iss.val ≤ row.send.una.val := by
  obtain ⟨-, _, inv, -⟩ := rel
  obtain ⟨_, -, rows, -⟩ := inv.witness
  exact ((rows.rows.slot_wf i row slot).connected four).iss_le_una

private theorem TextSince.of_called {mark : Bool} (from_ : TextSince mem s nm since)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (kept : RowsRel mem (fun _ => Called mark) s s')
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h')
    (waited : WaitedOn config key cookieKey deviceMtu l es nm) : TextSince mem s' nm since := by
  refine from_.of_rows rel' waited fun i old row slot slot' _ _ rests => ?_
  obtain ⟨_, prior, kept⟩ := kept.back i row slot'
  obtain rfl := SlotSome.unique slot prior
  exact (kept (una_ordered rel slot) rests).1 since

/-- A SEND on a row of the table. -/
theorem TextSince.of_send_in_place (from_ : TextSince mem s nm since)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {at_ count : Usize} {urgent : Bool}
    {row : conn.Conn Bf Rn} {answer} {back : Option (conn.Conn Bf Rn) → Rw}
    (place : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (ran : user.Conn.send_written_urgent
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row count urgent = ok answer)
    (written : s'.rows = back (some answer.2))
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h')
    (waited : WaitedOn config key cookieKey deviceMtu l es nm) : TextSince mem s' nm since :=
  from_.of_called (mark := true) rel (.of_write laws place written (fun _ => .refl)
    (send_kept le_rfl ran fun _ _ _ => rfl)) rel' waited

/-- A read on a row of the table. -/
theorem TextSince.of_consume_in_place (from_ : TextSince mem s nm since)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {at_ count : Usize}
    {row row' : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (place : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (ran : user.Conn.consume
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row count = ok row')
    (written : s'.rows = back (some row'))
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h')
    (waited : WaitedOn config key cookieKey deviceMtu l es nm) : TextSince mem s' nm since :=
  from_.of_called (mark := true) rel (.of_write laws place written (fun _ => .refl)
    (SameSend.of_consume ran).resting.called) rel' waited

/-- A call of the application. -/
theorem TextSince.of_host_call (from_ : TextSince mem s nm since)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {q : TcpSettleCall} {a : TcpSettleAnswer}
    (run : (tcpHostApiWithSettleOn mem memoryOf deviceMtu).call s now q = ok (a, s'))
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h')
    (waited : WaitedOn config key cookieKey deviceMtu l es nm) : TextSince mem s' nm since :=
  have ⟨_, _, ⟨n, count, _⟩, _⟩ := from_
  from_.of_called rel (call_kept laws ⟨n, count⟩ run) rel' waited

end TcpTop
