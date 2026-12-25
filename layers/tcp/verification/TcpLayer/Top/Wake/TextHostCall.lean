import TcpLayer.Lemmas.Handshake.RowSpecs.CallSetRefused
import TcpLayer.Lemmas.Late.HostText
import TcpLayer.Top.Join.NamesSettle
import TcpLayer.Top.Join.OpenOthers
import TcpLayer.Top.Join.ResolutionHost
import TcpLayer.Top.Join.RowsKeptHost
import TcpLayer.Top.Wake.TextWaited

/-! # A call of the application keeps the time from which text waits

Only a row that the call leaves CLOSED, or found so, may count from another time, and the text of such a row does not
wait. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLate

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h h' : List LayerEvSettle} {now : U64} {nm since : Nat}

/-- A row with nothing in flight keeps the time from which its text waits, or it is CLOSED after the step. -/
private def RestKept (old row : conn.Conn Bf Rn) : Prop :=
  Stands old → row.incarnation.state = .Closed ∨ TextKept old row

private theorem RestKept.refl (row : conn.Conn Bf Rn) : RestKept row row := fun _ => .inr (.refl row)

private theorem open_kept (same : OpenSame mem s s') : RowsRel mem (fun _ => RestKept) s s' :=
  same.mono fun _ old _ same stands => same.elim (fun closed => (stands.not_opening.1 closed).elim)
    fun same => by rw [same]; exact .inr (.refl old)

/-- A setting of such a row, and then its TIMESTAMP offset. -/
private theorem setting_kept {iR iM eR eM} {old row : conn.Conn Bf Rn} {at_ : U64} {setting} (ts_offset : U32)
    (later : old.now.val ≤ at_.val) (applied : conn.Conn.apply_setting iR iM eR eM { old with now := at_ } setting = ok row) :
    RestKept old row ∧ RestKept old { row with incarnation.send_cold.ts_offset := ts_offset } := by
  have kept (stands : Stands old) : TextKept old row := by
    obtain ⟨_, shaped, kept, -⟩ := TcpLayerTopHandshakeRowSpecs.apply_setting_spec iR iM eR eM { old with now := at_ }
      setting fun _ => stands.acked.le
    obtain rfl := Library.ok_inj (shaped.symm.trans applied)
    exact (TextKept.of_clock later).trans (.of_setting kept)
  exact ⟨fun stands => .inr (kept stands), fun stands => .inr ((kept stands).trans fun _ waits => waits.of_frame id)⟩

private theorem host_call_kept (laws : TcpStorageLaws mem) {call answer}
    (run : Tcp.host_call mem s now call = ok (answer, s')) : RowsRel mem (fun _ => RestKept) s s' := by
  rw [TcpEffect.Tcp.host_call_eq] at run
  obtain ⟨⟨_, clocked⟩, clock, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  refine (RowsRel.of_rows (R := fun _ old row => row = old) (fun _ _ => rfl) (step_clock_rows clock).1).comp
    (S := fun _ => RestKept) ?_ fun _ _ _ _ same kept => same ▸ kept
  cases call <;> dsimp only at run
  case OpenActive => exact open_kept (open_active_same laws run)
  case OpenPassive => exact open_kept (open_passive_same laws run)
  case SendWritten =>
    exact .of_host_send laws .refl (fun later sent _ => .inr ((TextKept.of_clock later).trans (.of_send sent))) run
  case ReceiveRead =>
    exact .of_host_receive laws (fun _ => .refl)
      (fun _ later consumed _ => .inr ((TextKept.of_clock later).trans (.of_consume consumed)))
      (fun later _ => .inr (.of_clock later)) run
  case Close =>
    exact .of_host_close laws .refl
      (fun later closed _ => (TextKept.of_close closed).imp_right (TextKept.of_clock later).trans) run
  case Abort => exact (RowsRel.of_host_abort laws .refl (fun _ aborted _ => .inl (closed_of_abort aborted)) run).1
  case Set => exact .of_host_set laws .refl (fun offset later applied => setting_kept offset later applied) run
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
      exact .of_named_mut (R := RestKept) laws .refl named none fun _ _ found => by cases found
    | some =>
      obtain ⟨_, released, run⟩ := Library.bind_ok_inv run
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      have kept := RowsRel.of_named_mut (R := RestKept) laws .refl named (some _) fun _ _ found next _ => by
        cases found; cases next; exact TextKept.of_release released
      exact ⟨kept.back, kept.forth, kept.count⟩

private theorem settle_kept (laws : TcpStorageLaws mem)
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n) {at_ : Usize}
    {did : Bool} (run : Tcp.settle mem s at_ = ok (did, s')) : RowsRel mem (fun _ => RestKept) s s' := by
  have others := settle_others laws run
  rcases settle_rows laws counted run with ⟨-, rfl, -⟩ | ⟨-, cleared, -⟩
  · exact .of_rows (fun _ => .refl) rfl
  · have held {i : Usize} {old row : conn.Conn Bf Rn} (slot : SlotSome mem s' i row) (same : i ≠ at_ → row = old) :
        RestKept old row := by
      by_cases here : i = at_
      · subst here; exact fun _ => .inl (cleared.closed row slot)
      · rw [same here]; exact .refl old
    exact ⟨fun i row slot => (others.back i row slot).imp fun _ prior => ⟨prior.1, held slot prior.2⟩,
      fun i old slot => (others.forth i old slot).imp fun _ next => ⟨next.1, held next.1 next.2⟩, others.count⟩

private theorem call_kept (laws : TcpStorageLaws mem)
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    {q : TcpSettleCall} {a : TcpSettleAnswer} (run : (tcpHostApiWithSettleOn mem deviceMtu).call s now q = ok (a, s')) :
    RowsRel mem (fun _ => RestKept) s s' := by
  match q with
  | .inr (.inl at_) =>
    obtain ⟨⟨_, _⟩, settle, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact settle_kept laws counted settle
  | .inr (.inr ()) =>
    obtain ⟨⟨_, _⟩, pull, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact (RowsRel.of_pull laws pull).mono fun _ _ _ ⟨_, same⟩ _ => by
      subst same; exact .inr fun _ waits => waits.of_frame id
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
      rintro _ old _ row ⟨held, -, rfl⟩ kept rest
      exact (kept { rest with }).imp_right fun kept since waits => kept since (waits.of_frame id)
    case ReceiveRead =>
      obtain ⟨_, _, inner⟩ := Library.bind_ok_inv inner
      obtain ⟨⟨_, _⟩, host, inner⟩ := Library.bind_ok_inv inner
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj inner
      exact host_call_kept laws host
    all_goals
      obtain ⟨⟨_, _⟩, host, inner⟩ := Library.bind_ok_inv inner
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj inner
      exact host_call_kept laws host

private theorem TextSince.of_rests_kept (from_ : TextSince mem s nm since)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (kept : RowsRel mem (fun _ => RestKept) s s')
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h')
    (waited : WaitedOn config key cookieKey deviceMtu l es nm) : TextSince mem s' nm since := by
  refine from_.of_rows rel' waited fun i old row slot slot' called _ rests => ?_
  obtain ⟨_, prior, kept⟩ := kept.back i row slot'
  obtain rfl := SlotSome.unique slot prior
  exact (kept (waited.before rel rel' slot called).1).resolve_left
    (fun closed => by have := closed ▸ rests.opened; simp [TcpEffect.Opened] at this) since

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
  from_.of_rests_kept rel (.of_write laws place written (fun _ => .refl) fun _ => .inr (.of_send ran)) rel' waited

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
  from_.of_rests_kept rel (.of_write laws place written (fun _ => .refl) fun _ => .inr (.of_consume ran)) rel' waited

/-- A call of the application. -/
theorem TextSince.of_host_call (from_ : TextSince mem s nm since)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {q : TcpSettleCall} {a : TcpSettleAnswer}
    (run : (tcpHostApiWithSettleOn mem deviceMtu).call s now q = ok (a, s'))
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h')
    (waited : WaitedOn config key cookieKey deviceMtu l es nm) : TextSince mem s' nm since :=
  have ⟨_, _, ⟨n, count, _⟩, _⟩ := from_
  from_.of_rests_kept rel (call_kept laws ⟨n, count⟩ run) rel' waited

end TcpTop
