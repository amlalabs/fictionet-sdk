import TcpLayer.Effect.Stream.WriteSendAt
import TcpLayer.Effect.User.SendRefusal
import TcpLayer.Lemmas.Calls.PastListen
import TcpLayer.Lemmas.Data.Send.FreeRunsLeft
import TcpLayer.Lemmas.Data.Send.WriteTaken
import TcpLayer.Top.Answers.Send
import TcpLayer.Top.Calls.NameOver
import TcpLayer.Top.Calls.RowTakesSend
import TcpLayer.Top.Calls.Status

/-! # What TCP's send reads and calls say against its RFC log

Boundary facts for `row_takes_send`, `send_room`, `status`, and `write_send_at`, stated purely over
`TcpRel` and RFC log predicates so stack proofs never inspect internal row or ring fields. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls Machines.Storage
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin TcpLayerAcceptance TcpLayerRowAsLog
open fictionet_interface_streams.tcp (TcpName TcpError TcpState)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {nm : TcpName}
  {row : conn.Conn Bf Rn}

/-- A row that takes a SEND has no FIN to send, and is past LISTEN. -/
private theorem fin_of_accepts (accepts : TcpEffect.sendRefusal row = none) :
    row.incarnation.send.fin = .None ∧ (row.incarnation.state = .SynSent ∨ row.incarnation.state = .SynReceived ∨
      row.incarnation.state = .Established ∨ row.incarnation.state = .CloseWait) := by
  unfold TcpEffect.sendRefusal at accepts
  cases fin : row.incarnation.send.fin <;> cases state : row.incarnation.state <;> simp [fin, state] at accepts ⊢

private theorem open_of_accepts (accepts : TcpEffect.sendRefusal row = none) :
    row.incarnation.state ≠ .Closed ∧ row.incarnation.state ≠ .Listen := by
  rcases (fin_of_accepts accepts).2 with at_ | at_ | at_ | at_ <;> rw [at_] <;> exact ⟨nofun, nofun⟩

private theorem TakesSend.accepts (takes : TakesSend (bufLaw laws) row) : TcpEffect.sendRefusal row = none := by
  unfold TcpEffect.sendRefusal
  rw [takes.fin]
  rcases takes.state with at_ | at_ | at_ | at_ <;> rw [at_]

/-- What `row_takes_send` answers of the row it reads. -/
private theorem takes_of_asked {takes : Bool}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (asked : stream.Tcp.row_takes_send mem s nm.row = ok takes) : takes = true ↔ TakesSend (bufLaw laws) row := by
  obtain ⟨_, asked', yes⟩ := row_takes_send_iff laws read
  obtain rfl := Library.ok_inj (asked.symm.trans asked')
  simpa using yes

/-- The connection of a row that takes a SEND is not over in any reading, and its user did not end it. -/
private theorem going_of_accepts (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (owned : TcpEffect.ownsName row nm.generation) (accepts : TcpEffect.sendRefusal row = none)
    (ds : Nat → List (Inc Msg)) (reads : HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0
      tcpEndpointConfig (toHostLog (project l)) ds (tcpCookieTags cookieKey)) (c : Inc Msg) (log : List (Ev Msg))
    (now : current (ds (tcpNameId nm)) (subLog (tcpNameId nm) (toHostLog (project l))).length = some (c, log)) :
    ended (proj (entries log)) = false ∧ userEndedLog log = false := by
  obtain ⟨-, -, all⟩ := open_row_core rel read owned.1 (open_of_accepts accepts).1
  obtain ⟨_, _, now', going, -, -, closed, -, noEnd⟩ := all ds reads
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (now.symm.trans now'))
  exact ⟨going, userEnded_false_of_open (fin_of_accepts accepts).1 closed (noEnd owned.2)⟩

/-- The send buffer of the row of `nm` has the octets of the place. -/
private theorem size_of_named (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (owned : TcpEffect.ownsName row nm.generation) :
    TcpLayerAnswers.sendSize row = ((config.after l).places (tcpNameId nm)).send_bytes.val := by
  rw [show tcpNameId nm = slotRecordId nm.row row by unfold slotRecordId; rw [owned.1]]
  have ⟨wf, _, size⟩ := row_wf_of_rel rel read owned.2
  exact wf.stored.symm.trans size

/-- A full send buffer: the octets given to SEND are as many past those acknowledged as it holds. -/
private theorem full_log (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (owned : TcpEffect.ownsName row nm.generation) (accepts : TcpEffect.sendRefusal row = none)
    (full : TcpLayerAnswers.sendSize row ≤ row.send_buffer.len.val) :
    ConnectionLog config key cookieKey deviceMtu l nm fun c log =>
      ((config.after l).places (tcpNameId nm)).send_bytes.val + ackedStreamOffset c.agreed (proj (entries log)) ≤
        written (entries log) :=
  open_connectionLog rel read owned.1 (open_of_accepts accepts).1 fun _ _ _ _ _ _ _ _ _ queued _ => by
    have := (queued (fin_of_accepts accepts).1 (open_of_accepts accepts).2).1
    have := size_of_named rel read owned
    omega

/-- The connection of a row that refuses a SEND takes no data: it listens, it is over, or its user closed it. -/
private theorem no_data_of_refusal (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (named : row.generation = nm.generation) (numbered : nm.generation ≠ 0#u64)
    (refuses : TcpEffect.sendRefusal row ≠ none) :
    ConnectionLog config key cookieKey deviceMtu l nm fun _ log => ¬ takesDataLog log := by
  by_cases listens_ : row.incarnation.state = .Listen
  · have open_ : row.incarnation.state ≠ .Closed := by rw [listens_]; nofun
    have inNames := (open_row_core rel read named open_).1
    refine open_connectionLog rel read named open_ fun _ _ _ reads now going state _ _ _ _ takes => ?_
    obtain ⟨inside, rfl⟩ := current_is_last (reads.1 _ inNames) now
    obtain ⟨_, -, -, ok⟩ := (reads.1 _ inNames).2.2.2.2.2.2.2.2 _ inside
    unfold StateReads at state
    rw [listens_] at state
    have past := takes.1
    unfold pastListenLog at past
    rw [no_peerSyn state.1, Bool.false_or] at past
    exact nomatch past.symm.trans (no_active_open ok.user_calls_state going state.2)
  refine (NameShut.log rel (row_named rel read named numbered) fun other slot _ => ?_).mono fun _ _ over takes =>
    over.elim (fun is => nomatch takes.2.1.symm.trans is) fun is => nomatch takes.2.2.symm.trans is
  obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans slot.choose_spec.2.2))
  by_cases closed : row.incarnation.state = .Closed
  · exact .inl closed
  refine .inr ⟨listens_, fun none_ => refuses ?_⟩
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨_, own, rows, -⟩ := base.witness
  obtain ⟨_, active, -⟩ := active_of_open rows.rows slot closed
  have four : HasFourTuple row.state := by
    change HasFourTuple row.incarnation.state
    cases at_ : row.incarnation.state <;> trivial
  exact ((TcpLayerAnswers.send_connected own rows.rows active four).2 none_).1

/-- A row that would run past the last sequence number: the octets acknowledged and its buffer reach it. -/
private theorem positions_log (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (owned : TcpEffect.ownsName row nm.generation) (accepts : TcpEffect.sendRefusal row = none)
    (past : seq.LIMIT.val ≤ row.send.una.val + TcpLayerAnswers.sendSize row + 4 + seq.CYCLE.val) :
    ConnectionLog config key cookieKey deviceMtu l nm fun c log =>
      2 ^ 62 - 3 * 2 ^ 32 - 4 ≤ ackedStreamOffset c.agreed (proj (entries log)) +
        ((config.after l).places (tcpNameId nm)).send_bytes.val := by
  refine open_connectionLog rel read owned.1 (open_of_accepts accepts).1 fun _ _ _ _ _ _ _ _ _ queued _ => ?_
  have start := (queued (fin_of_accepts accepts).1 (open_of_accepts accepts).2).2
  have size := size_of_named rel read owned
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨_, -, rows, -⟩ := base.witness
  exact size ▸ TcpLayerAnswers.positions_used start (rows.rows.iss_lt nm.row row
    (slotSome_of_read laws (rows.rows.count_ok.imp fun _ => And.left) read)) past

/-- On an owned row where `row_takes_send = true`, the connection takes data in every RFC reading. -/
theorem row_takes_send_takes_data (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (owns : RowOwnsName mem s nm)
    (asked : stream.Tcp.row_takes_send mem s nm.row = ok true) :
    ConnectionLog config key cookieKey deviceMtu l nm (fun _ log => takesDataLog log) ∧
    ∀ ds, HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (project l)) ds (tcpCookieTags cookieKey) →
      ∀ c log, current (ds (tcpNameId nm)) (subLog (tcpNameId nm) (toHostLog (project l))).length = some (c, log) →
        ended (proj (entries log)) = false ∧ userEndedLog log = false := by
  obtain ⟨-, row, read, owned⟩ := owns
  have accepts := ((takes_of_asked (laws := laws) read asked).mp rfl).accepts
  have inNames := (open_row_core rel read owned.1 (open_of_accepts accepts).1).1
  refine ⟨open_connectionLog rel read owned.1 (open_of_accepts accepts).1
    fun _ _ _ reads now going state _ closed _ noEnd =>
      ⟨pastListen_of_state state (fun begun => ?_) (fin_of_accepts accepts).2, going,
        userEnded_false_of_open (fin_of_accepts accepts).1 closed (noEnd owned.2)⟩,
    going_of_accepts rel read owned accepts⟩
  obtain ⟨inside, rfl⟩ := current_is_last (reads.1 _ inNames) now
  obtain ⟨_, -, -, trace⟩ := (reads.1 _ inNames).2.2.2.2.2.2.2.2 _ inside
  refine Bool.or_eq_true _ _ |>.mpr ((TcpLayerCalls.past_listen_of_phase trace begun).imp id ?_)
  exact fun ⟨_, _, _, _, asked⟩ => List.any_eq_true.mpr ⟨_, asked, rfl⟩

/-- On an owned row where `row_takes_send = true` and `send_room` gives no room, the send buffer is
full in the RFC log (`config.send_bytes + ackedStreamOffset ≤ written`). -/
theorem send_room_full_log (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (owns : RowOwnsName mem s nm)
    (asked : stream.Tcp.row_takes_send mem s nm.row = ok true)
    {runs : Option (Slice U8 × Slice U8)} {back : Option (Slice U8 × Slice U8) → Tcp M Bf Rn Rw Ow}
    (room : stream.Tcp.send_room mem s nm = ok (runs, back))
    (empty : runs = none ∨ ∃ a b, runs = some (a, b) ∧ a.length = 0) :
    ConnectionLog config key cookieKey deviceMtu l nm fun c log =>
      ((config.after l).places (tcpNameId nm)).send_bytes.val + ackedStreamOffset c.agreed (proj (entries log)) ≤
        written (entries log) := by
  obtain ⟨-, row, read, owned⟩ := owns
  have accepts := ((takes_of_asked (laws := laws) read asked).mp rfl).accepts
  have wf := (row_wf_of_rel rel read owned.2).1
  obtain ⟨_, _, named, -, holds, -⟩ := TcpLayerTopDataSendRoom.named_mut_spec mem laws s nm
  obtain rfl := holds row read (open_of_accepts accepts).1 owned
  refine full_log rel read owned accepts ?_
  cases (TcpEffect.send_room_effect mem s nm runs back).mp room with
  | missing none_ => exact nomatch (Library.ok_pair_inj (named.symm.trans none_)).1
  | live some_ free =>
    obtain rfl := Option.some.inj (Library.ok_pair_inj (named.symm.trans some_)).1
    have lent := TcpLayerTopDataSendRoom.free_runs_size (bufLaw laws) wf free
    unfold TcpLayerAnswers.sendSize
    rcases empty with rfl | ⟨_, _, rfl, none_⟩
    · dsimp only at lent; omega
    · exact absurd none_ (Nat.ne_of_gt lent.1)

/-- On an owned row where `status` is `none`, the connection is CLOSED and ended in the RFC log. -/
theorem status_none_closed_log (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (owns : RowOwnsName mem s nm) (none_ : stream.Tcp.status mem s nm = ok none) :
    ConnectionLog config key cookieKey deviceMtu l nm fun _ log => ended (proj (entries log)) = true := by
  obtain ⟨numbered, row, read, owned⟩ := owns
  refine closed_connectionLog rel read owned.1 numbered (by_contra fun open_ => ?_)
  obtain ⟨_, run, _⟩ := status_live read owned open_ (row_wf_of_rel rel read owned.2).1.sized.2.1
  cases Library.ok_inj (run.symm.trans none_)

/-- What `write_send_at` does on a row the user holds: it refuses, the positions are used up, or it takes what fits. -/
private theorem write_send_at_cases (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (held : row.orphaned = false) {now : U64} {data : Slice U8} {answer : core.result.Result Usize TcpError}
    {s' : Tcp M Bf Rn Rw Ow} (ran : stream.Tcp.write_send_at mem s now nm.row data = ok (answer, s')) :
    ((∃ e, answer = .Err e) ∧ (TcpEffect.sendRefusal row ≠ none ∨ TcpEffect.sendRefusal row = none ∧
      seq.LIMIT.val ≤ row.send.una.val + TcpLayerAnswers.sendSize row + 4 + seq.CYCLE.val)) ∨
    TcpEffect.sendRefusal row = none ∧ ∃ count ring, answer = .Ok count ∧
      count.val = min data.length (TcpLayerAnswers.sendSize row - row.send_buffer.len.val) ∧
      ring.size.val = TcpLayerAnswers.sendSize row ∧
      ring.len.val = row.send_buffer.len.val + count.val ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows nm.row =
        ok (some (TcpEffect.plainRow row count ring)) := by
  obtain ⟨found, back, again, place⟩ := laws.rows.1 s.rows nm.row
  obtain rfl : found = some row := Library.ok_inj (again.symm.trans read)
  have wf := (row_wf_of_rel rel read held).1
  cases refusal : TcpEffect.sendRefusal row with
  | some why =>
    obtain ⟨told, says_⟩ : ∃ told, tcp_error_of why = ok told := by
      rw [TcpEffect.tcp_error_of_eq]; cases why <;> exact ⟨_, rfl⟩
    exact .inl ⟨⟨_, (Library.ok_pair_inj (ran.symm.trans
      (TcpEffect.write_send_at_refused mem s _ _ data place held refusal says_))).1⟩, .inl nofun⟩
  | none =>
    obtain ⟨past, limit, within⟩ := TcpLayerTopDataUser.user_send_past_limit_spec (bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst)
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row
    cases past with
    | true =>
      exact .inl ⟨⟨_, (Library.ok_pair_inj (ran.symm.trans
        (TcpEffect.write_send_at_past mem s _ _ data place held refusal limit))).1⟩,
        .inr ⟨rfl, Nat.not_lt.mp fun below => nomatch within.mpr below⟩⟩
    | false =>
      obtain ⟨count, ring, wrote, -, kept, took, -, len, -⟩ :=
        TcpLayerTopDataRing.ring_write_spec (bufLaw laws) row.send_buffer data wf
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans
        (TcpEffect.write_send_at_taken mem s _ _ data place held refusal limit wrote))
      exact .inr ⟨rfl, count, ring, rfl, took, kept, len,
        ((laws.rows.2.1 _ _ _ _ place _).2 nm.row).trans (ite_eq_left rfl)⟩

/-- What `write_send_at` returning `Ok count` on an owned row guarantees: `count ≤ data.length`,
before the call the connection was not ended in any reading, and after the step if
`count < data.length` the send buffer is full in the RFC log (`BufferFull`). -/
theorem write_send_at_ok_log (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (owns : RowOwnsName mem s nm) {now : U64} {data : Slice U8} {count : Usize}
    {s' : Tcp M Bf Rn Rw Ow}
    (ran : stream.Tcp.write_send_at mem s now nm.row data = ok (.Ok count, s')) :
    count.val ≤ data.length ∧
    (∀ ds, HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (project l)) ds (tcpCookieTags cookieKey) →
      ∀ c log, current (ds (tcpNameId nm)) (subLog (tcpNameId nm) (toHostLog (project l))).length = some (c, log) →
        ended (proj (entries log)) = false ∧ userEndedLog log = false) ∧
    (∀ {l' h'}, TcpRel mem laws config key cookieKey deviceMtu s' l' h' →
      count.val < data.length →
      ConnectionLog config key cookieKey deviceMtu l' nm fun c log =>
        ((config.after l').places (tcpNameId nm)).send_bytes.val + ackedStreamOffset c.agreed (proj (entries log)) ≤
          written (entries log)) := by
  obtain ⟨-, row, read, owned⟩ := owns
  rcases write_send_at_cases rel read owned.2 ran with ⟨⟨_, err⟩, -⟩ | ⟨accepts, _, _, is, took, kept, len, after⟩
  · cases err
  obtain rfl := core.result.Result.Ok.inj is
  refine ⟨by omega, going_of_accepts rel read owned accepts, fun rel' short => ?_⟩
  exact full_log rel' after owned accepts (by dsimp only [TcpLayerAnswers.sendSize, TcpEffect.plainRow] at *; omega)

/-- `write_send_at` takes as many octets as fit in the send buffer behind those that `status` counts there. -/
theorem write_send_at_fills (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (owns : RowOwnsName mem s nm) {now : U64}
    {data : Slice U8} {count : Usize} {s' : Tcp M Bf Rn Rw Ow} (ran : stream.Tcp.write_send_at mem s now nm.row data = ok (.Ok count, s')) :
    ∃ status, stream.Tcp.status mem s nm = ok (some status) ∧
      count.val = min data.length (((config.after l).places (tcpNameId nm)).send_bytes.val - status.queued.val) := by
  obtain ⟨-, row, read, owned⟩ := owns
  rcases write_send_at_cases rel read owned.2 ran with ⟨⟨_, err⟩, -⟩ | ⟨accepts, _, _, is, took, -⟩
  · cases err
  obtain rfl := core.result.Result.Ok.inj is
  obtain ⟨status, asked, said, -⟩ := status_live read owned (open_of_accepts accepts).1 (row_wf_of_rel rel read owned.2).1.sized.2.1
  exact ⟨status, asked, by rw [took, size_of_named rel read owned, said.queued]⟩

/-- When `write_send_at` refuses on an owned row, either the connection takes no
data in the RFC log (`TakesNoData`), or it has reached the sequence-position limit
(`PositionsUsed`). -/
theorem write_send_at_err_refused (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (owns : RowOwnsName mem s nm)
    {now : U64} {data : Slice U8} {e : TcpError} {s' : Tcp M Bf Rn Rw Ow}
    (ran : stream.Tcp.write_send_at mem s now nm.row data = ok (.Err e, s')) :
    (ConnectionLog config key cookieKey deviceMtu l nm fun _ log => ¬ takesDataLog log) ∨
    (ConnectionLog config key cookieKey deviceMtu l nm fun c log =>
      2 ^ 62 - 3 * 2 ^ 32 - 4 ≤ ackedStreamOffset c.agreed (proj (entries log)) +
        ((config.after l).places (tcpNameId nm)).send_bytes.val) := by
  obtain ⟨numbered, row, read, owned⟩ := owns
  rcases write_send_at_cases rel read owned.2 ran with ⟨-, refuses | ⟨accepts, past⟩⟩ | ⟨-, _, _, ok_, -⟩
  · exact .inl (no_data_of_refusal rel read owned.1 numbered refuses)
  · exact .inr (positions_log rel read owned accepts past)
  · cases ok_

/-- When `row_takes_send = false` on an owned row, the connection takes no data in the RFC log
(`TakesNoData`), or it has reached the sequence-position limit (`PositionsUsed`). -/
theorem row_takes_send_false_refused (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (owns : RowOwnsName mem s nm) (asked : stream.Tcp.row_takes_send mem s nm.row = ok false) :
    (ConnectionLog config key cookieKey deviceMtu l nm fun _ log => ¬ takesDataLog log) ∨
    (ConnectionLog config key cookieKey deviceMtu l nm fun c log =>
      2 ^ 62 - 3 * 2 ^ 32 - 4 ≤ ackedStreamOffset c.agreed (proj (entries log)) +
        ((config.after l).places (tcpNameId nm)).send_bytes.val) := by
  obtain ⟨numbered, row, read, owned⟩ := owns
  by_cases accepts : TcpEffect.sendRefusal row = none
  · refine .inr (positions_log rel read owned accepts (Nat.not_lt.mp fun below => ?_))
    obtain ⟨fin, state⟩ := fin_of_accepts accepts
    exact nomatch (takes_of_asked (laws := laws) read asked).mpr ⟨state, fin, below⟩
  · exact .inl (no_data_of_refusal rel read owned.1 numbered accepts)

end TcpTop
