import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsConn
import TcpLayer.Top.Calls.FailedV6
import TcpLayer.Top.Join.OpenOthers
import TcpLayer.Top.Join.ResolutionHost.Calls
import TcpLayer.Lemmas.Walk
import TcpLayer.Effect.Tcp.PullReport
import TcpLayer.Effect.Tcp.LayerUnblocked
import CoreProofs.Lemmas.Loop.Admissible
import TcpLayer.Effect.Tcp.HostCall
import TcpLayer.Effect.Tcp.HostOpenPassive
import TcpLayer.Effect.Tcp.FlushRowReset
import TcpLayer.Effect.Tcp.OweWithTs

/-! # Which rows a call of the TCP layer leaves alone

Each call writes back at most the row it names. The calls that walk all rows, a report
pulled, a failed IPv6 lookup and the end of a deferral, write fields SEND does not read. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp
open TcpLayerTopInv (TcpStorageLaws bufLaw)

set_option autoImplicit false

namespace StackGlue.Poll

variable {M B E C O : Type} {mem : memory.Memory M B E C O}
local notation "Host" => Tcp M B E C O
local notation "RowsOps" => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- The row at `slot`, if there is one, is the same connection to SEND after the call. `dialed`: an active OPEN of
another row was taken. -/
def TcpRowSendKept (mem : memory.Memory M B E C O) (slot : Usize) (before after : Tcp M B E C O)
    (dialed : Bool := false) : Prop :=
  ∀ row, (mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst).row before.rows slot = ok (some row) →
    ∃ row', (mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst).row after.rows slot = ok (some row') ∧
      TcpConnSendKept row row' dialed

variable {dialed : Bool}

theorem TcpRowSendKept.of_rows {slot : Usize} {before after : Host} (same : after.rows = before.rows) :
    TcpRowSendKept mem slot before after dialed :=
  fun row read => ⟨row, same ▸ read, .refl row⟩

theorem TcpRowSendKept.refl (slot : Usize) (host : Host) : TcpRowSendKept mem slot host host dialed := .of_rows rfl

theorem TcpRowSendKept.trans {slot : Usize} {a b c : Host} (first : TcpRowSendKept mem slot a b dialed)
    (second : TcpRowSendKept mem slot b c dialed) : TcpRowSendKept mem slot a c dialed := by
  intro row read
  obtain ⟨_, read, one⟩ := first row read
  obtain ⟨_, read, two⟩ := second _ read
  exact ⟨_, read, one.trans two⟩

theorem TcpRowSendKept.any {slot : Usize} {a b : Host} (kept : TcpRowSendKept mem slot a b) :
    TcpRowSendKept mem slot a b dialed := fun row read =>
  (kept row read).imp fun _ ⟨now, same⟩ => ⟨now, { same with reset := fun _ => same.reset rfl }⟩

/-- Taking resets leaves the rows as they are to SEND. -/
theorem TcpRowSendKept.of_taken {slot : Usize} {before after : Host}
    (taken : TcpLayerTier1.ResetsTaken mem before after) : TcpRowSendKept mem slot before after true := by
  intro row read
  rcases taken.row slot with same | ⟨_, prior, now⟩
  · exact ⟨row, same.trans read, .refl row⟩
  · cases Library.ok_inj (prior.symm.trans read)
    exact ⟨_, now, rfl, rfl, rfl, rfl, rfl, rfl, rfl, nofun⟩

theorem TcpRowSendKept.of_vacant (laws : TcpStorageLaws mem) {slot at_ : Usize} {before after : Host}
    {back : Option (conn.Conn B E) → C} (select : (RowsOps).row_mut before.rows at_ = ok (none, back))
    (written : after.rows = back none) : TcpRowSendKept mem slot before after dialed :=
  .of_rows (written.trans (laws.rows.2.2.2 _ _ _ select))

/-- The write-back of one row. On another row nothing is asked of what was written. -/
theorem TcpRowSendKept.of_write (laws : TcpStorageLaws mem) {slot at_ : Usize} {before after : Host}
    {old new : conn.Conn B E} {back : Option (conn.Conn B E) → C}
    (select : (RowsOps).row_mut before.rows at_ = ok (some old, back)) (written : after.rows = back (some new))
    (view : slot = at_ → tcpSendView new = tcpSendView old) : TcpRowSendKept mem slot before after dialed := by
  intro row read
  have others := (laws.rows.2.1 before.rows at_ old back select new).2 slot
  by_cases here : slot = at_
  · subst here
    obtain ⟨_, _, seen, edit⟩ := laws.rows.1 before.rows slot
    obtain ⟨same, _⟩ := Library.ok_pair_inj (edit.symm.trans select)
    rw [same] at seen
    obtain rfl := Option.some.inj (Library.ok_inj (seen.symm.trans read))
    exact ⟨new, by rw [written, others, ite_eq_left rfl], .of_view (view rfl)⟩
  · exact ⟨row, by rw [written, others, ite_eq_right here]; exact read, .refl row⟩

/-- The row a call of the application names. -/
def tcpHostCallRow : fictionet_interface_streams.tcp.TcpHostCall → Usize
  | .OpenActive row _ _ _ _ => row
  | .OpenPassive row _ _ => row
  | .SendWritten named _ _ => named.row
  | .ReceiveRead named _ => named.row
  | .Close named => named.row
  | .Release named => named.row
  | .Abort named => named.row
  | .Status named => named.row
  | .Set named _ => named.row

/-- Whether a call is an active OPEN. -/
def tcpHostCallDials : fictionet_interface_streams.tcp.TcpHostCall → Bool
  | .OpenActive .. => true
  | _ => false

/-- Whether an OPEN was taken. -/
def tcpHostNamed : fictionet_interface_streams.tcp.TcpHostAnswer → Bool
  | .Named _ => true
  | _ => false

/-- The last write-back of a run. -/
local macro "wrote " laws:ident view:term : tactic =>
  `(tactic| first | exact .of_rows rfl | exact .of_vacant $laws (by assumption) rfl
                  | exact .of_write $laws (by assumption) rfl $view)

/-- Split the pairs a `bind` left. -/
local macro "read_bind " h:ident : tactic =>
  `(tactic| (have bound := Library.bind_ok_inv $h; obtain ⟨_, _, $h⟩ := bound; split_pairs))

theorem tcpStepClock_rows {host next : Host} {now t : U64} (run : Tcp.step_clock mem host now = ok (t, next)) :
    next.rows = host.rows := by
  rw [TcpLayerStepClock.step_clock_ite] at run
  split at run <;> (obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; rfl)

theorem tcpFlushRowReset_other (laws : TcpStorageLaws mem) {slot at_ : Usize} {host next : Host}
    (other : slot ≠ at_) (flush : Tcp.flush_row_reset mem host at_ = ok next) :
    TcpRowSendKept mem slot host next := by
  cases (TcpLayerFlushRowReset.flush_row_reset_effect mem host at_ next).mp flush with
  | vacant select => exact .of_vacant laws select rfl
  | quiet select _ => exact .of_write laws select rfl (fun _ => rfl)
  | owed select _ owe =>
    obtain ⟨_, _, _, rfl⟩ := TcpEffect.owe_with_ts_frame mem owe
    exact .of_write laws select rfl (fun here => (other here).elim)

theorem tcpHostOpenPassive_other (laws : TcpStorageLaws mem) {slot at_ : Usize} {host next : Host} {port : U16}
    {bound : fictionet_interface_streams.tcp.TcpBound} {answer} (other : slot ≠ at_)
    (run : Tcp.host_open_passive mem host at_ port bound = ok (answer, next)) :
    TcpRowSendKept mem slot host next := by
  cases (TcpLayerHostOpenPassive.host_open_passive_effect mem host at_ port bound answer next).mp run with
  | vacant | refused | busy => exact .refl slot host
  | gone _ _ _ flush _ select =>
    exact (tcpFlushRowReset_other laws other flush).trans (.of_vacant laws select rfl)
  | opened _ _ _ flush _ select _ _ =>
    exact (tcpFlushRowReset_other laws other flush).trans (.of_write laws select rfl (fun here => (other here).elim))
  | failed _ _ _ flush _ select _ _ _ =>
    exact (tcpFlushRowReset_other laws other flush).trans (.of_write laws select rfl (fun here => (other here).elim))

theorem tcpHostOpenActive_other (laws : TcpStorageLaws mem) {slot at_ : Usize} {host next : Host} {now : U64}
    {la ra : addresses.Address} {lp rp : U16} {mtu : U32} {answer} (other : slot ≠ at_)
    (run : Tcp.host_open_active mem host now at_ (la, lp) (ra, rp) mtu = ok (answer, next)) :
    TcpRowSendKept mem slot host next (tcpHostNamed answer) := by
  rcases TcpTop.open_active_rows laws run with
    ⟨⟨_, rfl⟩, same⟩ | ⟨⟨_, rfl⟩, _, _, _, _, _, _, _, -, -, taken, select, -, written, -⟩
  · exact .of_rows same
  · exact (TcpRowSendKept.of_taken taken).trans (.of_write laws select written fun here => (other here).elim)

theorem tcpNamedMut_kept (laws : TcpStorageLaws mem) {slot : Usize} {host : Host}
    {named : fictionet_interface_streams.tcp.TcpName} {held : Option (conn.Conn B E)}
    {back : Option (conn.Conn B E) → Host} (run : stream.Tcp.named_mut mem host named = ok (held, back))
    (new : Option (conn.Conn B E))
    (view : slot = named.row → ∀ row row', held = some row → new = some row' → tcpSendView row' = tcpSendView row) :
    TcpRowSendKept mem slot host (back new) := by
  cases (TcpEffect.named_mut_effect mem host named held back).mp run with
  | missing select => exact .of_vacant laws select rfl
  | stale select _ => exact .of_write laws select rfl (fun _ => rfl)
  | live select _ =>
    cases new with
    | none => exact .of_write laws select rfl (fun _ => rfl)
    | some row' => exact .of_write laws select rfl (fun here => view here _ _ rfl rfl)

/-- A call of the application leaves every other row as it was, but for the resets that an active OPEN takes. -/
theorem tcpHostCall_other (laws : TcpStorageLaws mem) {slot : Usize} {host next : Host} {now : U64}
    {call : fictionet_interface_streams.tcp.TcpHostCall} {answer} (other : slot ≠ tcpHostCallRow call)
    (run : Tcp.host_call mem host now call = ok (answer, next)) :
    TcpRowSendKept mem slot host next (tcpHostCallDials call && tcpHostNamed answer) := by
  rw [TcpEffect.Tcp.host_call_eq] at run
  obtain ⟨⟨_, stepped⟩, clock, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  refine TcpRowSendKept.trans (.of_rows (tcpStepClock_rows clock)) ?_
  cases call <;> dsimp only at run
  case OpenActive => exact tcpHostOpenActive_other laws other run
  case OpenPassive => exact tcpHostOpenPassive_other laws other run
  case SendWritten =>
    rw [TcpEffect.Tcp.host_send_eq] at run
    repeat' (first
      | (obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; wrote laws (fun here => (other here).elim))
      | (read_bind run)
      | (simp only [uncurry_apply_pair] at run)
      | (split at run))
  case ReceiveRead =>
    rw [TcpEffect.Tcp.host_receive_eq] at run
    repeat' (first
      | (obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; wrote laws (fun here => (other here).elim))
      | (read_bind run)
      | (simp only [uncurry_apply_pair] at run)
      | (split at run))
  case Close =>
    rw [TcpEffect.Tcp.host_close_eq] at run
    repeat' (first
      | (obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; wrote laws (fun here => (other here).elim))
      | (read_bind run)
      | (simp only [uncurry_apply_pair] at run)
      | (split at run))
  case Release =>
    rw [TcpEffect.Tcp.host_release_eq] at run
    obtain ⟨⟨held, _⟩, named, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    cases held with
    | none =>
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      exact tcpNamedMut_kept laws named none (fun here => (other here).elim)
    | some row =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      exact (tcpNamedMut_kept laws named _ (fun here => (other here).elim)).trans (.of_rows rfl)
  case Abort =>
    rw [TcpEffect.Tcp.host_abort_eq] at run
    repeat' (first
      | (obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; wrote laws (fun here => (other here).elim))
      | (read_bind run)
      | (simp only [uncurry_apply_pair] at run)
      | (split at run))
  case Status =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact .refl _ _
  case Set =>
    rw [TcpEffect.Tcp.host_set_eq] at run
    repeat' (first
      | (obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; wrote laws (fun here => (other here).elim))
      | (read_bind run)
      | (simp only [uncurry_apply_pair] at run)
      | (split at run))

/-- RECEIVE leaves every row as it was to SEND, its own too. -/
theorem tcpHostCall_receive (laws : TcpStorageLaws mem) (slot : Usize) {host next : Host} {now : U64}
    {named : fictionet_interface_streams.tcp.TcpName} {count : Usize} {answer}
    (run : Tcp.host_call mem host now (.ReceiveRead named count) = ok (answer, next)) :
    TcpRowSendKept mem slot host next := by
  rw [TcpEffect.Tcp.host_call_eq] at run
  obtain ⟨⟨_, stepped⟩, clock, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair, TcpEffect.Tcp.host_receive_eq] at run
  refine TcpRowSendKept.trans (.of_rows (tcpStepClock_rows clock)) ?_
  obtain ⟨⟨held, _⟩, select, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases held with
  | none =>
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact .of_vacant laws select rfl
  | some row =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, consumed, run⟩ := Library.bind_ok_inv run
        obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
        exact .of_write laws select rfl (fun _ => (consume_keeps_send consumed).trans rfl)
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
        exact .of_write laws select rfl (fun _ => rfl)
    · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      exact .of_write laws select rfl (fun _ => rfl)

/-- SET leaves every row as it was to SEND, its own too. -/
theorem tcpHostCall_set (laws : TcpStorageLaws mem) (slot : Usize) {host next : Host} {now : U64}
    {named : fictionet_interface_streams.tcp.TcpName} {setting : fictionet_interface_streams.tcp.TcpSetting}
    {answer} (run : Tcp.host_call mem host now (.Set named setting) = ok (answer, next)) :
    TcpRowSendKept mem slot host next := by
  rw [TcpEffect.Tcp.host_call_eq] at run
  obtain ⟨⟨_, stepped⟩, clock, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair, TcpEffect.Tcp.host_set_eq] at run
  refine TcpRowSendKept.trans (.of_rows (tcpStepClock_rows clock)) ?_
  obtain ⟨⟨held, _⟩, select, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases held with
  | none =>
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact .of_vacant laws select rfl
  | some row =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      exact .of_write laws select rfl (fun _ => rfl)
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, applied, run⟩ := Library.bind_ok_inv run
      have kept := apply_setting_keeps_send applied
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
        exact .of_write laws select rfl (fun _ => kept.trans rfl)
      · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
        exact .of_write laws select rfl (fun _ => kept.trans rfl)

/-- A passive OPEN on a connection that takes data is refused, and writes no row. -/
theorem tcpHostCall_openPassive_sending {laws : TcpStorageLaws mem} {slot : Usize} {host next : Host} {now : U64}
    {row : conn.Conn B E} {port : U16} {bound : fictionet_interface_streams.tcp.TcpBound} {answer}
    (read : (RowsOps).row host.rows slot = ok (some row)) (sending : TcpTop.TakesSend (bufLaw laws) row)
    (run : Tcp.host_call mem host now (.OpenPassive slot port bound) = ok (answer, next)) :
    answer = .Refused .ConnectionAlreadyExists ∧ next.rows = host.rows := by
  rw [TcpEffect.Tcp.host_call_eq] at run
  obtain ⟨⟨_, stepped⟩, clock, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  have rows := tcpStepClock_rows clock
  have refusal : user.Conn.open_passive_refusal row = ok (some .ConnectionAlreadyExists) := by
    rw [TcpEffect.open_passive_refusal_eq]
    unfold TcpEffect.openPassiveRefusal
    rcases sending.state with state | state | state | state <;> rw [state]
  unfold Tcp.host_open_passive at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  rw [rows, read, Std.bind_ok] at run
  simp only [core.option.Option.is_none, refusal, Std.bind_ok] at run
  obtain ⟨_, named, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  have value : tcp_error_of user.CallError.ConnectionAlreadyExists =
      ok fictionet_interface_streams.tcp.TcpError.ConnectionAlreadyExists := rfl
  obtain rfl := Library.ok_inj (value.symm.trans named)
  exact ⟨rfl, rows⟩

theorem tcpPullReportLoop_kept (laws : TcpStorageLaws mem) (slot count : Usize) (owed : Bool) :
    ∀ (rows : C) (at_ : Usize) out,
      Tcp.pull_report_loop mem rows owed count at_ = ok out →
      ∀ before : Host, before.rows = rows → TcpRowSendKept mem slot before { before with rows := out.2.1 } := by
  apply Tcp.pull_report_loop.fixpoint_induct mem owed count
    (motive := fun loop => ∀ rows at_ out, loop rows at_ = ok out →
      ∀ before : Host, before.rows = rows → TcpRowSendKept mem slot before { before with rows := out.2.1 })
  · exact Loop.answers_admissible2 _
  · intro loop ih rows at_ out run before same
    dsimp only at run
    split at run
    · obtain ⟨⟨held, back⟩, select, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      rw [← same] at select
      cases held with
      | none =>
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        have one : TcpRowSendKept mem slot before { before with rows := back none } :=
          .of_vacant laws select rfl
        exact one.trans (ih _ _ _ run { before with rows := back none } rfl)
      | some row =>
        dsimp only at run
        split at run
        · obtain ⟨⟨report, next⟩, taken, run⟩ := Library.bind_ok_inv run
          simp only [uncurry_apply_pair] at run
          have one : TcpRowSendKept mem slot before { before with rows := back (some next) } :=
            .of_write laws select rfl (fun _ => take_report_keeps_send taken)
          cases report with
          | none =>
            obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
            exact one.trans (ih _ _ _ run { before with rows := back (some next) } rfl)
          | some report =>
            obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
            obtain rfl := Library.ok_inj run
            exact one
        · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          have one : TcpRowSendKept mem slot before { before with rows := back (some row) } :=
            .of_write laws select rfl (fun _ => rfl)
          exact one.trans (ih _ _ _ run { before with rows := back (some row) } rfl)
    · obtain rfl := Library.ok_inj run
      subst same
      exact .of_rows rfl

local notation "TcpPull" =>
  Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull

/-- A report pulled leaves every row as it was to SEND. -/
theorem tcpPull_kept (laws : TcpStorageLaws mem) (slot : Usize) {host next : Host} {now : U64} {answer}
    (run : TcpPull mem host now = ok (answer, next)) : TcpRowSendKept mem slot host next := by
  unfold Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull at run
  obtain ⟨ticked, tick, run⟩ := Library.bind_ok_inv run
  have moved : TcpRowSendKept mem slot host ticked := by
    split at tick
    · obtain ⟨_, clock, same⟩ := Library.bind_ok_inv tick
      cases Library.ok_inj same
      exact .of_rows (tcpStepClock_rows clock)
    · cases Library.ok_inj tick
      exact .refl _ _
  refine moved.trans ?_
  split at run
  · unfold Tcp.pull_report_at at run
    obtain ⟨⟨_, stepped⟩, clock, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair, TcpEffect.Tcp.pull_report_eq] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _, _⟩, loop, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    refine (TcpRowSendKept.of_rows (tcpStepClock_rows clock)).trans ?_
    exact (tcpPullReportLoop_kept laws slot _ _ _ _ _ loop stepped rfl).trans (.of_rows rfl)
  · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact .refl _ _

/-- A failed IPv6 lookup leaves every row as it was to SEND. -/
theorem tcpFailedV6_kept (laws : TcpStorageLaws mem) (slot : Usize) {host next : Host} {now : U64} {token : U128}
    (run : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6 mem host now token = ok next) :
    TcpRowSendKept mem slot host next := by
  intro row read
  have after := (TcpLayerTop.failed_v6_rows laws.rows run).2 slot
  erw [read, Std.bind_ok] at after
  refine ⟨_, after, .of_view ?_⟩
  dsimp only
  split <;> rfl

/-- The end of a deferral leaves every row as it was to SEND. -/
theorem tcpUnblocked_kept (laws : TcpStorageLaws mem) (slot : Usize) {host next : Host}
    (run : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem host = ok next) :
    TcpRowSendKept mem slot host next := by
  rw [TcpEffect.Tcp.layer_unblocked_eq] at run
  split at run
  · unfold Tcp.clear_deferred at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    swap
    · obtain rfl := Library.ok_inj run
      exact .of_rows rfl
    obtain ⟨count, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨rows, loop, run⟩ := Library.bind_ok_inv run
    obtain rfl := Library.ok_inj run
    have walked := (TcpEffect.clear_deferred_loop_effect mem _ _ _ _).mp loop
    suffices key : ∀ i first last, Loop.LoopFold count (TcpEffect.ClearDeferredStep mem) i first last →
        ∀ before : Host, before.rows = first → TcpRowSendKept mem slot before { before with rows := last } by
      exact (key _ _ _ walked host rfl).trans (.of_rows rfl)
    intro i first last fold
    induction fold with
    | done _ => rintro before rfl; exact .of_rows rfl
    | step _ one _ _ ih =>
      rintro before rfl
      cases one with
      | @read held back select =>
        have first : TcpRowSendKept mem slot before
            { before with rows := back (held.map TcpEffect.clearDeferredRow) } := by
          cases held with
          | none => exact .of_vacant laws select rfl
          | some row => exact .of_write laws select rfl (fun _ => clearDeferredRow_keeps_send row)
        exact first.trans (ih { before with rows := back (held.map TcpEffect.clearDeferredRow) } rfl)
  · obtain rfl := Library.ok_inj run
    exact .refl _ _

end StackGlue.Poll
