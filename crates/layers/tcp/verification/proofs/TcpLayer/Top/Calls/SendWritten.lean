import TcpLayer.Effect.Output.TextUntimed
import TcpLayer.Effect.Tcp.HostCall
import TcpLayer.Effect.Tcp.HostSend
import TcpLayer.Lemmas.Data.User.UserSendDataSpec
import TcpLayer.Top.Calls.RowTakesSend

/-! # What a SEND of octets that lie in the send room does to the host -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp fictionet_interface_streams.tcp
open TcpLayerStepClock (effNow)
open TcpLayerTopInv (TcpStorageLaws RingWf bufLaw)

set_option autoImplicit false

namespace TcpTop

/-- The row's moment is not before `now`. -/
def notBefore {B E : Type} (row : conn.Conn B E) (now : U64) : conn.Conn B E :=
  { row with now := if now > row.now then now else row.now }

/-- The answer to a SEND of `count` octets, and the row after it. It is taken exactly when the row takes a SEND and
has room for the count. -/
inductive SendAnswered {B E : Type} {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (law : PoolProofs.Lawful bR bM) (row : conn.Conn B E) (now : U64) (count : Usize) : TcpHostAnswer → conn.Conn B E → Prop
  | taken {len : Usize} (takes : TakesSend law row)
      (room : count.val ≤ (law.view row.send_buffer.storage).length - row.send_buffer.len.val)
      (counted : len.val = row.send_buffer.len.val + count.val) :
      SendAnswered law row now count .Taken (TcpEffect.plainRow (notBefore row now) count { row.send_buffer with len })
  | refused {why : TcpError} (no : ¬ (TakesSend law row ∧
      count.val ≤ (law.view row.send_buffer.storage).length - row.send_buffer.len.val)) :
      SendAnswered law row now count (.Refused why) (notBefore row now)

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
local notation "RowsOps" => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- A SEND by the row's own name returns. It moves the host's clock on, and changes that row only. -/
theorem send_written_returns (laws : TcpStorageLaws mem) {host : Tcp M Bf Rn Rw Ow} {nm : TcpName} {row : conn.Conn Bf Rn}
    (wf : RingWf (bufLaw laws) row.send_buffer) (read : (RowsOps).row host.rows nm.row = ok (some row))
    (owner : TcpEffect.ownsName row nm.generation) (now : U64) (count : Usize) :
    ∃ said next row', Tcp.host_call mem host now (.SendWritten nm count false) = ok (said, next) ∧
      next = { host with text_untimed := next.text_untimed, clock := effNow host now, rows := next.rows } ∧
      (RowsOps).count next.rows = (RowsOps).count host.rows ∧
      (∀ i, (RowsOps).row next.rows i = if i = nm.row then ok (some row') else (RowsOps).row host.rows i) ∧
      SendAnswered (bufLaw laws) row (effNow host now) count said row' := by
  obtain ⟨_, put, again, borrow⟩ := laws.rows.1 host.rows nm.row
  obtain rfl := Library.ok_inj (read.symm.trans again)
  have placed := laws.rows.2.1 host.rows nm.row row put borrow
  have matched : conn.Conn.matches_name mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row nm.generation = ok true := by
    rw [conn.Conn.matches_name_eq, (TcpEffect.matchesName_iff row _).mpr owner]
  have later : (if effNow host now > row.now then ok (effNow host now) else ok row.now : Result U64) =
      ok (notBefore row (effNow host now)).now := by unfold notBefore; split <;> rfl
  obtain ⟨said, row', sent, _, _, _, _, refused, taken⟩ :=
    TcpLayerTopDataUser.user_send_written_spec mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) (notBefore row (effNow host now)) count false wf
  obtain ⟨refusal, asked, accepts, _⟩ := TcpLayerTopDataUser.user_send_refusal_spec (notBefore row (effNow host now))
  have run : Tcp.host_call mem host now (.SendWritten nm count false) = (match (generalizing := false) said with
      | .Ok _ => ok (.Taken, { host with
          clock := effNow host now, rows := put (some row'), text_untimed := host.text_untimed || TcpEffect.textUntimed row' })
      | .Err e => do
        let why ← tcp_error_of e
        ok (.Refused why, { host with clock := effNow host now, rows := put (some row') })) := by
    rw [TcpEffect.Tcp.host_call_eq, TcpLayerStepClock.step_clock_eq, TcpLayerStepClock.stepped_eq, Std.bind_ok]
    simp only [uncurry_apply_pair, TcpEffect.Tcp.host_send_eq, borrow, Std.bind_ok, matched, ↓reduceIte, later]
    rw [show ({ row with now := (notBefore row (effNow host now)).now } : conn.Conn Bf Rn) = notBefore row (effNow host now)
      from rfl]
    cases said <;> rw [sent, Std.bind_ok]
    case Ok => simp only [uncurry_apply_pair, TcpEffect.text_untimed_eq, Std.bind_ok]
    case Err => rfl
  cases said with
  | Ok _ =>
    obtain ⟨none_, room, sequence, _, buffer, len, _⟩ := taken rfl
    obtain ⟨fin, state⟩ := accepts.mp (Library.ok_inj (asked.symm.trans none_))
    refine ⟨_, _, row', run, rfl, (placed row').1, (placed row').2, ?_⟩
    cases (TcpEffect.send_written_urgent_effect _ _ _ _ _ _ _ _).mp sent with
    | taken _ _ _ _ _ =>
      rw [congrArg (TcpEffect.plainRow (notBefore row (effNow host now)) count) buffer]
      exact .taken ⟨state, fin, sequence⟩ (by rw [wf.stored]; exact room) len
  | Err e =>
    obtain ⟨why, told⟩ : ∃ why, tcp_error_of e = ok why := by cases e <;> exact ⟨_, rfl⟩
    obtain ⟨rfl, because⟩ := refused e rfl
    simp only [told, Std.bind_ok] at run
    refine ⟨_, _, _, run, rfl, (placed _).1, (placed _).2, .refused fun ⟨takes, room⟩ => ?_⟩
    have none_ := accepts.mpr ⟨takes.fin, takes.state⟩
    rw [none_] at asked
    rcases because with some_ | ⟨_, _, past | over⟩
    · cases Library.ok_inj (asked.symm.trans some_)
    · exact Nat.not_lt.mpr past takes.sequence
    · exact Nat.not_lt.mpr (wf.stored ▸ room) over

#print axioms send_written_returns

end TcpTop
