import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec

/-! # Phase 4 (`TcpLayerTopTimersTickTake`): `Tcp.tick_row_for_take` on v2.2

`tick_row_for_take_spec`: the arrival tick of `take_general` reads the row at `at_`,
moves its clock to `max row.now now`, runs `Conn::tick` when the wake is reached (or at
`now = FAR` with a TIME-WAIT deadline at `FAR`), writes the row back, settles a
SYN-RECEIVED row that went back to LISTEN (`settle_listen`), and raises `reports_owed`
/ `advice_owed` from the row.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerTopTimersTickRow (seq_reached_eq)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickTake

/-- Whether a row state is CLOSED. -/
def stateClosed : conn.State → Bool
  | .Closed => true
  | _ => false

/-- Whether a row went from SYN-RECEIVED to LISTEN. -/
def backToListen (before after : conn.State) : Bool :=
  (match before with | .SynReceived => true | _ => false) &&
  (match after with | .Listen => true | _ => false)

/-- The row after the clock step and the tick of `tick_row_for_take`. -/
def TickRun {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64) (row1 : conn.Conn B E) : Prop :=
  let row0 : conn.Conn B E := { row with now := if now > row.now then now else row.now }
  if (row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val) ∨
      (now = seq.FAR ∧ row.incarnation.tw_at_far = true)
  then output.Conn.tick bR bM eR eM row0 now = ok row1
  else row1 = row0

/-- Raising the host's report and advice flags from the ticked row. -/
def raiseFlags {M Bf Rn Rw Ow : Type} (row1 : conn.Conn Bf Rn) (s2 : Tcp M Bf Rn Rw Ow) :
    Tcp M Bf Rn Rw Ow :=
  { s2 with
    reports_owed := row1.reports.pending || s2.reports_owed
    advice_owed := row1.retrans.negative_advice_owed || s2.advice_owed }

private theorem flags_tail {M Bf Rn Rw Ow : Type} (row1 : conn.Conn Bf Rn)
    (s2 : Tcp M Bf Rn Rw Ow) (c : Bool) :
    (do
      let self2 ← if row1.reports.pending = true then ok { s2 with reports_owed := true } else ok s2
      if row1.retrans.negative_advice_owed = true then ok (c, { self2 with advice_owed := true })
      else ok (c, self2) : Result (Bool × Tcp M Bf Rn Rw Ow)) =
      ok (c, raiseFlags row1 s2) := by
  unfold raiseFlags
  cases row1.reports.pending <;> cases row1.retrans.negative_advice_owed <;> simp

theorem tick_row_for_take_spec {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (row row1 : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hrun : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now row1) :
    Tcp.tick_row_for_take mem s at_ now =
      if backToListen row.state row1.state then
        (do
          let (c, s2) ← Tcp.settle_listen mem { s with rows := back (some row1) } at_
          ok (c, raiseFlags row1 s2))
      else ok (stateClosed row1.state, raiseFlags row1 { s with rows := back (some row1) }) := by
  set i : U64 := if now > row.now then now else row.now with hi_def
  have hi : (if now > row.now then (ok now : Result U64) else ok row.now) = ok i := by
    rw [hi_def]; split <;> rfl
  have hrow0 : ∀ x, row.state = x →
      ({ row with incarnation.state := x, now := i } : conn.Conn Bf Rn) = { row with now := i } := by
    intro x hx; rw [← hx]
  have hrow1 : ∀ x, row1.state = x → ({ row1 with incarnation.state := x } : conn.Conn Bf Rn) = row1 := by
    intro x hx; rw [← hx]
  have hstep : (if decide (row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val) = true
      then output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := i } now
      else if ((now = seq.FAR) && row.incarnation.tw_at_far) = true
        then output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := i } now
        else ok { row with now := i }) = ok row1 := by
    unfold TickRun at hrun
    rw [← hi_def] at hrun
    by_cases hw : row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val
    · simp only [hw, or_true, true_or, ↓reduceIte] at hrun
      simp only [hw, decide_true, ↓reduceIte]; exact hrun
    · have hd : decide (row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val) = false :=
        decide_eq_false hw
      by_cases ht : now = seq.FAR ∧ row.incarnation.tw_at_far = true
      · have hb : ((now = seq.FAR) && row.incarnation.tw_at_far) = true := by
          rw [ht.2]; simp only [Bool.and_true, decide_eq_true_eq]; exact ht.1
        have hor : (row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val) ∨
            (now = seq.FAR ∧ row.incarnation.tw_at_far = true) := Or.inr ht
        simp only [hor, ↓reduceIte] at hrun
        simp only [hd, Bool.false_eq_true, ↓reduceIte, hb]
        exact hrun
      · have hnor : ¬ ((row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val) ∨
            (now = seq.FAR ∧ row.incarnation.tw_at_far = true)) := by
          rintro (h | h); exact hw h; exact ht h
        simp only [hnor, ↓reduceIte] at hrun
        have hb : ((now = seq.FAR) && row.incarnation.tw_at_far) = false := by
          cases htw : row.incarnation.tw_at_far
          · simp
          · simp only [Bool.and_true, decide_eq_false_iff_not]
            exact fun h0 => ht ⟨h0, htw⟩
        simp only [hd, Bool.false_eq_true, ↓reduceIte, hb]
        rw [hrun]
  unfold Tcp.tick_row_for_take
  rw [hmut, bind_ok]
  rcases hst : row.state <;>
    simp only [hst, bind_ok, uncurry_apply_pair, hi, seq_reached_eq] <;>
    rw [hrow0 _ hst, hstep, bind_ok] <;>
    rcases hst1 : row1.state <;>
    simp only [hst1, bind_ok, uncurry_apply_pair, hrow1 _ hst1, backToListen, stateClosed,
      Bool.true_and, Bool.false_and, Bool.and_false, Bool.and_true, Bool.false_eq_true,
      ↓reduceIte, flags_tail]
  all_goals
    unfold raiseFlags
    cases row1.reports.pending <;> cases row1.retrans.negative_advice_owed <;> simp
  all_goals
    congr 1
    funext x
    rcases x with ⟨c, s2⟩
    simp

#print axioms tick_row_for_take_spec

end TcpLayerTopTimersTickTake
