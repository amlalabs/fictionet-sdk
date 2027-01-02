import FictionetLayerTcp
import TcpLayer.Effect.Alive.EndProbes
import TcpLayer.Effect.Conn.TimersSettle

/-! # `Conn::zwp_acked`, the one place proofs read it

When an ACK answers a zero-window probe on `row`:
- Before the local SYN is acknowledged (`SND.UNA ≤ ISS`), `zwp_acked` clears
  `probe_since` to `FAR` and refreshes the cold mask (`zwpAckedBeforeSyn`).
- After the local SYN is acknowledged (`ISS < SND.UNA`), `zwp_acked` marks
  `probe_answered` if a probe was seen, restarts the retry clock at `now`, and
  the stall clock too while something is unacknowledged, clears `probe_since`,
  `retransmissions` and `r1_advised`, ends the window's probes when the window
  is open (`probe_seen` false, `probe_answered` `.No`, `probe_ms` 0, no probe
  owed, the persist timer as `persistOpened` says and the wake time settled),
  and refreshes the cold mask
  (`zwpAckedAfterSyn`).

`zwp_acked_effect` states a run as `ZwpAckedRun`, one constructor per branch.
It is the only proof that unfolds `alive.Conn.zwp_acked`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row `refresh_cold_mask` gets when the local SYN is not yet acknowledged. -/
def zwpAckedBeforeSyn (row : conn.Conn B E) : conn.Conn B E :=
  { row with
    incarnation :=
      { row.incarnation with
        retrans := { row.incarnation.retrans with probe_since := seq.FAR } } }

/-- The persist timer once the window opened: what waited behind an owed probe goes at once, and
a timer that ran for the next probe stops. -/
def persistOpened (row : conn.Conn B E) : U64 :=
  match row.incarnation.retrans.probe_owed with
  | .Owed | .Next => row.now
  | .No => if row.incarnation.retrans.probe_ms != 0#u64 then seq.FAR else row.incarnation.timers.persist

/-- The row `refresh_cold_mask` gets after the local SYN is acknowledged. -/
def zwpAckedAfterSyn (row : conn.Conn B E) : conn.Conn B E :=
  { row with
    incarnation :=
      { row.incarnation with
        timers :=
          if row.incarnation.send.window > 0#u64 then
            { row.incarnation.timers with
              persist := persistOpened row
              wake := wakeOf { row.incarnation.timers with persist := persistOpened row } }
          else row.incarnation.timers
        probe_answered :=
          if row.incarnation.send.window > 0#u64 then .No
          else if row.incarnation.retrans.probe_seen then .Yes
          else row.incarnation.probe_answered
        retrans :=
          { row.incarnation.retrans with
            una_since :=
              if row.incarnation.send.max != row.incarnation.send.una then row.now
              else row.incarnation.retrans.una_since
            retry_since := row.now
            probe_since := seq.FAR
            retransmissions := 0#u8
            r1_advised := false
            probe_seen :=
              if row.incarnation.send.window > 0#u64 then false
              else row.incarnation.retrans.probe_seen
            probe_ms :=
              if row.incarnation.send.window > 0#u64 then 0#u64
              else row.incarnation.retrans.probe_ms
            probe_owed :=
              if row.incarnation.send.window > 0#u64 then .No
              else row.incarnation.retrans.probe_owed } } }

/-- `zwpAckedAfterSyn` keeps the send variables. Its proof unfolds the definition here, so the
equation lemma that `simp [zwpAckedAfterSyn]` uses is made once, in this module, and not again
in each module that unfolds it (two such modules could not be imported together). -/
theorem zwpAckedAfterSyn_send (row : conn.Conn B E) :
    (zwpAckedAfterSyn row).incarnation.send = row.incarnation.send := by
  simp only [zwpAckedAfterSyn]

/-- In a closed window the timers stay and the probes go on: one that went is answered. -/
theorem zwpAckedAfterSyn_shut {row : conn.Conn B E} (shut : row.incarnation.send.window = 0#u64) :
    zwpAckedAfterSyn row = { row with
      incarnation.probe_answered :=
        if row.incarnation.retrans.probe_seen then .Yes else row.incarnation.probe_answered
      incarnation.retrans := { row.incarnation.retrans with
        una_since :=
          if row.incarnation.send.max != row.incarnation.send.una then row.now
          else row.incarnation.retrans.una_since
        retry_since := row.now
        probe_since := seq.FAR
        retransmissions := 0#u8
        r1_advised := false } } := by
  have shut : ¬ row.incarnation.send.window > 0#u64 := by rw [shut]; exact Nat.lt_irrefl _
  simp only [zwpAckedAfterSyn, shut, ↓reduceIte]

/-- What a run of `zwp_acked` on `row` answered. -/
inductive ZwpAckedRun (row : conn.Conn B E) : conn.Conn B E → Prop
  /-- Before SYN acknowledgment: only `probe_since` is cleared and the cold mask refreshed. -/
  | beforeSyn {row' : conn.Conn B E}
      (unacked : row.incarnation.send.una.val ≤ row.incarnation.send.iss.val)
      (refresh : conn.Conn.refresh_cold_mask iR iM eR eM (zwpAckedBeforeSyn row) = ok row') :
      ZwpAckedRun row row'
  /-- After SYN acknowledgment: the retry clock restarts and the cold mask is refreshed. -/
  | afterSyn {row' : conn.Conn B E}
      (acked : row.incarnation.send.iss.val < row.incarnation.send.una.val)
      (refresh : conn.Conn.refresh_cold_mask iR iM eR eM (zwpAckedAfterSyn row) = ok row') :
      ZwpAckedRun row row'

/-- After the SYN is acknowledged, `zwp_acked` refreshes the cold mask of `zwpAckedAfterSyn`. -/
private theorem zwp_acked_after_syn {row : conn.Conn B E}
    (acked : row.incarnation.send.iss.val < row.incarnation.send.una.val) :
    alive.Conn.zwp_acked iR iM eR eM row =
      conn.Conn.refresh_cold_mask iR iM eR eM (zwpAckedAfterSyn row) := by
  unfold alive.Conn.zwp_acked zwpAckedAfterSyn persistOpened
  rw [ite_eq_right (show ¬ row.incarnation.send.una ≤ row.incarnation.send.iss from
    Nat.not_le_of_gt acked), ← apply_ite ok, bind_ok, ← apply_ite ok, bind_ok]
  by_cases opened : row.incarnation.send.window > 0#u64
  · cases row.incarnation.retrans.probe_owed <;>
      by_cases probed : row.incarnation.retrans.probe_ms != 0#u64 <;>
      simp only [opened, probed, end_probes_eq, probesEnded, settle_eq, bind_ok, uncurry_apply_pair,
        Bool.false_eq_true,
        ↓reduceIte]
  · simp only [opened, bind_ok, ↓reduceIte]

/-- The effect lemma of `Conn::zwp_acked`. -/
theorem zwp_acked_effect (row row' : conn.Conn B E) :
    alive.Conn.zwp_acked iR iM eR eM row = ok row' ↔ ZwpAckedRun iR iM eR eM row row' := by
  constructor
  · intro run
    by_cases unacked : row.incarnation.send.una ≤ row.incarnation.send.iss
    · unfold alive.Conn.zwp_acked at run
      exact .beforeSyn unacked (by rwa [ite_eq_left unacked] at run)
    · have acked := Nat.lt_of_not_ge unacked
      exact .afterSyn acked ((zwp_acked_after_syn iR iM eR eM acked).symm.trans run)
  · rintro (⟨unacked, refresh⟩ | ⟨acked, refresh⟩)
    · unfold alive.Conn.zwp_acked
      rwa [ite_eq_left (show row.incarnation.send.una ≤ row.incarnation.send.iss from unacked)]
    · rwa [zwp_acked_after_syn iR iM eR eM acked]

end TcpEffect
