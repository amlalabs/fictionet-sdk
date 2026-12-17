import Library
import FictionetLayerTcp
import TcpLayer.Effect.Arrive.ReturnsToListen
import TcpLayer.Lemmas.Row.StateRead

/-! # `Conn::reset`, the one place proofs read it

`reset` takes a reset (RFC 9293 section 3.10.7.4, second check).
A SYN-RECEIVED row that returns to LISTEN reports any octets SEND
had queued. Other rows close with cleared send and early
buffers; the octets received in order stay for RECEIVE, and the row records
why it ended (`endReason`). Both outcomes
refresh the cold mask and mark the row changed.

`reset_effect` states a run as `ResetRun`. It is the only proof that
unfolds `arrive.Conn.reset`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerReset

open TcpLayerStateRead

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The close report of a reset that closes the row: `Refused` from
SYN-RECEIVED ("signal the user "connection refused""), else `Aborted`. -/
def closeReport (st : conn.State) : conn.CloseReport :=
  if synReceived st then .Refused else .Aborted

/-- What a RECEIVE after the last octet answers on a connection a reset
ended: refused while this end's SYN was not acknowledged, else reset. -/
def endReason (row : conn.Conn B E) : user.CallError :=
  if row.incarnation.send.una > row.incarnation.send.iss then .ConnectionReset
  else .ConnectionRefused

/-- The row with its close report and the reason it ended set, before it is
closed. -/
def reported (row : conn.Conn B E) : conn.Conn B E :=
  { row with
    incarnation := { row.incarnation with ended := some (endReason row) },
    reports := { row.reports with close := closeReport row.incarnation.state, pending := true } }

/-- What a run of `reset` does. -/
inductive ResetRun (row : conn.Conn B E) : conn.Conn B E → Prop
  /-- A passive SYN-RECEIVED row the user has not closed: back to LISTEN. -/
  | listen {l r : conn.Conn B E}
      (synRcvd : row.incarnation.state = .SynReceived)
      (back : arrive.Conn.returns_to_listen iR iM eR eM row = ok true)
      (listen : arrive.Conn.passive_back_to_listen iR iM eR eM row = ok l)
      (refresh : conn.Conn.refresh_cold_mask iR iM eR eM l = ok r) :
      ResetRun row { r with changed := true }
  /-- Any other row: closed, its send and early buffers cleared. -/
  | close {back : Bool} {c r : conn.Conn B E} {sb : ring.Ring B} {ea sa : assemble.Runs E}
      (stays : arrive.Conn.returns_to_listen iR iM eR eM row = ok back)
      (notBack : (synReceived row.incarnation.state && back) = false)
      (closeRow : arrive.Conn.close_row iR iM eR eM (reported row) = ok c)
      (sendClear : ring.Ring.clear iR iM c.send_buffer = ok sb)
      (earlyClear : assemble.Runs.clear eR eM c.early = ok ea)
      (sackedClear : assemble.Runs.clear eR eM c.sacked = ok sa)
      (refresh : conn.Conn.refresh_cold_mask iR iM eR eM
        { c with sacked := sa, send_buffer := sb, early := ea } = ok r) :
      ResetRun row { r with changed := true }

/-- The close report the translation picks from the flag it read. -/
private theorem report_of (b : Bool) (st : conn.State) (hb : b = synReceived st) :
    (if b then ok conn.CloseReport.Refused else ok conn.CloseReport.Aborted :
      Result conn.CloseReport) = ok (closeReport st) := by
  subst hb
  unfold closeReport
  cases synReceived st <;> rfl

/-- The end reason the translation picks from SND.UNA and ISS. -/
private theorem endReason_of (row : conn.Conn B E) :
    (if row.incarnation.send.una > row.incarnation.send.iss
      then ok user.CallError.ConnectionReset else ok user.CallError.ConnectionRefused :
      Result user.CallError) = ok (endReason row) := by
  unfold endReason
  split <;> rfl

theorem reset_to_run {row r : conn.Conn B E} (h : arrive.Conn.reset iR iM eR eM row = ok r) :
    ResetRun iR iM eR eM row r := by
  unfold arrive.Conn.reset at h
  obtain ⟨⟨s, b⟩, hsb, h1⟩ := Library.bind_ok_inv h
  obtain ⟨rfl, rfl⟩ := state_read_inv ((state_read row).symm.trans hsb)
  obtain ⟨back, hback, h4⟩ := Library.bind_ok_inv h1
  obtain ⟨r1, hr1, h5⟩ := Library.bind_ok_inv h4
  obtain ⟨r2, hr2, h6⟩ := Library.bind_ok_inv h5
  obtain rfl := (Result.ok_injective h6).symm
  cases goes : (synReceived row.incarnation.state && back) with
  | true =>
    simp only [goes, ↓reduceIte] at hr1
    simp only [Bool.and_eq_true] at goes
    obtain ⟨hs, rfl⟩ := goes
    exact .listen (synReceived_of hs) hback hr1 hr2
  | false =>
    simp only [goes, Bool.false_eq_true, ↓reduceIte] at hr1
    obtain ⟨b4, hb4, h7⟩ := Library.bind_ok_inv hr1
    obtain rfl := Result.ok_injective ((flag_of row.incarnation.state).symm.trans hb4)
    obtain ⟨cr, hcr, h8⟩ := Library.bind_ok_inv h7
    obtain rfl := Result.ok_injective
      ((report_of _ row.incarnation.state rfl).symm.trans hcr)
    obtain ⟨ce, hce, h8⟩ := Library.bind_ok_inv h8
    obtain rfl := Result.ok_injective ((endReason_of row).symm.trans hce)
    obtain ⟨c, hc, h9⟩ := Library.bind_ok_inv h8
    obtain ⟨sb, hsb, h10⟩ := Library.bind_ok_inv h9
    obtain ⟨ea, hea, h12⟩ := Library.bind_ok_inv h10
    obtain ⟨sa, hsa, h13⟩ := Library.bind_ok_inv h12
    obtain rfl := (Result.ok_injective h13).symm
    exact .close hback goes hc hsb hea hsa hr2

theorem reset_of_run {row r : conn.Conn B E} (run : ResetRun iR iM eR eM row r) :
    arrive.Conn.reset iR iM eR eM row = ok r := by
  unfold arrive.Conn.reset
  refine Library.bind_eq_ok.mpr ⟨_, state_read row, ?_⟩
  dsimp only
  cases run with
  | listen synRcvd back listen refresh =>
    refine Library.bind_eq_ok.mpr ⟨_, back, ?_⟩
    have hg : (synReceived row.incarnation.state && true) = true := by simp [synRcvd, synReceived]
    simp only [hg, ↓reduceIte]
    exact Library.bind_eq_ok.mpr ⟨_, listen, Library.bind_eq_ok.mpr ⟨_, refresh, rfl⟩⟩
  | close stays notBack closeRow sendClear earlyClear sackedClear refresh =>
    refine Library.bind_eq_ok.mpr ⟨_, stays, ?_⟩
    simp only [notBack, Bool.false_eq_true, ↓reduceIte]
    refine Library.bind_eq_ok.mpr ⟨_, ?_, Library.bind_eq_ok.mpr ⟨_, refresh, rfl⟩⟩
    refine Library.bind_eq_ok.mpr ⟨_, flag_of row.incarnation.state, ?_⟩
    refine Library.bind_eq_ok.mpr ⟨_, report_of _ row.incarnation.state rfl, ?_⟩
    refine Library.bind_eq_ok.mpr ⟨_, endReason_of row, ?_⟩
    refine Library.bind_eq_ok.mpr ⟨_, closeRow, ?_⟩
    simp only [sendClear, earlyClear, sackedClear, bind_ok]

theorem reset_effect (row r : conn.Conn B E) :
    arrive.Conn.reset iR iM eR eM row = ok r ↔ ResetRun iR iM eR eM row r :=
  ⟨reset_to_run iR iM eR eM, reset_of_run iR iM eR eM⟩

/-! ## Frame facts for readers -/

/-- A reset of a row that is not SYN-RECEIVED closes it: the `close` outcome. -/
theorem reset_closes {row r : conn.Conn B E} (run : ResetRun iR iM eR eM row r)
    (notSynRcvd : row.incarnation.state ≠ .SynReceived) :
    ∃ (c x : conn.Conn B E) (sb : ring.Ring B) (ea sa : assemble.Runs E),
      arrive.Conn.close_row iR iM eR eM (reported row) = ok c ∧
      ring.Ring.clear iR iM c.send_buffer = ok sb ∧
      assemble.Runs.clear eR eM c.early = ok ea ∧
      assemble.Runs.clear eR eM c.sacked = ok sa ∧
      conn.Conn.refresh_cold_mask iR iM eR eM
        { c with sacked := sa, send_buffer := sb, early := ea } = ok x ∧
      r = { x with changed := true } := by
  cases run with
  | listen synRcvd => exact absurd synRcvd notSynRcvd
  | close _ _ closeRow sendClear earlyClear sackedClear refresh =>
    exact ⟨_, _, _, _, _, closeRow, sendClear, earlyClear, sackedClear, refresh, rfl⟩

end TcpLayerReset
