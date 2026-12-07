import Library
import FictionetLayerTcp
import ReceiveBufferProofs
import TcpLayer.Effect.Arrive.ReturnsToListen
import TcpLayer.Lemmas.Row.StateRead

/-! # `Conn::reset`, the one place proofs read it

`reset` takes a reset (RFC 9293 section 3.10.7.4, second check). A
SYN-RECEIVED row reopened from TIME-WAIT with the old incarnation saved goes
back to it (`restore_time_wait_at`, MAY-2 condition (2)). A SYN-RECEIVED row
that `returns_to_listen` (opened passively, the user has not called CLOSE)
goes back to LISTEN (`listen_again`), and the octets SEND had queued are
added to `reports.abandoned` (`abandon`). Any other row is closed with the
report `Refused` from SYN-RECEIVED or `Aborted` (`closeReport`), its
buffers cleared. Both of the last two refresh the cold mask and mark the row
changed.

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

/-- The row back in LISTEN with the `queued` octets SEND had queued reported
as abandoned. -/
def abandon (l : conn.Conn B E) (queued : U64) : conn.Conn B E :=
  if queued > 0#u64 then
    { l with reports := { l.reports with
        abandoned := core.num.U64.saturating_add l.reports.abandoned queued, pending := true } }
  else l

/-- The row with its close report set, before it is closed. -/
def reported (row : conn.Conn B E) : conn.Conn B E :=
  { row with reports := { row.reports with close := closeReport row.incarnation.state, pending := true } }

/-- What a run of `reset` does. -/
inductive ResetRun (row : conn.Conn B E) : conn.Conn B E → Prop
  /-- Reopened from TIME-WAIT with the old incarnation saved: back to it. -/
  | timeWait {r : conn.Conn B E}
      (synRcvd : row.incarnation.state = .SynReceived)
      (fromTw : row.reopen.from_tw = true)
      (hasSaved : conn.ReopenState.has_saved row.reopen = ok true)
      (restore : arrive.Conn.restore_time_wait_at iR iM eR eM row row.now = ok r) :
      ResetRun row r
  /-- A passive SYN-RECEIVED row the user has not closed: back to LISTEN. -/
  | listen {saved : Bool} {l r : conn.Conn B E}
      (synRcvd : row.incarnation.state = .SynReceived)
      (hasSaved : conn.ReopenState.has_saved row.reopen = ok saved)
      (notRestored : (row.reopen.from_tw && saved) = false)
      (back : arrive.Conn.returns_to_listen iR iM eR eM row = ok true)
      (listen : arrive.Conn.listen_again iR iM eR eM row = ok l)
      (refresh : conn.Conn.refresh_cold_mask iR iM eR eM
        (abandon l (UScalar.cast .U64 row.send_buffer.len)) = ok r) :
      ResetRun row { r with changed := true }
  /-- Any other row: closed, its buffers cleared. -/
  | close {saved back : Bool} {c r : conn.Conn B E} {sb rb : ring.Ring B} {ea sa : assemble.Runs E}
      (hasSaved : conn.ReopenState.has_saved row.reopen = ok saved)
      (notRestored : ((synReceived row.incarnation.state && row.reopen.from_tw) && saved) = false)
      (stays : arrive.Conn.returns_to_listen iR iM eR eM row = ok back)
      (notBack : (synReceived row.incarnation.state && back) = false)
      (closeRow : arrive.Conn.close_row iR iM eR eM (reported row) = ok c)
      (sendClear : ring.Ring.clear iR iM c.send_buffer = ok sb)
      (recvClear : ring.Ring.clear iR iM c.recv_buffer = ok rb)
      (earlyClear : assemble.Runs.clear eR eM c.early = ok ea)
      (sackedClear : assemble.Runs.clear eR eM c.sacked = ok sa)
      (refresh : conn.Conn.refresh_cold_mask iR iM eR eM
        { c with sacked := sa, send_buffer := sb, recv_buffer := rb, early := ea } = ok r) :
      ResetRun row { r with changed := true }

/-- The close report the translation picks from the flag it read. -/
private theorem report_of (b : Bool) (st : conn.State) (hb : b = synReceived st) :
    (if b then ok conn.CloseReport.Refused else ok conn.CloseReport.Aborted :
      Result conn.CloseReport) = ok (closeReport st) := by
  subst hb
  unfold closeReport
  cases synReceived st <;> rfl

/-- Whether a SYN-RECEIVED row was reopened from TIME-WAIT with the old
incarnation saved, as the run decides it. -/
private theorem restored_parts {row : conn.Conn B E} {saved : Bool}
    (h : ((synReceived row.incarnation.state && row.reopen.from_tw) && saved) = true) :
    row.incarnation.state = .SynReceived ∧ row.reopen.from_tw = true ∧ saved = true := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hs, hft⟩, hsv⟩ := h
  exact ⟨synReceived_of hs, hft, hsv⟩

theorem reset_to_run {row r : conn.Conn B E} (h : arrive.Conn.reset iR iM eR eM row = ok r) :
    ResetRun iR iM eR eM row r := by
  unfold arrive.Conn.reset at h
  obtain ⟨⟨s, b⟩, hsb, h1⟩ := ReceiveBufferProofs.bind_ok_inv h
  obtain ⟨rfl, rfl⟩ := state_read_inv ((state_read row).symm.trans hsb)
  obtain ⟨saved, hasSaved, h2⟩ := ReceiveBufferProofs.bind_ok_inv h1
  cases restored : ((synReceived row.incarnation.state && row.reopen.from_tw) && saved) with
  | true =>
    simp only [restored, ↓reduceIte] at h2
    obtain ⟨hs, hft, rfl⟩ := restored_parts restored
    exact .timeWait hs hft hasSaved h2
  | false =>
    simp only [restored, Bool.false_eq_true, ↓reduceIte] at h2
    obtain ⟨b2, hb2, h3⟩ := ReceiveBufferProofs.bind_ok_inv h2
    obtain rfl := Result.ok_injective ((flag_of row.incarnation.state).symm.trans hb2)
    obtain ⟨back, hback, h4⟩ := ReceiveBufferProofs.bind_ok_inv h3
    obtain ⟨r1, hr1, h5⟩ := ReceiveBufferProofs.bind_ok_inv h4
    obtain ⟨r2, hr2, h6⟩ := ReceiveBufferProofs.bind_ok_inv h5
    obtain rfl := (Result.ok_injective h6).symm
    cases goes : (synReceived row.incarnation.state && back) with
    | true =>
      simp only [goes, ↓reduceIte, lift, bind_ok] at hr1
      simp only [Bool.and_eq_true] at goes
      obtain ⟨hs, rfl⟩ := goes
      have synRcvd := synReceived_of hs
      obtain ⟨l, hl, habandon⟩ := ReceiveBufferProofs.bind_ok_inv hr1
      have heq : abandon l (UScalar.cast .U64 row.send_buffer.len) = r1 := by
        unfold abandon
        split at habandon <;> rename_i hq <;> simp only [hq, ↓reduceIte] <;>
          exact Result.ok_injective habandon
      refine .listen synRcvd hasSaved ?_ hback hl (by rw [heq]; exact hr2)
      simpa [synRcvd, synReceived] using restored
    | false =>
      simp only [goes, Bool.false_eq_true, ↓reduceIte] at hr1
      obtain ⟨b4, hb4, h7⟩ := ReceiveBufferProofs.bind_ok_inv hr1
      obtain rfl := Result.ok_injective ((flag_of row.incarnation.state).symm.trans hb4)
      obtain ⟨cr, hcr, h8⟩ := ReceiveBufferProofs.bind_ok_inv h7
      obtain rfl := Result.ok_injective
        ((report_of _ row.incarnation.state rfl).symm.trans hcr)
      obtain ⟨c, hc, h9⟩ := ReceiveBufferProofs.bind_ok_inv h8
      obtain ⟨sb, hsb, h10⟩ := ReceiveBufferProofs.bind_ok_inv h9
      obtain ⟨rb, hrb, h11⟩ := ReceiveBufferProofs.bind_ok_inv h10
      obtain ⟨ea, hea, h12⟩ := ReceiveBufferProofs.bind_ok_inv h11
      obtain ⟨sa, hsa, h13⟩ := ReceiveBufferProofs.bind_ok_inv h12
      obtain rfl := (Result.ok_injective h13).symm
      exact .close hasSaved restored hback goes hc hsb hrb hea hsa hr2

theorem reset_of_run {row r : conn.Conn B E} (run : ResetRun iR iM eR eM row r) :
    arrive.Conn.reset iR iM eR eM row = ok r := by
  unfold arrive.Conn.reset
  refine Library.bind_eq_ok.mpr ⟨_, state_read row, ?_⟩
  dsimp only
  cases run with
  | timeWait synRcvd fromTw hasSaved restore =>
    refine Library.bind_eq_ok.mpr ⟨_, hasSaved, ?_⟩
    have hc : ((synReceived row.incarnation.state && row.reopen.from_tw) && true) = true := by
      simp [synRcvd, synReceived, fromTw]
    simp only [hc, ↓reduceIte]
    exact restore
  | @listen saved l r synRcvd hasSaved notRestored back listen refresh =>
    refine Library.bind_eq_ok.mpr ⟨_, hasSaved, ?_⟩
    have hc : ((synReceived row.incarnation.state && row.reopen.from_tw) && saved) = false := by
      simpa [synRcvd, synReceived] using notRestored
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    refine Library.bind_eq_ok.mpr ⟨_, flag_of row.incarnation.state, ?_⟩
    refine Library.bind_eq_ok.mpr ⟨_, back, ?_⟩
    have hg : (synReceived row.incarnation.state && true) = true := by simp [synRcvd, synReceived]
    simp only [hg, ↓reduceIte, lift, bind_ok]
    refine Library.bind_eq_ok.mpr ⟨_, ?_, Library.bind_eq_ok.mpr ⟨_, refresh, rfl⟩⟩
    refine Library.bind_eq_ok.mpr ⟨_, listen, ?_⟩
    unfold abandon
    split <;> rfl
  | close hasSaved notRestored stays notBack closeRow sendClear recvClear earlyClear sackedClear
      refresh =>
    refine Library.bind_eq_ok.mpr ⟨_, hasSaved, ?_⟩
    simp only [notRestored, Bool.false_eq_true, ↓reduceIte]
    refine Library.bind_eq_ok.mpr ⟨_, flag_of row.incarnation.state, ?_⟩
    refine Library.bind_eq_ok.mpr ⟨_, stays, ?_⟩
    simp only [notBack, Bool.false_eq_true, ↓reduceIte]
    refine Library.bind_eq_ok.mpr ⟨_, ?_, Library.bind_eq_ok.mpr ⟨_, refresh, rfl⟩⟩
    refine Library.bind_eq_ok.mpr ⟨_, flag_of row.incarnation.state, ?_⟩
    refine Library.bind_eq_ok.mpr ⟨_, report_of _ row.incarnation.state rfl, ?_⟩
    refine Library.bind_eq_ok.mpr ⟨_, closeRow, ?_⟩
    simp only [sendClear, recvClear, earlyClear, sackedClear, bind_ok]

theorem reset_effect (row r : conn.Conn B E) :
    arrive.Conn.reset iR iM eR eM row = ok r ↔ ResetRun iR iM eR eM row r :=
  ⟨reset_to_run iR iM eR eM, reset_of_run iR iM eR eM⟩

/-! ## Frame facts for readers -/

/-- A reset of a row that is not SYN-RECEIVED closes it: the `close` outcome. -/
theorem reset_closes {row r : conn.Conn B E} (run : ResetRun iR iM eR eM row r)
    (notSynRcvd : row.incarnation.state ≠ .SynReceived) :
    ∃ (c x : conn.Conn B E) (sb rb : ring.Ring B) (ea sa : assemble.Runs E),
      arrive.Conn.close_row iR iM eR eM (reported row) = ok c ∧
      ring.Ring.clear iR iM c.send_buffer = ok sb ∧
      ring.Ring.clear iR iM c.recv_buffer = ok rb ∧
      assemble.Runs.clear eR eM c.early = ok ea ∧
      assemble.Runs.clear eR eM c.sacked = ok sa ∧
      conn.Conn.refresh_cold_mask iR iM eR eM
        { c with sacked := sa, send_buffer := sb, recv_buffer := rb, early := ea } = ok x ∧
      r = { x with changed := true } := by
  cases run with
  | timeWait synRcvd => exact absurd synRcvd notSynRcvd
  | listen synRcvd => exact absurd synRcvd notSynRcvd
  | close _ _ _ _ closeRow sendClear recvClear earlyClear sackedClear refresh =>
    exact ⟨_, _, _, _, _, _, closeRow, sendClear, recvClear, earlyClear, sackedClear, refresh, rfl⟩

/-- `abandon` changes only the reports. -/
theorem abandon_frame (l : conn.Conn B E) (queued : U64) :
    ∃ reports, abandon l queued = { l with reports := reports } := by
  unfold abandon
  split
  · exact ⟨_, rfl⟩
  · exact ⟨l.reports, rfl⟩

end TcpLayerReset
