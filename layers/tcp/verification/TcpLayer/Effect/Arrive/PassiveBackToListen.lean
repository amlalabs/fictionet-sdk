import Library
import FictionetLayerTcp
import ReceiveBufferProofs

/-! # `Conn::passive_back_to_listen`, the one place proofs read it

`passive_back_to_listen` returns a passive SYN-RECEIVED row to LISTEN
(`listen_again`) and, when SEND had octets queued in `send_buffer`, adds
those octets to `reports.abandoned` and marks a report pending (`abandon`).

`passive_back_to_listen_effect` states a run as `PassiveBackToListenRun`. It
is the only proof that unfolds `arrive.Conn.passive_back_to_listen`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerPassiveBackToListen

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The reports after a passive return to LISTEN with `queued` octets
abandoned from the send buffer. -/
def abandonedReports (reports : conn.Reports) (queued : U64) : conn.Reports :=
  if queued > 0#u64 then
    { reports with
      abandoned := core.num.U64.saturating_add reports.abandoned queued
      pending := true }
  else reports

/-- The row back in LISTEN with the `queued` octets SEND had queued reported
as abandoned. -/
def abandon (l : conn.Conn B E) (queued : U64) : conn.Conn B E :=
  if queued > 0#u64 then
    { l with reports := { l.reports with
        abandoned := core.num.U64.saturating_add l.reports.abandoned queued, pending := true } }
  else l

/-- What a run of `passive_back_to_listen` does: `listen_again` followed by
`abandon` for the octets that were queued in `row.send_buffer`. -/
inductive PassiveBackToListenRun (row : conn.Conn B E) : conn.Conn B E → Prop
  | mk {l : conn.Conn B E}
      (listen : arrive.Conn.listen_again iR iM eR eM row = ok l) :
      PassiveBackToListenRun row (abandon l (UScalar.cast .U64 row.send_buffer.len))

theorem passive_back_to_listen_to_run {row r : conn.Conn B E}
    (h : arrive.Conn.passive_back_to_listen iR iM eR eM row = ok r) :
    PassiveBackToListenRun iR iM eR eM row r := by
  unfold arrive.Conn.passive_back_to_listen at h
  simp only [lift, bind_ok] at h
  obtain ⟨l, hl, habandon⟩ := ReceiveBufferProofs.bind_ok_inv h
  have heq : abandon l (UScalar.cast .U64 row.send_buffer.len) = r := by
    unfold abandon
    split at habandon <;> rename_i hq <;> simp only [hq, ↓reduceIte] <;>
      exact Result.ok_injective habandon
  rw [← heq]
  exact .mk hl

theorem passive_back_to_listen_of_run {row r : conn.Conn B E}
    (run : PassiveBackToListenRun iR iM eR eM row r) :
    arrive.Conn.passive_back_to_listen iR iM eR eM row = ok r := by
  unfold arrive.Conn.passive_back_to_listen
  cases run with
  | @mk l listen =>
    simp only [lift, bind_ok]
    refine Library.bind_eq_ok.mpr ⟨_, listen, ?_⟩
    unfold abandon
    split <;> rfl

theorem passive_back_to_listen_effect (row r : conn.Conn B E) :
    arrive.Conn.passive_back_to_listen iR iM eR eM row = ok r ↔
      PassiveBackToListenRun iR iM eR eM row r :=
  ⟨passive_back_to_listen_to_run iR iM eR eM, passive_back_to_listen_of_run iR iM eR eM⟩

/-! ## Frame facts for readers -/

/-- `abandon` changes only the reports, to `abandonedReports`. -/
theorem abandon_eq_with_reports (l : conn.Conn B E) (queued : U64) :
    abandon l queued = { l with reports := abandonedReports l.reports queued } := by
  unfold abandon abandonedReports
  split <;> rfl

/-- `abandon` changes only the reports. -/
theorem abandon_frame (l : conn.Conn B E) (queued : U64) :
    ∃ reports, abandon l queued = { l with reports := reports } :=
  ⟨abandonedReports l.reports queued, abandon_eq_with_reports l queued⟩

/-- `abandonedReports` leaves `close`, `urgent`, `urgent_remaining`, `icmp` and `r1` unchanged. -/
theorem abandonedReports_kept (reports : conn.Reports) (queued : U64) :
    (abandonedReports reports queued).close = reports.close ∧
    (abandonedReports reports queued).urgent = reports.urgent ∧
    (abandonedReports reports queued).urgent_remaining = reports.urgent_remaining ∧
    (abandonedReports reports queued).icmp = reports.icmp ∧
    (abandonedReports reports queued).r1 = reports.r1 := by
  unfold abandonedReports
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `abandonedReports` preserves `pending = true`. -/
theorem abandonedReports_pending_kept {reports : conn.Reports} {queued : U64}
    (pending : reports.pending = true) :
    (abandonedReports reports queued).pending = true := by
  unfold abandonedReports
  split
  · rfl
  · exact pending

end TcpLayerPassiveBackToListen
