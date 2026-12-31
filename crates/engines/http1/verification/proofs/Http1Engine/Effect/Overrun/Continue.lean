import Http1Engine.Effect.Overrun.Fits
import Http1Engine.Effect.Http1.RetryWriter
import Http1Engine.Effect.Returns.RunPublic
import Http1SendContinue

/-! # The engine's own 100 Continue is always taken -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns
open Http1EngineLengthBody (bind_eq_ok)
open Http1EnginePorts (WriterSafe)
open Http1EngineReturns (RunInv)
open Http1Rfc.SendContinue (continue_head)

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s mid next : Http1 B H K C HEAD LINES PENDING USER WIRE}

/-- What the encoder asks before it takes the 100 Continue. -/
structure ContinueReady (s : Engine) : Prop where
  idle : s.encoder.state = .Idle
  limit : 2 ≤ s.encoder.limits.max_header.val
  modern : ∀ req, fictionet_core.table.Table.get s.exchanges s.oldest = ok (some req) →
    fictionet_proto_http1.http1.start.Version.at_least_11 req.request.version = ok true

theorem error_limits (inv : RunInv s) (server : s.server = true) :
    errorFits LINES s.config = true := by
  cases inv with
  | server inv => rw [inv.cfg]; exact Http1EngineRuns.ServerCtx.error_fits ‹_›
  | client inv => cases server.symm.trans inv.is_client

/-- The oldest pending request is the one the table keeps for it. -/
theorem oldest_suits {row req} (inv : RunInv s) (live : s.connection.live = true)
    (old : connection.Rules.oldest s.rules = ok (some row))
    (found : fictionet_core.table.Table.get s.exchanges s.oldest = ok (some req)) :
    Suits s.server req row := by
  cases (Http1EngineRules.oldest_iff ..).mp old with
  | empty _ eq | badStart _ _ eq => cases eq
  | some pending start _ at_ eq =>
    cases Option.some.inj eq
    have table := inv.exchanges live
    obtain ⟨_, first⟩ := table.oldest_hit (by scalar_tac)
    rw [TableProofs.get_spec, ok.injEq] at found
    obtain ⟨_ | ⟨key, saved⟩, place, value⟩ := Option.bind_eq_some_iff.mp found
    · cases value
    cases value
    rw [place] at first
    cases first
    refine table.suits _ _ _ _ place ⟨0, by scalar_tac, ?_, ?_⟩
    · have := s.rules.first.hBounds; simp
    · rw [Http1EngineRules.rowAt, Nat.add_zero, Nat.mod_eq_of_lt (by scalar_tac), at_]

theorem continue_ready {row} (inv : RunInv s) (live : s.connection.live = true)
    (server : s.server = true) (old : connection.Rules.oldest s.rules = ok (some row))
    (due : row.expect.continue_due = true) (safe : WriterSafe mid)
    (same : mid.config = s.config ∧ mid.exchanges = s.exchanges ∧ mid.oldest = s.oldest)
    (idle : mid.encoder.state = .Idle) : ContinueReady mid where
  idle
  limit := by
    have fits := error_limits inv server
    simp only [errorFits, Bool.and_eq_true, decide_eq_true_eq] at fits
    rw [safe.2.1.2, same.1]
    have := fits.2
    simp only [rules.ERROR_FIELDS] at this
    scalar_tac
  modern req found := (oldest_suits inv live old (by rw [← same.2.1, ← same.2.2]; exact found)).modern due

private theorem taken (ready : ContinueReady s) {req date rc ctx received short out back line e o}
    (found : fictionet_core.table.Table.get s.exchanges s.oldest = ok (some req))
    (context : rules.response_context req.request (Std.Array.empty U8).to_slice rc date false
      received = ok ctx)
    (room : fictionet_core.byte_stream.octets.Short.room short = ok (out, back))
    (start : fictionet_proto_http1.http1.encoder.Encoder.status_line kK s.encoder out .HTTP_11
      100#u16 (Std.Array.empty U8).to_slice = ok (line, e, o)) :
    line = .Ok () ∧ ∀ size e' o', fictionet_proto_http1.http1.encoder.Encoder.head kK e o
      (.Response ctx) .None = ok (size, e', o') → ∃ w, size = .Ok w ∧ w.val = 17 := by
  have version : ctx.request_version = req.request.version := by
    simp only [rules.response_context, bind_eq_ok, ok.injEq] at context
    grind only
  simp only [fictionet_core.byte_stream.octets.Short.room, Array.to_slice_mut, lift, bind_ok] at room
  cases Result.ok_injective room
  have written := continue_head kK s.encoder ready.idle short.octets.to_slice (by simp) ctx
    (version ▸ ready.modern req found) ready.limit (Std.Array.empty U8).to_slice rfl
  grind only [ok.injEq]

theorem continue_fits {row} (ready : ContinueReady s)
    (run : rules.Http1.continue_now aR aM cB hH kK cC s row = ok next) : Fits s next 0 1 := by
  cases (continue_now_iff ..).mp run
  case noExchange => grind only [Fits]
  case sent => grind only [Fits, active_eq, ok.injEq, → send_fits]
  all_goals
    simp only [lift, ok.injEq] at *
    subst_vars
    have written := taken kK ready ‹_› ‹_› ‹_› ‹_›
    grind only [= UScalar.ofNatCore_val_eq]

end Http1Timeout
