import Http1Engine.Effect.Http1.ExposeRequestFields
import Http1Engine.Effect.Overrun.Table

/-! # What a request head puts out -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns
open Http1EngineReturns (RunInv)
open Http1EngineRules (receive_took)

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

/-- The server reads requests and has a place for one more. -/
structure Takes (s : Engine) : Prop where
  paired : Paired s
  free : s.rules.pending.val < PENDING.val
  more : s.rules.stop_requests = false

theorem Takes.of_run (inv : RunInv s) (live : s.connection.live = true) (server : s.server = true)
    (read : s.read = .Head) (free : s.rules.pending.val < PENDING.val) : Takes s := by
  cases inv with
  | server inv =>
    have more := (inv.head_ok live read).open_req
    exact ⟨.of_run (.server inv) live more, free, more⟩
  | client inv => cases server.symm.trans inv.is_client

theorem Takes.same {t : Engine} (takes : Takes s) (rules : t.rules = s.rules)
    (table : t.exchanges = s.exchanges) (oldest : t.oldest = s.oldest)
    (server : t.server = s.server) : Takes t := by
  obtain ⟨⟨pairs, start, number⟩, free, more⟩ := takes
  exact ⟨⟨by rwa [rules, table, oldest, server], by rwa [rules], by rwa [rules]⟩, by rwa [rules], by rwa [rules]⟩

private theorem Takes.took {info number r} (takes : Takes s)
    (run : connection.Rules.receive_request s.rules info = ok (number, r)) :
    number = some s.rules.next_number ∧ Http1EngineRules.Took s.rules r info :=
  receive_took takes.paired.start takes.free takes.paired.next takes.more run

private theorem row_found {info number r n} (takes : Takes s)
    (ring : connection.Rules.receive_request s.rules info = ok (number, r)) (some : number = some n) :
    rules.Http1.insert aR aM cB hH kK cC { s with rules := r } n none ≠ ok (none, next) := by
  intro run
  obtain ⟨number, took⟩ := takes.took ring
  cases some.symm.trans number
  exact takes.paired.inserts aR aM cB hH kK cC run rfl rfl took rfl

private theorem expose_fits {absolute} (count : s.decoder.fields.val ≤ LINES.val)
    (run : rules.Http1.expose_request_fields aR aM cB hH kK cC s absolute = ok next) :
    Fits s next 0 0 := by
  have calm := expose_overrun aR aM cB hH kK cC count run
  cases (expose_request_fields_iff ..).mp run <;> grind only [Fits]

theorem head_fits (takes : Takes s) (count : s.decoder.fields.val ≤ LINES.val)
    (run : rules.Http1.server_head aR aM cB hH kK cC s = ok next) : Fits s next 2 0 := by
  cases (server_head_iff ..).mp run with
  | overrun p none => cases none.symm.trans (takes.took p.hrr).1
  | insertNone p _ some row => exact absurd row (row_found aR aM cB hH kK cC takes p.hrr some)
  | accepted p _ _ s1 _ _ _ _ _ _ _ _ row _ _ shown _ active told last =>
    have same := (http1_insert_sameCore aR aM cB hH kK cC _ _ _ _ _ row).1.decoder
    have shown := expose_fits aR aM cB hH kK cC (by exact same ▸ count) shown
    split at last <;> grind only [Fits, → insert_fits, active_eq, ok.injEq, → emit_fits]

theorem refusal_fits {err} (takes : Takes s)
    (run : rules.Http1.server_rejected aR aM cB hH kK cC s err = ok next) : Fits s next 1 0 := by
  cases (server_rejected_iff ..).mp run with
  | overrun p _ none => cases none.symm.trans (takes.took p.hrr).1
  | insertNone p _ _ _ some row => exact absurd row (row_found aR aM cB hH kK cC takes p.hrr some)
  | inserted => grind only [Fits, → insert_fits, → emit_fits]

end Http1Timeout
