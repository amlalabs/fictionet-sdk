import Http1Engine.Effect.Http1.Decoded
import Http1Engine.Effect.Http1.EndOfStream
import Http1Engine.Effect.Http1.ReadMessage
import Http1Engine.Effect.Http1.Receive
import Http1Engine.Effect.Proto.Decoder
import Http1Engine.Lemmas.Runs.Server.ReadOrder
import Http1Engine.Lemmas.Runs.Common
import Http1Engine.Lemmas.Runs.HeadReport

/-! # Server engine invariant, limits, and frame lemmas

Defines `ServerCtx`, `ServerInv` (with named sub-invariants `ServerHeadOk`,
`ServerPausedOk`, `ServerBodyOk`, `ErrorsFinal`), row-error preservation lemmas,
frame lemmas (`of_sameCore`, `of_release_segment`, `of_dead`), and `server_new_inv`. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1 Http1Spec Http1Spec.Ref
open Http1EngineLengthBody (ok_eq_ok Ok Pushed olen Benign)
open Http1EngineRules (finalCount recvCount)

namespace Http1EngineRuns

set_option autoImplicit false

/-! ## Limits and `specDue` helpers -/

/-- The RFC `Limits` matching a translated decoder configuration. -/
def serverLim (l : fictionet_proto_http1.http1.head.Limits) : Limits :=
  { maxMethod := l.max_method.val
    maxTarget := l.max_target.val
    maxHeader := l.max_header.val
    maxFieldLine := l.max_field_line.val
    maxTrailer := l.max_trailer.val
    maxChunkExt := 0
    maxStatusLine := l.max_status_line.val }

theorem specDue_of_noDue_snoc_quiet {ch : Choices} {log : List ServerEvent} {e : ServerEvent}
    (hnot : ∀ i m v fs, e ≠ .recvRequest i m v fs)
    (hfin : finalCount (log ++ [e]) = finalCount log)
    {n : Nat} (hnd : ∀ k < n, ¬ Http1EngineRules.specDue ch log (finalCount log + k)) :
    ∀ k < n, ¬ Http1EngineRules.specDue ch (log ++ [e]) (finalCount (log ++ [e]) + k) := by
  intro k hk hsd
  rw [hfin] at hsd
  exact hnd k hk (Http1EngineRules.specDue_snoc_mono (fun m v fs => hnot _ m v fs) hsd)

theorem specDue_of_noDue_snoc_final {ch : Choices} {log : List ServerEvent}
    {i s : Nat} {c : Bool} (hf : isInformational s = false)
    {n : Nat} (hnd : ∀ k < n, ¬ Http1EngineRules.specDue ch log (finalCount log + k)) :
    ∀ k < n - 1, ¬ Http1EngineRules.specDue ch (log ++ [.sendResponse i s c])
      (finalCount (log ++ [.sendResponse i s c]) + k) := by
  intro k hk hsd
  have hfc : finalCount (log ++ [.sendResponse i s c]) = finalCount log + 1 := by
    rw [Http1EngineRules.finalCount_append, Http1EngineRules.finalCount_final hf]
  rw [hfc] at hsd
  have hpre : Http1EngineRules.specDue ch log (finalCount log + (k + 1)) :=
    Http1EngineRules.specDue_snoc_mono (e := .sendResponse i s c) (fun _ _ _ he => by cases he)
      (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hsd)
  exact hnd (k + 1) (by omega) hpre

theorem recv_empty_noDue {P : Usize} {ch : Choices} {r : connection.Rules P}
    (_hS : StrictServer ch) {log : List ServerEvent}
    {m : Bytes} {v : Version} {fs : List Field} {kind : BodyKind}
    (hf : framingF ch ⟨true, [], 0, fs⟩ = .ok kind)
    (hemp : ¬ contentFollows kind)
    (hI : Http1EngineRules.RulesInv ch r log)
    (hnd : ∀ k < r.pending.val, ¬ Http1EngineRules.specDue ch log (finalCount log + k))
    (hc : ServerEvent.close ∉ log) :
    ∀ k < r.pending.val + 1,
      ¬ Http1EngineRules.specDue ch (log ++ [.recvRequest (recvCount log) m v fs])
        (finalCount (log ++ [.recvRequest (recvCount log) m v fs]) + k) := by
  have L := hI.live hc
  have hfc : finalCount (log ++ [.recvRequest (recvCount log) m v fs]) = finalCount log := by
    rw [Http1EngineRules.finalCount_append]; rfl
  intro k hk hsd
  rw [hfc] at hsd
  by_cases hlt : k < r.pending.val
  · have hne : ∀ m' v' fs', ServerEvent.recvRequest (recvCount log) m v fs ≠
        ServerEvent.recvRequest (finalCount log + k) m' v' fs' := by
      intro _ _ _ he; injection he with h0; have := L.count; omega
    exact hnd k hlt (Http1EngineRules.specDue_snoc_mono hne hsd)
  · have keq : finalCount log + k = recvCount log := by have := L.count; omega
    rw [keq] at hsd
    obtain ⟨hsd⟩ := hsd
    rcases Http1EngineRules.mem_snoc.mp hsd.mem with hm1 | hm1
    · have := hI.recvLt _ _ _ _ hm1; omega
    · simp only [ServerEvent.recvRequest.injEq] at hm1
      obtain ⟨-, -, hfs_eq⟩ := hm1
      have hfr := hsd.framing
      rw [hfs_eq.2] at hfr
      have hfr' := (framingF_iff ch ⟨true, [], 0, fs⟩ (.ok hsd.k)).mp hfr
      rw [hf] at hfr'; cases hfr'
      exact hemp hsd.has_content

theorem content_end_clears_specDue {P : Usize} {ch : Choices} {r : connection.Rules P}
    {log : List ServerEvent} (hI : Http1EngineRules.RulesInv ch r log)
    (hc : ServerEvent.close ∉ log) (hpos : 0 < recvCount log) :
    ∀ k < r.pending.val,
      ¬ Http1EngineRules.specDue ch (log ++ [.recvContent (recvCount log - 1)])
        (finalCount (log ++ [.recvContent (recvCount log - 1)]) + k) := by
  have L := hI.live hc
  have hfc : finalCount (log ++ [.recvContent (recvCount log - 1)]) = finalCount log := by
    rw [Http1EngineRules.finalCount_append]; rfl
  intro k hk hsd
  rw [hfc] at hsd
  have hpre : Http1EngineRules.specDue ch log (finalCount log + k) :=
    Http1EngineRules.specDue_snoc_mono (e := .recvContent (recvCount log - 1)) (fun _ _ _ he => by cases he) hsd
  have hlast := L.lastDue k hk hpre
  have heq : finalCount log + k = recvCount log - 1 := by have := L.count; omega
  obtain ⟨hsd⟩ := hsd
  exact hsd.no_content (by rw [heq]; simp)

/-! ## Error-status preservation on rule rows -/

/-- Every recorded row error in `r` carries a non-informational HTTP status code. -/
def ErrorsFinal {P : Usize} (r : connection.Rules P) : Prop :=
  ∀ k < r.pending.val, ∀ info reason st,
    Http1EngineRules.rowAt r k = some info →
    info.error = some (reason, st) → isInformational st.val = false

theorem ErrorsFinal.of_rows {P : Usize} {r r' : connection.Rules P}
    (h : ErrorsFinal r) (hrows : r'.rows = r.rows) (hstart : r'.start = r.start)
    (hp : r'.pending = r.pending) : ErrorsFinal r' := by
  intro k hk info reason st hrow he
  unfold Http1EngineRules.rowAt at hrow
  rw [hrows, hstart] at hrow
  exact h k (hp ▸ hk) info reason st hrow he

/-- Metadata preserved by a rule transition that keeps ring indices and flags. -/
structure SameRuleMeta {P : Usize} (r r' : connection.Rules P) : Prop where
  pending : r'.pending = r.pending
  start : r'.start = r.start
  stop_processing : r'.stop_processing = r.stop_processing
  stop_requests : r'.stop_requests = r.stop_requests
  first : r'.first = r.first
  errors_from : ∀ k < r'.pending.val, ∀ info reason st,
    Http1EngineRules.rowAt r' k = some info → info.error = some (reason, st) →
    ∃ info0, Http1EngineRules.rowAt r k = some info0 ∧ info0.error = some (reason, st)

theorem SameRuleMeta.errors_final {P : Usize} {r r' : connection.Rules P}
    (m : SameRuleMeta r r') (herr : ErrorsFinal r) : ErrorsFinal r' := by
  intro k hk info reason st hrow he
  obtain ⟨info0, h0, he0⟩ := m.errors_from k hk info reason st hrow he
  exact herr k (m.pending ▸ hk) info0 reason st h0 he0

theorem rowAt_error_of_content_end {P : Usize} (r r' : connection.Rules P) (n : U64)
    (hst : r.start.val < P.val) (hpP : r.pending.val ≤ P.val)
    (h : connection.Rules.content_end r n = ok r') : SameRuleMeta r r' := by
  rcases Http1EngineRules.content_end_ok r n r' hst hpP h with ⟨rfl, -⟩ | ⟨info0, rows', hp⟩
  · exact { pending := rfl, start := rfl, stop_processing := rfl, stop_requests := rfl,
            first := rfl, errors_from := fun _ _ info _ _ hk he => ⟨info, hk, he⟩ }
  · have hst' := hp.state; subst hst'
    refine { pending := rfl, start := rfl, stop_processing := rfl, stop_requests := rfl,
             first := rfl, errors_from := fun k hk info reason st hrow he => ?_ }
    dsimp only at hk
    have := hp.rows_eq k (by omega)
    rw [hrow] at this
    split at this
    · rename_i hkeq; cases this; exact ⟨info0, hkeq ▸ hp.row, he⟩
    · exact ⟨info, this.symm, he⟩

theorem rowAt_error_of_content {P : Usize} (r r' : connection.Rules P) (n : U64)
    (hst : r.start.val < P.val) (hpP : r.pending.val ≤ P.val)
    (h : connection.Rules.content r n = ok r') : SameRuleMeta r r' := by
  rcases Http1EngineRules.content_ok r n r' hst hpP h with ⟨rfl, -⟩ | ⟨info0, rows', hp⟩
  · exact { pending := rfl, start := rfl, stop_processing := rfl, stop_requests := rfl,
            first := rfl, errors_from := fun _ _ info _ _ hk he => ⟨info, hk, he⟩ }
  · have hst' := hp.state; subst hst'
    refine { pending := rfl, start := rfl, stop_processing := rfl, stop_requests := rfl,
             first := rfl, errors_from := fun k hk info reason st hrow he => ?_ }
    dsimp only at hk
    have := hp.rows_eq k (by omega)
    rw [hrow] at this
    split at this
    · rename_i hkeq; cases this; exact ⟨info0, hkeq ▸ hp.row, he⟩
    · exact ⟨info, this.symm, he⟩

theorem ReadOrder.content {P : Usize} {r r' : connection.Rules P} {d : Read} {n : U64}
    (order : ReadOrder r d) (hs : r.start.val < P.val) (hp : r.pending.val ≤ P.val)
    (run : connection.Rules.content r n = ok r') : ReadOrder r' d := by
  rcases Http1EngineRules.content_ok r n r' hs hp run with ⟨rfl, -⟩ | ⟨_, _, h⟩
  · exact order
  · exact order.update hp (by rw [h.state]) h.row h.rows_eq rfl

/-- Metadata after `content_failed`. -/
structure ContentFailedMeta {P : Usize} (r r' : connection.Rules P) : Prop where
  stop_requests : r'.stop_requests = true
  stop_processing : r'.stop_processing = r.stop_processing
  pending : r'.pending = r.pending
  first : r'.first = r.first
  order : ∀ {d}, ReadOrder r d → ReadOrder r' d
  errors_final : ErrorsFinal r'

theorem rowAt_error_of_content_failed {P : Usize} (r r' : connection.Rules P) (n : U64)
    (reason0 : fictionet_engine_http1.Error) (st0 : U16) (hst0 : isInformational st0.val = false)
    (hst : r.start.val < P.val) (hpP : r.pending.val ≤ P.val)
    (h : connection.Rules.content_failed r n reason0 st0 = ok r')
    (herr : ErrorsFinal r) : ContentFailedMeta r r' := by
  rcases Http1EngineRules.content_failed_ok r n reason0 st0 r' hst hpP h with ⟨rfl, -⟩ |
    ⟨info0, rows', e', hp⟩
  · exact { stop_requests := rfl, stop_processing := rfl, pending := rfl, first := rfl,
            order := fun h => h,
            errors_final := herr }
  · have hst' := hp.state; subst hst'
    refine { stop_requests := rfl, stop_processing := rfl, pending := rfl, first := rfl,
             order := fun h => h.update hpP rfl hp.row hp.rows_eq rfl,
             errors_final := fun k hk info reason st hrow he => ?_ }
    dsimp only at hk
    have := hp.rows_eq k (by omega)
    rw [hrow] at this
    split at this
    · cases this
      unfold Http1EngineRules.failedInfo at he
      cases e0 : info0.error with
      | some p =>
        rw [e0] at he; dsimp only at he
        exact herr _ hp.in_range info0 reason st hp.row (by rw [e0]; exact he)
      | none =>
        rw [e0] at he; cases he; exact hst0
    · exact herr k hk info reason st this.symm he

/-- Metadata after `process` or `processed`. -/
structure WorkRuleMeta {P : Usize} (r r' : connection.Rules P) : Prop where
  stop_requests : r'.stop_requests = r.stop_requests
  stop_processing : r'.stop_processing = r.stop_processing
  pending : r'.pending = r.pending
  first : r'.first = r.first
  order : ∀ {d}, ReadOrder r d → ReadOrder r' d
  errors_final : ErrorsFinal r'

theorem rowAt_error_of_process {P : Usize} (r r' : connection.Rules P) (n : U64) (b : Bool)
    (hst : r.start.val < P.val) (hpP : r.pending.val ≤ P.val)
    (h : connection.Rules.process r n = ok (b, r')) (herr : ErrorsFinal r) :
    WorkRuleMeta r r' := by
  rcases Http1EngineRules.process_ok r n (b, r') hst hpP h with ⟨-, h2⟩ | ⟨-, info0, rows', hp⟩
  · dsimp only at h2; subst h2
    exact { stop_requests := rfl, stop_processing := rfl, pending := rfl, first := rfl,
            order := fun h => h, errors_final := herr }
  · have hst' := hp.state; dsimp only at hst'; subst hst'
    refine { stop_requests := rfl, stop_processing := rfl, pending := rfl, first := rfl,
             order := fun h => h.update hpP rfl hp.row hp.rows_eq rfl,
             errors_final := fun k hk info reason st hrow he => ?_ }
    dsimp only at hk
    have := hp.rows_eq k (by omega)
    rw [hrow] at this
    split at this
    · cases this; exact herr _ hp.in_range info0 reason st hp.row he
    · exact herr k hk info reason st this.symm he

theorem rowAt_error_of_processed {P : Usize} (r r' : connection.Rules P) (n : U64) (b : Bool)
    (hst : r.start.val < P.val) (hpP : r.pending.val ≤ P.val)
    (h : connection.Rules.processed r n = ok (b, r')) (herr : ErrorsFinal r) :
    WorkRuleMeta r r' := by
  rcases Http1EngineRules.processed_ok r n (b, r') hst hpP h with ⟨-, h2⟩ | ⟨-, info0, rows', hp⟩
  · dsimp only at h2; subst h2
    exact { stop_requests := rfl, stop_processing := rfl, pending := rfl, first := rfl,
            order := fun h => h, errors_final := herr }
  · have hst' := hp.state; dsimp only at hst'; subst hst'
    refine { stop_requests := rfl, stop_processing := rfl, pending := rfl, first := rfl,
             order := fun h => h.update hpP rfl hp.row hp.rows_eq rfl,
             errors_final := fun k hk info reason st hrow he => ?_ }
    dsimp only at hk
    have := hp.rows_eq k (by omega)
    rw [hrow] at this
    split at this
    · cases this; exact herr _ hp.in_range info0 reason st hp.row he
    · exact herr k hk info reason st this.symm he

/-- Metadata after `final_sent`. -/
structure FinalSentMeta {P : Usize} (r r' : connection.Rules P) (cl : Bool) : Prop where
  pending : r'.pending.val = r.pending.val - 1
  first : r'.first.val = (r.first.val + 1) % 2 ^ 64
  close_true : cl = true → r'.stop_processing = true ∧ r'.stop_requests = true
  close_false : cl = false → r'.stop_processing = r.stop_processing ∧ r'.stop_requests = r.stop_requests
  order : ∀ {d}, ReadOrder r d → ReadOrder r' d
  errors_final : ErrorsFinal r'

theorem rowAt_error_of_final_sent {P : Usize} (r r' : connection.Rules P) (cl : Bool)
    (_hpos : 0 < P.val) (hst : r.start.val < P.val) (hpn : 0 < r.pending.val)
    (h : connection.Rules.final_sent r cl = ok r') (herr : ErrorsFinal r) :
    FinalSentMeta r r' cl := by
  obtain ⟨r1, hrm, rfl⟩ := Http1EngineRules.final_sent_ok r cl r' h
  rcases Http1EngineRules.remove_oldest_ok r r1 hrm with ⟨-, h0 | h0⟩ | ⟨info1, hR⟩
  · omega
  · omega
  · have shift (k : Nat) (info : connection.Info) (hrow : Http1EngineRules.rowAt r1 k = some info) :
        Http1EngineRules.rowAt r (k + 1) = some info := by
      unfold Http1EngineRules.rowAt at hrow ⊢
      rw [hR.rows, hR.start] at hrow
      have hmod : ((r.start.val + 1) % P.val + k) % P.val = (r.start.val + (k + 1)) % P.val := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
      rwa [hmod] at hrow
    refine {
      pending := hR.pending, first := hR.first
      close_true := fun hc => by subst hc; simp
      close_false := fun hc => by subst hc; simp [hR.stopProc, hR.stopReq]
      order := fun old k hk info atRow inc => by
        change k < r1.pending.val at hk
        rw [hR.pending] at hk
        obtain ⟨last, rest⟩ := old (k+1) (by omega) info (shift k info atRow) inc
        exact ⟨by change k + 1 = r1.pending.val; rw [hR.pending]; omega, rest⟩
      errors_final := fun k hk info reason st hrow he => ?_
    }
    exact herr (k + 1) (by rw [hR.pending] at hk; omega) info reason st (shift k info hrow) he

theorem rowAt_error_of_receive_request {P : Usize} (r r' : connection.Rules P)
    (info0 : connection.Info) (o : Option U64)
    (hst : r.start.val < P.val) (hpP : r.pending.val ≤ P.val)
    (h : connection.Rules.receive_request r info0 = ok (o, r'))
    (hinfo0 : ∀ reason st, info0.error = some (reason, st) → isInformational st.val = false)
    (herr : ErrorsFinal r) : ErrorsFinal r' := by
  rcases Http1EngineRules.receive_request_ok r info0 (o, r') hst hpP h with ⟨-, h2⟩ | ⟨r1, hp⟩
  · dsimp only at h2; subst h2; exact herr
  · intro k hk info reason st hrow he
    have hrow1 : Http1EngineRules.rowAt r1 k = some info := by
      unfold Http1EngineRules.rowAt at hrow ⊢; rw [← hp.rows, ← hp.start]; exact hrow
    have hk' : k ≤ r.pending.val := by
      have hp1 : r'.pending.val = r.pending.val + 1 := by rw [hp.pending, hp.inserted.pending]
      omega
    have hr1 := hp.inserted.rows k (by have := hp.inserted.room; omega)
    rw [hrow1] at hr1
    split at hr1
    · cases hr1; exact hinfo0 reason st he
    · rename_i hne
      exact herr k (by omega) info reason st hr1.symm he

/-! ## The server engine invariant -/

section ServerInvDefs

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Fixed server configuration and decoder scan specification for one run. -/
structure ServerCtx (ch : Choices) (config : Config) (HEAD LINES : Usize) where
  strict : StrictServer ch
  invTe : ch.invalidTeUntilClose = false
  honorKA : ch.honorKeepAlive = true
  maxContent : config.decoder.max_content.val = ch.maxContent
  hb : fictionet_proto_http1.http1.lines.Bounds
  scan : Http1Rfc.ScanSpec LINES (Http1Rfc.Lines.srvLB (serverLim config.decoder.limits)) hb
  headBound : ∀ w n, n ≤ w.length →
    Http1BridgeLinesFacts.NoDec (Http1Rfc.Lines.srvLB (serverLim config.decoder.limits)) w n → n < HEAD.val
  fit32 : (serverLim config.decoder.limits).maxMethod +
    (serverLim config.decoder.limits).maxTarget +
    (serverLim config.decoder.limits).maxHeader + 15 < 4294967296
  /-- The limits leave room for the engine's own error response. -/
  error_fits : errorFits LINES config = true

/-- Server invariant when `read = .Head` on a live connection. -/
structure ServerHeadOk {ch : Choices} {config : Config} (ctx : ServerCtx ch config HEAD LINES)
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (log : List ServerEvent) : Prop where
  open_req : s.rules.stop_requests = false
  not_again : s.reading.again = false
  no_due : ∀ k < s.rules.pending.val, ¬ Http1EngineRules.specDue ch log (finalCount log + k)
  started_head : s.reading.started = true →
    s.rules.pending.val < PENDING.val ∧ ∃ q, Http1Rfc.HeadAt ctx.scan s.decoder q

/-- Server invariant when `read = .Paused` on a live connection. -/
structure ServerPausedOk (ch : Choices)
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (log : List ServerEvent) : Prop where
  not_started : s.reading.started = false
  not_again : s.reading.again = false
  no_due : ∀ k < s.rules.pending.val, ¬ Http1EngineRules.specDue ch log (finalCount log + k)

/-- Server invariant when `read = .Body rd` on a live connection. -/
structure ServerBodyOk (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (log : List ServerEvent) (rd : Receiving) : Prop where
  open_proc : s.rules.stop_processing = false
  recv_pos : 0 < Http1EngineRules.recvCount log
  number_eq : rd.number.val = (Http1EngineRules.recvCount log - 1) % 2 ^ 64
  not_to_close : rd.to_close = false
  close_stops : rd.close = true → s.rules.stop_requests = true
  started : s.reading.started = true
  not_head : s.decoder.state ≠ .Head
  not_stopped : ∀ a, s.decoder.state ≠ .Stopped a

/-- Full server state invariant coupled with a valid RFC 9112 event log `log`. -/
structure ServerInv {ch : Choices} {config : Config} (ctx : ServerCtx ch config HEAD LINES)
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (log : List ServerEvent) : Prop where
  is_server : s.server = true
  cfg : s.config = config
  dec_server : s.decoder.server = true
  dec_config : s.decoder.config = config.decoder
  dec_hb : s.decoder.head_bounds = ctx.hb
  rules_inv : Http1EngineRules.RulesInv ch s.rules log
  trace_ok : ServerTraceOk ch true (fun _ => false) log
  exch : s.connection.live = true → ExchangesOk true s.exchanges s.oldest s.rules
  no_handoff : s.connection.live = true → s.pending_handoff = none
  seg_bound : ∀ held, s.segment = some held → olen held.bytes ≤ config.stream_segment.val
  again_started : s.connection.live = true → s.reading.again = true → s.reading.started = true
  again_seg : s.connection.live = true → s.reading.again = true → s.segment ≠ none
  stop_shape : s.connection.live = true → s.rules.stop_processing = true →
    (s.write = .Ended ∨ ∃ w, s.write = .Body w ∧ w.close.closing = true) ∧
    (s.read = .Discard ∨ s.read = .Ended)
  closed_log : (s.connection.live = false ∨ s.write = .Ended) → ServerEvent.close ∈ log
  head_ok : s.connection.live = true → s.read = .Head → ServerHeadOk ctx s log
  paused_ok : s.connection.live = true → s.read = .Paused → ServerPausedOk ch s log
  body_ok : ∀ rd, s.connection.live = true → s.read = .Body rd → ServerBodyOk s log rd
  discard_ok : s.connection.live = true → (s.read = .Discard ∨ s.read = .Ended) → s.rules.stop_requests = true
  order : s.connection.live = true → s.rules.stop_processing = false → ReadOrder s.rules s.read
  errors_final : ErrorsFinal s.rules

/-- Frame lemma: `ServerInv` ignores `carry` and `below` changes. -/
theorem ServerInv.of_sameCore_cb {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log) (hsc : SameCore { s with carry := s'.carry, below := s'.below } s') :
    ServerInv ctx s' log where
  is_server := hsc.server.trans hI.is_server
  cfg := hsc.config.trans hI.cfg
  dec_server := by rw [hsc.decoder]; exact hI.dec_server
  dec_config := by rw [hsc.decoder]; exact hI.dec_config
  dec_hb := by rw [hsc.decoder]; exact hI.dec_hb
  rules_inv := by rw [hsc.rules]; exact hI.rules_inv
  trace_ok := hI.trace_ok
  exch := by rw [hsc.connection, hsc.exchanges, hsc.oldest, hsc.rules]; exact hI.exch
  no_handoff := by rw [hsc.connection, hsc.handoff]; exact hI.no_handoff
  seg_bound := by rw [hsc.segment]; exact hI.seg_bound
  again_started := by rw [hsc.connection, hsc.reading]; exact hI.again_started
  again_seg := by rw [hsc.connection, hsc.reading, hsc.segment]; exact hI.again_seg
  stop_shape := by rw [hsc.connection, hsc.rules, hsc.write, hsc.read]; exact hI.stop_shape
  closed_log := by rw [hsc.connection, hsc.write]; exact hI.closed_log
  head_ok hl hr := by
    have h0 := hI.head_ok (hsc.connection ▸ hl) (hsc.read ▸ hr)
    exact { open_req := by rw [hsc.rules]; exact h0.open_req,
            not_again := by rw [hsc.reading]; exact h0.not_again,
            no_due := by rw [hsc.rules]; exact h0.no_due,
            started_head := by rw [hsc.reading, hsc.rules, hsc.decoder]; exact h0.started_head }
  paused_ok hl hr := by
    have h0 := hI.paused_ok (hsc.connection ▸ hl) (hsc.read ▸ hr)
    exact { not_started := by rw [hsc.reading]; exact h0.not_started,
            not_again := by rw [hsc.reading]; exact h0.not_again,
            no_due := by rw [hsc.rules]; exact h0.no_due }
  body_ok rd hl hr := by
    have h0 := hI.body_ok rd (hsc.connection ▸ hl) (hsc.read ▸ hr)
    exact { open_proc := by rw [hsc.rules]; exact h0.open_proc,
            recv_pos := h0.recv_pos, number_eq := h0.number_eq, not_to_close := h0.not_to_close,
            close_stops := by rw [hsc.rules]; exact h0.close_stops,
            started := by rw [hsc.reading]; exact h0.started,
            not_head := by rw [hsc.decoder]; exact h0.not_head,
            not_stopped := by rw [hsc.decoder]; exact h0.not_stopped }
  discard_ok := by rw [hsc.connection, hsc.read, hsc.rules]; exact hI.discard_ok
  order := by rw [hsc.connection, hsc.rules, hsc.read]; exact hI.order
  errors_final := by rw [hsc.rules]; exact hI.errors_final

/-- Frame lemma: `ServerInv` ignores `below` changes. -/
theorem ServerInv.of_sameCore_below {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log) (hsc : SameCore { s with below := s'.below } s') :
    ServerInv ctx s' log :=
  hI.of_sameCore_cb
    { server := hsc.server, config := hsc.config, rules := hsc.rules, read := hsc.read,
      write := hsc.write, connection := hsc.connection, decoder := hsc.decoder,
      reading := hsc.reading, segment := hsc.segment, carry := rfl,
      below := hsc.below, exchanges := hsc.exchanges, oldest := hsc.oldest, handoff := hsc.handoff }

/-- Frame lemma: `SameCore` preserves `ServerInv` verbatim. -/
theorem ServerInv.of_sameCore {ch : Choices} {config : Config} {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log) (hsc : SameCore s s') : ServerInv ctx s' log :=
  hI.of_sameCore_cb
    { server := hsc.server, config := hsc.config, rules := hsc.rules, read := hsc.read,
      write := hsc.write, connection := hsc.connection, decoder := hsc.decoder,
      reading := hsc.reading, segment := hsc.segment, carry := rfl,
      below := rfl, exchanges := hsc.exchanges, oldest := hsc.oldest, handoff := hsc.handoff }

/-- Frame lemma: clearing the held segment and `again` preserves `ServerInv`. -/
theorem ServerInv.of_release_segment {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log) (hrel : ReleaseSegmentOutcome s s') :
    ServerInv ctx s' log ∧ s'.user = s.user := by
  cases hrel with
  | kept h => subst h; exact ⟨hI, rfl⟩
  | cleared h =>
    subst h
    refine ⟨{
      is_server := hI.is_server, cfg := hI.cfg, dec_server := hI.dec_server
      dec_config := hI.dec_config, dec_hb := hI.dec_hb, rules_inv := hI.rules_inv
      trace_ok := hI.trace_ok, exch := hI.exch, no_handoff := hI.no_handoff
      seg_bound := fun _ hc => by cases hc
      again_started := fun _ h => by cases h
      again_seg := fun _ h => by cases h
      stop_shape := hI.stop_shape, closed_log := hI.closed_log
      head_ok := fun hl hhd =>
        let h0 := hI.head_ok hl hhd
        { open_req := h0.open_req, not_again := rfl, no_due := h0.no_due, started_head := h0.started_head }
      paused_ok := fun hl hpa =>
        let h0 := hI.paused_ok hl hpa
        { not_started := h0.not_started, not_again := rfl, no_due := h0.no_due }
      body_ok := fun rd hl hbd =>
        let h0 := hI.body_ok rd hl hbd
        { open_proc := h0.open_proc, recv_pos := h0.recv_pos, number_eq := h0.number_eq,
          not_to_close := h0.not_to_close, close_stops := h0.close_stops,
          started := h0.started, not_head := h0.not_head, not_stopped := h0.not_stopped }
      order := hI.order
      discard_ok := hI.discard_ok, errors_final := hI.errors_final
    }, rfl⟩

/-- Frame lemma: any non-live server state satisfies `ServerInv` from minimal fields. -/
theorem ServerInv.of_dead {ch : Choices} {config : Config} {ctx : ServerCtx ch config HEAD LINES}
    {s : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hsrv : s.server = true) (hcfg : s.config = config)
    (hds : s.decoder.server = true) (hdc : s.decoder.config = config.decoder)
    (hdhb : s.decoder.head_bounds = ctx.hb)
    (hri : Http1EngineRules.RulesInv ch s.rules log)
    (htr : ServerTraceOk ch true (fun _ => false) log)
    (hseg : ∀ held, s.segment = some held → olen held.bytes ≤ config.stream_segment.val)
    (hdead : s.connection.live = false) (hcl : ServerEvent.close ∈ log)
    (herr : ErrorsFinal s.rules) : ServerInv ctx s log where
  is_server := hsrv
  cfg := hcfg
  dec_server := hds
  dec_config := hdc
  dec_hb := hdhb
  rules_inv := hri
  trace_ok := htr
  exch hl := by rw [hdead] at hl; cases hl
  no_handoff hl := by rw [hdead] at hl; cases hl
  seg_bound := hseg
  again_started hl := by rw [hdead] at hl; cases hl
  again_seg hl := by rw [hdead] at hl; cases hl
  stop_shape hl _ := by rw [hdead] at hl; cases hl
  closed_log _ := hcl
  head_ok hl _ := by rw [hdead] at hl; cases hl
  paused_ok hl _ := by rw [hdead] at hl; cases hl
  body_ok _ hl _ := by rw [hdead] at hl; cases hl
  discard_ok hl _ := by rw [hdead] at hl; cases hl
  order hl := by rw [hdead] at hl; cases hl
  errors_final := herr

/-- Whether a queued engine event is not `Event.RequestHead`. -/
def NoReqHead (e : Event B) : Prop :=
  match e with | Event.RequestHead _ => False | _ => True

theorem noReqHead_of_benign {e : Event B} (h : Benign e) : NoReqHead e := by
  cases e <;> simp [Benign, NoReqHead] at h ⊢

/-! ## Initial state -/

theorem server_initial {opened : fictionet_core.Time} (ch : Choices) (config : Config) (knowledge : K) (clock : C)
    (hS : StrictServer ch) (hinv : ch.invalidTeUntilClose = false)
    (hka : ch.honorKeepAlive = true) (hmc : config.decoder.max_content.val = ch.maxContent)
    (s0 : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hnew : Http1.new HEAD LINES PENDING USER WIRE aR aM cB hH kK cC opened config true knowledge clock =
      ok (some s0)) :
    ∃ ctx : ServerCtx ch config HEAD LINES, ServerInv ctx s0 [] := by
  obtain ⟨d0, r, t, hn⟩ := http1_new_effect aR aM cB hH kK cC config true knowledge clock s0 hnew
  have hmade := Http1DecoderRequest.server_made config.decoder d0 hn.decoder_new
  revert hmade
  simp only [and_imp]
  intro hsrv hcfg hhb _ hfits
  have hB := Http1BridgeLines.bounds_shape config.decoder.limits true true d0.head_bounds hhb
  have hL := Http1BridgeLines.bounds_capacity config.decoder.limits true true d0.head_bounds
    HEAD.val LINES.val hfits hhb
  have heq := Http1Rfc.lbOf_server config.decoder.limits d0.head_bounds
    (serverLim config.decoder.limits) hhb rfl rfl rfl rfl
  have S := Http1Rfc.scanSpec_tracks true d0.head_bounds hB hL
  rw [heq] at S
  have h13 : config.decoder.limits.max_method.val + config.decoder.limits.max_target.val +
      config.decoder.limits.max_header.val + 19 ≤ HEAD.val ∧ HEAD.val ≤ 4294967295 := by
    revert hfits
    simp only [Http1BridgeDecoder.Fits, and_imp]
    intro h1 _ _ h3 _ _ _
    exact ⟨h1, h3⟩
  obtain ⟨h1, h3⟩ := h13
  have hHEAD : ∀ w n, n ≤ w.length →
      Http1BridgeLinesFacts.NoDec (Http1Rfc.Lines.srvLB (serverLim config.decoder.limits)) w n → n < HEAD.val := by
    intro w n hn0 hnd
    have := Http1Rfc.Lines.unsettled_le (serverLim config.decoder.limits) w n hn0 hnd
    dsimp [serverLim] at this
    omega
  let ctx : ServerCtx ch config HEAD LINES :=
    { strict := hS, invTe := hinv, honorKA := hka, maxContent := hmc,
      hb := d0.head_bounds, scan := S, headBound := hHEAD,
      fit32 := by dsimp [serverLim]; omega
      error_fits := ((Bool.and_eq_true _ _).mp hn.config_fits).2 }
  have hri := server_new_inv_any ch config.failed_pipeline hn.pending_pos r hn.rules_new
  have htr : t.rows.val = List.replicate PENDING.val none := by
    obtain ⟨t', ht', hrep⟩ := TableProofs.new_spec U64 (Exchange H) PENDING
    have hte := hn.table_new; rw [ht'] at hte; simp only [ok_eq_ok] at hte; subst hte; exact hrep
  have hrn := Http1EngineRules.rules_new_post hn.rules_new
  have hrp : r.pending.val = 0 := by rw [hrn.pending]; rfl
  refine ⟨ctx, {
    is_server := hn.server_eq, cfg := hn.config_eq
    dec_server := by rw [hn.decoder_eq]; exact hsrv
    dec_config := by rw [hn.decoder_eq]; exact hcfg
    dec_hb := by rw [hn.decoder_eq]
    rules_inv := by rw [hn.rules_eq]; exact hri
    trace_ok := serverTraceOk_nil ch true (fun _ => false)
    exch := fun _ => by rw [hn.exchanges_eq, hn.oldest_eq, hn.rules_eq]; exact exchanges_new t htr r hrp _
    no_handoff := fun _ => hn.handoff_eq
    seg_bound := fun _ hc => by rw [hn.segment_eq] at hc; cases hc
    again_started := fun _ h => by rw [hn.again_eq] at h; cases h
    again_seg := fun _ h => by rw [hn.again_eq] at h; cases h
    stop_shape := fun _ h => by rw [hn.rules_eq, hrn.stop_processing] at h; cases h
    closed_log := fun h => by rcases h with h | h; (rw [hn.live_eq] at h; cases h); (rw [hn.write_eq] at h; cases h)
    head_ok := fun _ _ => {
      open_req := by rw [hn.rules_eq, hrn.stop_requests]
      not_again := hn.again_eq
      no_due := fun k hk => by rw [hn.rules_eq, hrp] at hk; omega
      started_head := fun hs => by rw [hn.started_eq] at hs; cases hs
    }
    paused_ok := fun _ h => by rw [hn.read_eq] at h; cases h
    body_ok := fun _ _ h => by rw [hn.read_eq] at h; cases h
    discard_ok := fun _ h => by rcases h with h | h <;> (rw [hn.read_eq] at h; cases h)
    order := fun _ _ k hk => by rw [hn.rules_eq, hrp] at hk; omega
    errors_final := fun k hk => by rw [hn.rules_eq, hrp] at hk; omega
  }⟩

theorem server_new_inv {opened : fictionet_core.Time} (ch : Choices) (config : Config) (knowledge : K) (clock : C)
    (hS : StrictServer ch) (hinv : ch.invalidTeUntilClose = false)
    (hka : ch.honorKeepAlive = true) (hmc : config.decoder.max_content.val = ch.maxContent)
    (_hHu : HEAD.val < Usize.max) (_hsegMax : config.stream_segment.val < Usize.max)
    (s0 : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hnew : Http1.new HEAD LINES PENDING USER WIRE aR aM cB hH kK cC opened config true knowledge clock =
      ok (some s0)) :
    ∃ ctx : ServerCtx ch config HEAD LINES, ServerInv ctx s0 [] :=
  server_initial aR aM cB hH kK cC ch config knowledge clock hS hinv hka hmc s0 hnew

end ServerInvDefs

end Http1EngineRuns
