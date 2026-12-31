import Http1Engine.Lemmas.Runs.Common
import Http1Engine.Lemmas.Runs.ClientReport
import Http1Engine.Lemmas.Runs.Server.Inv
import Http1DecoderResponse
import Http1DecoderRespStep
import Http1DecoderRespRun
import Http1DecoderRespLines

/-! # Client invariant, trace helpers, and close/send transitions

Defines `ClientCtx`, `ClientInvFull` (with named sub-structures for head, body,
and close-due states), frame lemmas (`of_sameCore`, `of_release_segment`,
`client_closed_inv`), `client_new_inv`, and close/half-close/hand-over/
`finish_sending` step preservation. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1 Http1Spec Http1Spec.Ref
open Http1EngineLengthBody (ok_eq_ok Ok Pushed olen Benign)

namespace Http1EngineRuns

set_option autoImplicit false

/-! ## Response framing and trace helpers -/

theorem framingF_interim_none {ch : Choices} {m : Bytes} {st : Nat} {fs : List Field}
    {kind : BodyKind} (hf : framingF ch ⟨false, m, st, fs⟩ = .ok kind)
    (h1xx : isInformational st = true) (h101 : st ≠ 101) :
    kind = .none := by
  unfold framingF at hf
  have hns : isSuccessful st = false := Http1EngineRules.not_successful_of_informational h1xx
  simp [h1xx, h101, hns] at hf
  exact hf.symm

theorem framingF_ne_switched {ch : Choices} {m : Bytes} {st : Nat} {fs : List Field}
    {kind : BodyKind} (hf : framingF ch ⟨false, m, st, fs⟩ = .ok kind)
    (h101 : st ≠ 101) :
    kind ≠ .switched := by
  intro hk; subst hk
  unfold framingF at hf
  split at hf
  · split at hf
    · rename_i h101'; simp at h101'; exact h101 h101'
    · split at hf <;> simp at hf
  · split at hf
    · simp at hf
    · cases hte : combinedValue fs (str "Transfer-Encoding") with
      | none =>
        rw [hte] at hf; dsimp only at hf
        cases hcl : contentLengthF ch fs <;> rw [hcl] at hf <;> simp at hf
      | some tv =>
        rw [hte] at hf; dsimp only at hf
        split at hf
        · simp at hf
        · cases hpt : parseTransferEncoding tv with
          | none => rw [hpt] at hf; dsimp only at hf; split at hf <;> simp at hf
          | some tcs => rw [hpt] at hf; dsimp only at hf; split at hf <;> simp at hf

theorem framingF_tunnel_iff {ch : Choices} {m : Bytes} {st : Nat} {fs : List Field}
    {kind : BodyKind} (hf : framingF ch ⟨false, m, st, fs⟩ = .ok kind)
    (h101 : st ≠ 101) :
    kind = .tunnel ↔ (m = str "CONNECT" ∧ isSuccessful st = true) := by
  unfold framingF at hf
  split at hf
  · rename_i h1
    split at hf
    · rename_i h101'; simp at h101'; exact absurd h101' h101
    · split at hf
      · rename_i hc
        simp only [Except.ok.injEq] at hf; subst hf
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact ⟨fun _ => hc, fun _ => rfl⟩
      · rename_i hnc
        simp only [Except.ok.injEq] at hf; subst hf
        simp only [Bool.and_eq_true, beq_iff_eq] at hnc
        exact ⟨fun h => (by cases h), fun h => absurd h hnc⟩
  · split at hf
    · rename_i hc
      simp only [Except.ok.injEq] at hf; subst hf
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨fun _ => ⟨hc.1.2, hc.2⟩, fun _ => rfl⟩
    · rename_i hnc
      have hnc' : ¬ (m = str "CONNECT" ∧ isSuccessful st = true) := by
        intro ⟨hm, hs⟩; exact hnc (by simp [hm, hs])
      have hnt : kind ≠ .tunnel := by
        intro hk; subst hk
        cases hte : combinedValue fs (str "Transfer-Encoding") with
        | none =>
          rw [hte] at hf; dsimp only at hf
          cases hcl : contentLengthF ch fs <;> rw [hcl] at hf <;> simp at hf
        | some tv =>
          rw [hte] at hf; dsimp only at hf
          split at hf
          · simp at hf
          · cases hpt : parseTransferEncoding tv with
            | none => rw [hpt] at hf; dsimp only at hf; split at hf <;> simp at hf
            | some tcs => rw [hpt] at hf; dsimp only at hf; split at hf <;> simp at hf
      exact ⟨fun h => absurd h hnt, fun h => absurd h hnc'⟩

theorem kindAgrees_toClose {rk : fictionet_proto_http1.http1.head.BodyKind} {sk : BodyKind}
    (h : Http1Bridge.Head.KindAgrees rk sk) :
    (match rk with | .UntilClose => true | _ => false) = toClose sk := by
  cases rk <;> cases sk <;> simp [Http1Bridge.Head.KindAgrees, toClose] at h ⊢

theorem client_closeDue_snoc_send {ch : Choices} {log : List ClientEvent} {m : Bytes} {c : Bool} :
    ¬ ClientEvent.closeDue ch (log ++ [.sendRequest m c]) := by
  unfold ClientEvent.closeDue
  simp only [not_exists, not_and]
  intro pre m' s' v' fs' t' heq _
  cases List.append_inj_right' heq rfl

theorem client_closeDue_snoc_unsolicited {ch : Choices} {log : List ClientEvent} :
    ¬ ClientEvent.closeDue ch (log ++ [.recvUnsolicited]) := by
  unfold ClientEvent.closeDue
  simp only [not_exists, not_and]
  intro pre m' s' v' fs' t' heq _
  cases List.append_inj_right' heq rfl

theorem client_closeDue_snoc_recv_iff {ch : Choices} {log : List ClientEvent}
    {m : Bytes} {s : Nat} {v : Version} {fs : List Field} {t : Bool} :
    ClientEvent.closeDue ch (log ++ [.recvResponse m s v fs t]) ↔
      responseClosesAfter ch s v fs t ∨
        ((∃ m', ClientEvent.sendRequest m' true ∈ log) ∧ isInformational s = false ∧
          sends log = finals log + 1) := by
  constructor
  · unfold ClientEvent.closeDue
    simp only [forall_exists_index, and_imp]
    intro pre m' s' v' fs' t' heq hdue
    have hpre := List.append_inj_left' heq rfl
    have hlast := List.append_inj_right' heq rfl
    cases hpre
    cases hlast
    exact hdue
  · intro hdue
    unfold ClientEvent.closeDue
    exists log, m, s, v, fs, t

theorem client_noSwitch_snoc_send {log : List ClientEvent} {m : Bytes} {c : Bool}
    (hsw : ¬ ∃ e ∈ log, Http1EngineRules.ClientEvent.switches e) :
    ¬ ∃ e ∈ log ++ [.sendRequest m c], Http1EngineRules.ClientEvent.switches e :=
  Http1EngineRules.noSwitch_snoc hsw (fun h => h)

theorem client_noSwitch_snoc_unsolicited {log : List ClientEvent}
    (hsw : ¬ ∃ e ∈ log, Http1EngineRules.ClientEvent.switches e) :
    ¬ ∃ e ∈ log ++ [.recvUnsolicited], Http1EngineRules.ClientEvent.switches e :=
  Http1EngineRules.noSwitch_snoc hsw (fun h => h)

theorem client_noSwitch_snoc_interim {log : List ClientEvent} {m : Bytes} {s : Nat}
    {v : Version} {fs : List Field} (h1xx : isInformational s = true) (h101 : s ≠ 101)
    (hsw : ¬ ∃ e ∈ log, Http1EngineRules.ClientEvent.switches e) :
    ¬ ∃ e ∈ log ++ [.recvResponse m s v fs false], Http1EngineRules.ClientEvent.switches e :=
  Http1EngineRules.noSwitch_snoc hsw (fun h => by
    rcases h with rfl | ⟨-, hs⟩
    · exact h101 rfl
    · rw [Http1EngineRules.not_successful_of_informational h1xx] at hs; cases hs)

theorem client_noSwitch_snoc_final {log : List ClientEvent} {m : Bytes} {s : Nat}
    {v : Version} {fs : List Field} {t : Bool} (hfin : isInformational s = false)
    (htun : ¬ (m = str "CONNECT" ∧ isSuccessful s = true))
    (hsw : ¬ ∃ e ∈ log, Http1EngineRules.ClientEvent.switches e) :
    ¬ ∃ e ∈ log ++ [.recvResponse m s v fs t], Http1EngineRules.ClientEvent.switches e :=
  Http1EngineRules.noSwitch_snoc hsw (fun h => by
    rcases h with rfl | h
    · rw [Http1EngineRules.informational_101] at hfin; cases hfin
    · exact htun h)

theorem meth_len_snoc_send {log : List ClientEvent} {m : Bytes} {c : Bool}
    (hlen : ∀ m' ∈ outstandingMethods log, m'.length ≤ Usize.max) (hm : m.length ≤ Usize.max) :
    ∀ m' ∈ outstandingMethods (log ++ [.sendRequest m c]), m'.length ≤ Usize.max := by
  intro m' hm'
  rw [Http1EngineRules.om_send] at hm'
  rcases List.mem_append.mp hm' with h1 | h2
  · exact hlen m' h1
  · simp at h2; subst h2; exact hm

theorem meth_len_snoc_interim {log : List ClientEvent} {m : Bytes} {s : Nat}
    {v : Version} {fs : List Field} {t : Bool} (h1xx : isInformational s = true)
    (hlen : ∀ m' ∈ outstandingMethods log, m'.length ≤ Usize.max) :
    ∀ m' ∈ outstandingMethods (log ++ [.recvResponse m s v fs t]), m'.length ≤ Usize.max := by
  intro m' hm'
  rw [Http1EngineRules.om_interim log m s v fs t h1xx] at hm'
  exact hlen m' hm'

theorem meth_len_snoc_final {log : List ClientEvent} {m : Bytes} {s : Nat}
    {v : Version} {fs : List Field} {t : Bool} (hfin : isInformational s = false)
    (hlen : ∀ m' ∈ outstandingMethods log, m'.length ≤ Usize.max) :
    ∀ m' ∈ outstandingMethods (log ++ [.recvResponse m s v fs t]), m'.length ≤ Usize.max := by
  intro m' hm'
  rw [Http1EngineRules.om_final log m s v fs t hfin] at hm'
  exact hlen m' (List.mem_of_mem_drop hm')

theorem meth_len_snoc_close {log : List ClientEvent}
    (hlen : ∀ m' ∈ outstandingMethods log, m'.length ≤ Usize.max) :
    ∀ m' ∈ outstandingMethods (log ++ [.close]), m'.length ≤ Usize.max := by
  intro m' hm'
  have : outstandingMethods (log ++ [.close]) = outstandingMethods log := by
    unfold outstandingMethods; rw [List.foldl_append]; rfl
  rw [this] at hm'; exact hlen m' hm'

theorem meth_len_snoc_unsolicited {log : List ClientEvent}
    (hlen : ∀ m' ∈ outstandingMethods log, m'.length ≤ Usize.max) :
    ∀ m' ∈ outstandingMethods (log ++ [.recvUnsolicited]), m'.length ≤ Usize.max := by
  intro m' hm'
  rw [Http1EngineRules.om_unsolicited] at hm'; exact hlen m' hm'

theorem meth_len_snoc_switch {log : List ClientEvent} {m : Bytes} {s : Nat}
    {v : Version} {fs : List Field} {t : Bool}
    (hlen : ∀ m' ∈ outstandingMethods log, m'.length ≤ Usize.max) :
    ∀ m' ∈ outstandingMethods (log ++ [.recvResponse m s v fs t]), m'.length ≤ Usize.max := by
  cases h : isInformational s with
  | true => exact meth_len_snoc_interim h hlen
  | false => exact meth_len_snoc_final h hlen

/-- A client RFC event is not `ClientEvent.sendRequest`. -/
def NoSendEv (e : ClientEvent) : Prop :=
  match e with
  | ClientEvent.sendRequest _ _ => False
  | _ => True

theorem noSendEv_of_close_or_nil {evs : List ClientEvent}
    (h : evs = [] ∨ evs = [.close]) : ∀ e ∈ evs, NoSendEv e := by
  rcases h with rfl | rfl <;> simp [NoSendEv]

/-! ## Client `Rules` metadata helpers (proved from `Effect/Rules`) -/

theorem oldest_of_crowAt {P : Usize} (r : connection.Rules P) (info : connection.Info)
    (hpn : r.pending.val ≠ 0) (hst : r.start.val < P.val)
    (hrow0 : Http1EngineRules.crowAt r 0 = some info) :
    connection.Rules.oldest r = ok (some info) :=
  Http1EngineRules.oldest_of_rowAt r info hpn hst hrow0

theorem crowAt_of_oldest {P : Usize} (r : connection.Rules P) (info : connection.Info)
    (h : connection.Rules.oldest r = ok (some info)) :
    0 < r.pending.val ∧ r.start.val < P.val ∧ Http1EngineRules.crowAt r 0 = some info := by
  rcases Http1EngineRules.oldest_ok r (some info) h with ⟨hc, -⟩ | ⟨i0, hold⟩
  · cases hc
  · have heq := hold.eq_some; simp only [Option.some.injEq] at heq; subst heq
    exact ⟨by have := hold.pend_ne; omega, hold.start_lt, hold.row⟩

/-- Fields preserved by `connection.Rules.request_sent`. -/
structure RequestSentMeta {P : Usize} (r r' : connection.Rules P) : Prop where
  start : r'.start = r.start
  pending : r'.pending = r.pending
  first : r'.first = r.first
  stop_requests : r'.stop_requests = r.stop_requests
  asked_eq : ∀ k, (Http1EngineRules.crowAt r' k).map (fun i => i.asked) =
    (Http1EngineRules.crowAt r k).map (fun i => i.asked)

theorem request_sent_preserves_fields {P : Usize} (r r' : connection.Rules P) (n : U64)
    (h : connection.Rules.request_sent r n = ok r') : RequestSentMeta r r' := by
  rcases Http1EngineRules.request_sent_ok h with rfl | ⟨j, x, hx, rfl⟩
  · exact { start := rfl, pending := rfl, first := rfl, stop_requests := rfl, asked_eq := fun _ => rfl }
  · refine { start := rfl, pending := rfl, first := rfl, stop_requests := rfl, asked_eq := fun k => ?_ }
    unfold Http1EngineRules.crowAt
    simp only [Array.set_val_eq]
    by_cases hk : j.val = (r.start.val + k) % P.val
    · rw [← hk, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hx).1, hx]; rfl
    · rw [List.getElem?_set_ne hk]

/-- Metadata after `connection.Rules.switched` on a non-empty client rule ring. -/
structure SwitchedRulesMeta {P : Usize} (r r' : connection.Rules P) : Prop where
  stop_requests : r'.stop_requests = true
  pending : r'.pending.val = r.pending.val - 1
  first : r'.first.val = (r.first.val + 1) % 2 ^ 64

theorem rules_switched_meta {P : Usize} (r r' : connection.Rules P)
    (hst : r.start.val < P.val) (hpos : 0 < r.pending.val)
    (h : connection.Rules.switched r = ok r') : SwitchedRulesMeta r r' := by
  obtain ⟨r0, hrm, heq⟩ := Http1EngineRules.rules_switched_ok h
  subst heq
  have hR0 := Http1EngineRules.client_remove_oldest_ok hst hpos hrm
  exact { stop_requests := rfl, pending := hR0.pending, first := hR0.first }

/-- Metadata after `connection.Rules.final_received` on a non-empty client rule ring. -/
structure FinalRecvRulesMeta {P : Usize} (r r' : connection.Rules P) (closes : Bool) : Prop where
  pending : r'.pending.val = r.pending.val - 1
  first : r'.first.val = (r.first.val + 1) % 2 ^ 64
  stop_on_close : closes = true → r'.stop_requests = true

theorem rules_final_received_meta {P : Usize} (r r' : connection.Rules P) (closes : Bool)
    (hst : r.start.val < P.val) (hpos : 0 < r.pending.val)
    (h : connection.Rules.final_received r closes = ok r') : FinalRecvRulesMeta r r' closes := by
  obtain ⟨r0, hrm, heq⟩ := Http1EngineRules.rules_final_received_ok h
  subst heq
  have hR0 := Http1EngineRules.client_remove_oldest_ok hst hpos hrm
  exact { pending := hR0.pending, first := hR0.first, stop_on_close := fun hc => by simp [hc] }

/-! ## The client engine invariant -/

section ClientInvDefs

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Fixed client configuration and decoder scan specification for one run. -/
structure ClientCtx (ch : Choices) (config : Config) (HEAD LINES : Usize) where
  strict : StrictClient ch
  honorKA : ch.honorKeepAlive = true
  empty0 : ch.emptyLinesBeforeResponse = 0
  hb : fictionet_proto_http1.http1.lines.Bounds
  scan : Http1Rfc.ScanSpec LINES (Http1Rfc.cltB (serverLim config.decoder.limits)) hb
  room : Http1Rfc.respMax (serverLim config.decoder.limits) ≤ HEAD.val
  fit32 : Http1Rfc.respMax (serverLim config.decoder.limits) < 4294967296

/-- Client invariant when a close is due before `ClientEvent.close` has been logged. -/
structure ClientCloseDueOkData (s : Http1 B H K C HEAD LINES PENDING USER WIRE) where
  live : s.connection.live = true
  stop_requests : s.rules.stop_requests = true
  rd : Receiving
  read_body : s.read = .Body rd
  close_after : rd.after.close_after = true

abbrev ClientCloseDueOk (s : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop :=
  Nonempty (ClientCloseDueOkData s)

/-- Client head-decoder state once `reading.started = true` in `Read.Head`. -/
structure ClientHeadStartedData {ch : Choices} {config : Config} (ctx : ClientCtx ch config HEAD LINES)
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (log : List ClientEvent) where
  info : connection.Info
  m : Bytes
  row0 : Http1EngineRules.crowAt s.rules 0 = some info
  head_meth : (outstandingMethods log).head? = some m
  pend_pos : 0 < s.rules.pending.val
  asked_eq : s.decoder.asked = info.asked
  q : Bytes
  head_at : Http1Rfc.HeadAt ctx.scan s.decoder q

abbrev ClientHeadStarted {ch : Choices} {config : Config} (ctx : ClientCtx ch config HEAD LINES)
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (log : List ClientEvent) : Prop :=
  Nonempty (ClientHeadStartedData ctx s log)

/-- Client invariant when `read = .Head` on a live connection. -/
structure ClientHeadOk {ch : Choices} {config : Config} (ctx : ClientCtx ch config HEAD LINES)
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (log : List ClientEvent) : Prop where
  not_closed : ClientEvent.close ∉ log
  not_close_due : ¬ ClientEvent.closeDue ch log
  not_again : s.reading.again = false
  started_head : s.reading.started = true → ClientHeadStarted ctx s log

/-- Client invariant when `read = .Body rd` on a live connection. -/
structure ClientBodyOk (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (log : List ClientEvent) (rd : Receiving) : Prop where
  not_closed : ClientEvent.close ∉ log
  not_head : s.decoder.state ≠ .Head
  started : s.reading.started = true
  not_stopped : ∀ a, s.decoder.state ≠ .Stopped a
  to_close_after : rd.to_close = true → rd.after.close_after = true
  /-- After the last octets of a body the decoder is asked again. -/
  waits : s.decoder.state ≠ .Length 0#u64 ∧ (s.decoder.state = .Finish → s.reading.again = true)

/-- Reasons a client engine state guarantees `ClientEvent.close ∈ log`. -/
inductive ClientClosedReason (s : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | dead (h : s.connection.live = false)
  | paused (h : s.read = .Paused)
  | discard (h : s.read = .Discard)
  | ended (h : s.read = .Ended)

theorem ClientClosedReason.of_eq {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE}
    (h : ClientClosedReason s') (hc : s'.connection = s.connection) (hr : s'.read = s.read) :
    ClientClosedReason s := by
  cases h with
  | dead h => exact .dead (hc ▸ h)
  | paused h => exact .paused (hr ▸ h)
  | discard h => exact .discard (hr ▸ h)
  | ended h => exact .ended (hr ▸ h)

/-- Full client state invariant coupled with a valid RFC 9112 event log `log`. -/
structure ClientInvFull {ch : Choices} {config : Config} (ctx : ClientCtx ch config HEAD LINES)
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (log : List ClientEvent) : Prop where
  is_client : s.server = false
  cfg : s.config = config
  dec_server : s.decoder.server = false
  dec_config : s.decoder.config = config.decoder
  dec_hb : s.decoder.head_bounds = ctx.hb
  rules_inv : Http1EngineRules.ClientInv config.failed_pipeline ch s.rules log
  trace_ok : ClientTraceOk ch config.failed_pipeline true log
  exch : s.connection.live = true → ExchangesOk false s.exchanges s.oldest s.rules
  seg_bound : ∀ held, s.segment = some held → olen held.bytes ≤ config.stream_segment.val
  again_started : s.connection.live = true → (s.read = .Head ∨ ∃ rd, s.read = .Body rd) →
    s.reading.again = true → s.reading.started = true
  again_seg : s.connection.live = true → (s.read = .Head ∨ ∃ rd, s.read = .Body rd) →
    s.reading.again = true → s.segment ≠ none
  meth_len : ∀ m ∈ outstandingMethods log, m.length ≤ Usize.max
  closed_log : ClientClosedReason s → ClientEvent.close ∈ log
  no_switch : ClientEvent.close ∉ log → ¬ ∃ e ∈ log, Http1EngineRules.ClientEvent.switches e
  close_due_ok : ClientEvent.close ∉ log → ClientEvent.closeDue ch log → ClientCloseDueOk s
  head_ok : s.connection.live = true → s.read = .Head → ClientHeadOk ctx s log
  body_ok : ∀ rd, s.connection.live = true → s.read = .Body rd → ClientBodyOk s log rd

/-- Frame lemma: `ClientInvFull` ignores `write`, `carry`, and `below` changes. -/
theorem ClientInvFull.of_sameCore_wcb {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hI : ClientInvFull ctx s log)
    (hsc : SameCore { s with write := s'.write, carry := s'.carry, below := s'.below } s') :
    ClientInvFull ctx s' log where
  is_client := hsc.server.trans hI.is_client
  cfg := hsc.config.trans hI.cfg
  dec_server := by rw [hsc.decoder]; exact hI.dec_server
  dec_config := by rw [hsc.decoder]; exact hI.dec_config
  dec_hb := by rw [hsc.decoder]; exact hI.dec_hb
  rules_inv := by rw [hsc.rules]; exact hI.rules_inv
  trace_ok := hI.trace_ok
  exch := by rw [hsc.connection, hsc.exchanges, hsc.oldest, hsc.rules]; exact hI.exch
  seg_bound := by rw [hsc.segment]; exact hI.seg_bound
  again_started := by rw [hsc.connection, hsc.read, hsc.reading]; exact hI.again_started
  again_seg := by rw [hsc.connection, hsc.read, hsc.reading, hsc.segment]; exact hI.again_seg
  meth_len := hI.meth_len
  closed_log := fun h => hI.closed_log (h.of_eq hsc.connection hsc.read)
  no_switch := hI.no_switch
  close_due_ok hnc hdue := by
    obtain ⟨h⟩ := hI.close_due_ok hnc hdue
    exact ⟨{ live := hsc.connection ▸ h.live, stop_requests := hsc.rules ▸ h.stop_requests,
             rd := h.rd, read_body := hsc.read ▸ h.read_body, close_after := h.close_after }⟩
  head_ok hl hr :=
    let h := hI.head_ok (hsc.connection ▸ hl) (hsc.read ▸ hr)
    { not_closed := h.not_closed, not_close_due := h.not_close_due
      not_again := by rw [hsc.reading]; exact h.not_again
      started_head := fun hs => by
        obtain ⟨hst⟩ := h.started_head (by rw [← hsc.reading]; exact hs)
        exact ⟨{ info := hst.info, m := hst.m, row0 := by rw [hsc.rules]; exact hst.row0
                 head_meth := hst.head_meth, pend_pos := by rw [hsc.rules]; exact hst.pend_pos
                 asked_eq := by rw [hsc.decoder]; exact hst.asked_eq
                 q := hst.q, head_at := by rw [hsc.decoder]; exact hst.head_at }⟩ }
  body_ok rd hl hr :=
    let h := hI.body_ok rd (hsc.connection ▸ hl) (hsc.read ▸ hr)
    { not_closed := h.not_closed, not_head := by rw [hsc.decoder]; exact h.not_head
      started := by rw [hsc.reading]; exact h.started
      not_stopped := by rw [hsc.decoder]; exact h.not_stopped
      to_close_after := h.to_close_after
      waits := by rw [hsc.decoder, hsc.reading]; exact h.waits }

/-- Frame lemma: `SameCore` preserves `ClientInvFull`. -/
theorem ClientInvFull.of_sameCore {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hI : ClientInvFull ctx s log) (hsc : SameCore s s') : ClientInvFull ctx s' log :=
  hI.of_sameCore_wcb
    { server := hsc.server, config := hsc.config, rules := hsc.rules, read := hsc.read,
      write := rfl, connection := hsc.connection, decoder := hsc.decoder,
      reading := hsc.reading, segment := hsc.segment, carry := rfl, below := rfl,
      exchanges := hsc.exchanges, oldest := hsc.oldest, handoff := hsc.handoff }

/-- Frame lemma: `ClientInvFull` ignores `write` changes. -/
theorem ClientInvFull.of_sameCore_write {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hI : ClientInvFull ctx s log) (hsc : SameCore { s with write := s'.write } s') :
    ClientInvFull ctx s' log :=
  hI.of_sameCore_wcb
    { server := hsc.server, config := hsc.config, rules := hsc.rules, read := hsc.read,
      write := rfl, connection := hsc.connection, decoder := hsc.decoder,
      reading := hsc.reading, segment := hsc.segment, carry := rfl, below := rfl,
      exchanges := hsc.exchanges, oldest := hsc.oldest, handoff := hsc.handoff }

/-- Frame lemma: `ClientInvFull` ignores `carry` changes. -/
theorem ClientInvFull.of_sameCore_carry {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hI : ClientInvFull ctx s log) (hsc : SameCore { s with carry := s'.carry } s') :
    ClientInvFull ctx s' log :=
  hI.of_sameCore_wcb
    { server := hsc.server, config := hsc.config, rules := hsc.rules, read := hsc.read,
      write := rfl, connection := hsc.connection, decoder := hsc.decoder,
      reading := hsc.reading, segment := hsc.segment, carry := rfl, below := rfl,
      exchanges := hsc.exchanges, oldest := hsc.oldest, handoff := hsc.handoff }

/-- Frame lemma: `ClientInvFull` ignores `below` changes. -/
theorem ClientInvFull.of_sameCore_below {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hI : ClientInvFull ctx s log) (hsc : SameCore { s with below := s'.below } s') :
    ClientInvFull ctx s' log :=
  hI.of_sameCore_wcb
    { server := hsc.server, config := hsc.config, rules := hsc.rules, read := hsc.read,
      write := rfl, connection := hsc.connection, decoder := hsc.decoder,
      reading := hsc.reading, segment := hsc.segment, carry := rfl, below := rfl,
      exchanges := hsc.exchanges, oldest := hsc.oldest, handoff := hsc.handoff }

/-- Frame lemma: clearing the held segment and `again` preserves `ClientInvFull`. -/
theorem ClientInvFull.of_release_segment {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hI : ClientInvFull ctx s log) (hrel : ReleaseSegmentOutcome s s')
    (spent : s.connection.live = true → (∃ rd, s.read = .Body rd) → s.reading.again = false) :
    ClientInvFull ctx s' log ∧ s'.user = s.user := by
  cases hrel with
  | kept eq => subst eq; exact ⟨hI, rfl⟩
  | cleared eq =>
    subst eq
    refine ⟨{
      is_client := hI.is_client, cfg := hI.cfg, dec_server := hI.dec_server
      dec_config := hI.dec_config, dec_hb := hI.dec_hb, rules_inv := hI.rules_inv
      trace_ok := hI.trace_ok, exch := hI.exch
      seg_bound := fun _ hc => by cases hc
      again_started := fun _ _ ha => by cases ha
      again_seg := fun _ _ ha => by cases ha
      meth_len := hI.meth_len
      closed_log := fun h => hI.closed_log (h.of_eq rfl rfl)
      no_switch := hI.no_switch
      close_due_ok := fun hnc hdue =>
        let ⟨hd⟩ := hI.close_due_ok hnc hdue
        ⟨{ live := hd.live, stop_requests := hd.stop_requests, rd := hd.rd,
           read_body := hd.read_body, close_after := hd.close_after }⟩
      head_ok := fun hl hhd =>
        let h := hI.head_ok hl hhd
        { not_closed := h.not_closed, not_close_due := h.not_close_due, not_again := rfl
          started_head := fun hs =>
            let ⟨hst⟩ := h.started_head hs
            ⟨{ info := hst.info, m := hst.m, row0 := hst.row0, head_meth := hst.head_meth,
               pend_pos := hst.pend_pos, asked_eq := hst.asked_eq, q := hst.q, head_at := hst.head_at }⟩ }
      body_ok := fun rd hl hr =>
        let hb := hI.body_ok rd hl hr
        { not_closed := hb.not_closed, not_head := hb.not_head, started := hb.started,
          not_stopped := hb.not_stopped, to_close_after := hb.to_close_after,
          waits := ⟨hb.waits.1, fun done => (spent hl ⟨rd, hr⟩).symm.trans (hb.waits.2 done)⟩ }
    }, rfl⟩

theorem ClientInvFull.stop_ok {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hI : ClientInvFull ctx s log)
    (hstop : s.connection.live = false ∨ ∀ rd, s.read ≠ .Body rd) :
    ClientStopOk ch config.failed_pipeline true log := by
  refine ⟨hI.trace_ok, fun howes => ?_⟩
  obtain ⟨hd⟩ := hI.close_due_ok howes.1 howes.2
  rcases hstop with hlf | hnb
  · rw [hd.live] at hlf; cases hlf
  · exact hnb hd.rd hd.read_body

/-! ## Initial client state -/

theorem client_initial {opened : fictionet_core.Time} (ch : Choices) (config : Config) (knowledge : K) (clock : C)
    (hC : StrictClient ch) (hka : ch.honorKeepAlive = true)
    (h0 : ch.emptyLinesBeforeResponse = 0)
    (s0 : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hnew : Http1.new HEAD LINES PENDING USER WIRE aR aM cB hH kK cC opened config false knowledge clock =
      ok (some s0)) :
    ∃ ctx : ClientCtx ch config HEAD LINES, ClientInvFull ctx s0 [] := by
  obtain ⟨d0, r, t, hn⟩ := http1_new_effect aR aM cB hH kK cC config false knowledge clock s0 hnew
  have hmade := Http1DecoderResponse.client_made config.decoder d0 hn.decoder_new
  revert hmade
  simp only [and_imp]
  intro hsrv hcfg hhb _ hfits
  have hB := Http1BridgeLines.bounds_shape config.decoder.limits false true d0.head_bounds hhb
  have hL := Http1BridgeLines.bounds_capacity config.decoder.limits false true d0.head_bounds
    HEAD.val LINES.val hfits hhb
  have h24 : Http1BridgeDecoder.respNeed config.decoder.limits false ≤ HEAD.val ∧
      HEAD.val ≤ 4294967295 := by
    revert hfits
    simp only [Http1BridgeDecoder.Fits, and_imp]
    intro _ h2 _ h4 _ _ _
    exact ⟨h2, h4⟩
  obtain ⟨h2, h4⟩ := h24
  dsimp [Http1BridgeDecoder.respNeed, Http1BridgeDecoder.respLimit] at h2
  have hfit1 : config.decoder.limits.max_status_line.val + config.decoder.limits.max_header.val + 1 ≤ Usize.max := by
    have := Http1BridgeLines.usize_le HEAD
    omega
  have heq := Http1Rfc.lbOf_client config.decoder.limits d0.head_bounds
    (serverLim config.decoder.limits) hhb hfit1 rfl rfl
  have S := Http1Rfc.scanSpec_tracks true d0.head_bounds hB hL
  rw [heq] at S
  have hroom : Http1Rfc.respMax (serverLim config.decoder.limits) ≤ HEAD.val := by
    unfold Http1Rfc.respMax serverLim; dsimp only; omega
  have hfit32 : Http1Rfc.respMax (serverLim config.decoder.limits) < 4294967296 := by
    unfold Http1Rfc.respMax serverLim; dsimp only; omega
  let ctx : ClientCtx ch config HEAD LINES :=
    { strict := hC, honorKA := hka, empty0 := h0,
      hb := d0.head_bounds, scan := S, room := hroom, fit32 := hfit32 }
  have hri := Http1EngineRules.client_new_inv ch config.failed_pipeline hn.pending_pos r hn.rules_new
  have htr : t.rows.val = List.replicate PENDING.val none := by
    obtain ⟨t', ht', hrep⟩ := TableProofs.new_spec U64 (Exchange H) PENDING
    have hte := hn.table_new; rw [ht'] at hte; simp only [ok_eq_ok] at hte; subst hte; exact hrep
  have hrn := Http1EngineRules.rules_new_post hn.rules_new
  have hrp : r.pending.val = 0 := by rw [hrn.pending]; rfl
  have hndue_nil : ¬ ClientEvent.closeDue ch [] := by
    unfold ClientEvent.closeDue
    simp only [not_exists, not_and]
    intro pre m' s' v' fs' t' heq _
    have := congrArg List.length heq; simp at this
  refine ⟨ctx, {
    is_client := hn.server_eq, cfg := hn.config_eq
    dec_server := by rw [hn.decoder_eq]; exact hsrv
    dec_config := by rw [hn.decoder_eq]; exact hcfg
    dec_hb := by rw [hn.decoder_eq]
    rules_inv := by rw [hn.rules_eq]; exact hri
    trace_ok := fun _ _ _ h => by have := congrArg List.length h; simp at this
    exch := fun _ => by rw [hn.exchanges_eq, hn.oldest_eq, hn.rules_eq]; exact exchanges_new t htr r hrp _
    seg_bound := fun _ hc => by rw [hn.segment_eq] at hc; cases hc
    again_started := fun _ _ h => by rw [hn.again_eq] at h; cases h
    again_seg := fun _ _ h => by rw [hn.again_eq] at h; cases h
    meth_len := fun _ hm => by simp [outstandingMethods] at hm
    closed_log := fun hor => by
      cases hor with
      | dead h => rw [hn.live_eq] at h; cases h
      | paused h => rw [hn.read_eq] at h; cases h
      | discard h => rw [hn.read_eq] at h; cases h
      | ended h => rw [hn.read_eq] at h; cases h
    no_switch := fun _ ⟨_, hm, _⟩ => by cases hm
    close_due_ok := fun _ hd => absurd hd hndue_nil
    head_ok := fun _ _ => {
      not_closed := by simp, not_close_due := hndue_nil, not_again := hn.again_eq
      started_head := fun h => by rw [hn.started_eq] at h; cases h
    }
    body_ok := fun _ _ h => by rw [hn.read_eq] at h; cases h
  }⟩

theorem client_new_inv {opened : fictionet_core.Time} (ch : Choices) (config : Config) (knowledge : K) (clock : C)
    (hC : StrictClient ch) (hka : ch.honorKeepAlive = true)
    (h0 : ch.emptyLinesBeforeResponse = 0)
    (_hHU : HEAD.val + 2 ≤ Usize.max) (_hsegMax : config.stream_segment.val < Usize.max)
    (s0 : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hnew : Http1.new HEAD LINES PENDING USER WIRE aR aM cB hH kK cC opened config false knowledge clock =
      ok (some s0)) :
    ∃ ctx : ClientCtx ch config HEAD LINES, ClientInvFull ctx s0 [] :=
  client_initial aR aM cB hH kK cC ch config knowledge clock hC hka h0 s0 hnew

/-! ## Shared client transitions: close, half_close, hand_over, finish_sending -/

/-- Postcondition of `client_maybe_close`. -/
structure ClientCloseEvsPost {P : Usize} (ch : Choices) (retry : Bool) (r : connection.Rules P)
    (log evs : List ClientEvent) : Prop where
  evs_eq : evs = [] ∨ evs = [.close]
  mem_close : ClientEvent.close ∈ log ++ evs
  trace_ok : ClientTraceOk ch retry true (log ++ evs)
  rules_inv : Http1EngineRules.ClientInv retry ch r (log ++ evs)

theorem client_maybe_close {ch : Choices} {retry : Bool} {r : connection.Rules PENDING}
    {log : List ClientEvent}
    (hri : Http1EngineRules.ClientInv retry ch r log)
    (htr : ClientTraceOk ch retry true log)
    (hstop : r.stop_requests = true) :
    ∃ evs, ClientCloseEvsPost ch retry r log evs := by
  by_cases hc : ClientEvent.close ∈ log
  · exact ⟨[], { evs_eq := Or.inl rfl, mem_close := by simpa using hc,
                 trace_ok := by simpa using htr, rules_inv := by simpa using hri }⟩
  · obtain ⟨hst, hri'⟩ := Http1EngineRules.client_close_event ch retry hri hstop hc
    exact ⟨[.close], { evs_eq := Or.inr rfl, mem_close := by simp,
                       trace_ok := clientTraceOk_snoc_of htr hst, rules_inv := hri' }⟩

/-- Any closed (or half-closed/handed-over) client state satisfies `ClientInvFull`. -/
theorem client_closed_inv {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hclient : s.server = false) (hcfg : s.config = config)
    (hds : s.decoder.server = false) (hdc : s.decoder.config = config.decoder)
    (hdhb : s.decoder.head_bounds = ctx.hb)
    (hri : Http1EngineRules.ClientInv config.failed_pipeline ch s.rules log)
    (htr : ClientTraceOk ch config.failed_pipeline true log)
    (hex : s.connection.live = true → ExchangesOk false s.exchanges s.oldest s.rules)
    (hseg : ∀ held, s.segment = some held → olen held.bytes ≤ config.stream_segment.val)
    (hml : ∀ m ∈ outstandingMethods log, m.length ≤ Usize.max)
    (hcin : ClientEvent.close ∈ log)
    (hdead : s.connection.live = false ∨ (s.read ≠ .Head ∧ ∀ rd, s.read ≠ .Body rd)) :
    ClientInvFull ctx s log where
  is_client := hclient
  cfg := hcfg
  dec_server := hds
  dec_config := hdc
  dec_hb := hdhb
  rules_inv := hri
  trace_ok := htr
  exch := hex
  seg_bound := hseg
  again_started hl hr _ := by
    rcases hdead with hlf | ⟨hnh, hnb⟩
    · rw [hlf] at hl; cases hl
    · rcases hr with h0 | ⟨rd, h0⟩
      · exact absurd h0 hnh
      · exact absurd h0 (hnb rd)
  again_seg hl hr _ := by
    rcases hdead with hlf | ⟨hnh, hnb⟩
    · rw [hlf] at hl; cases hl
    · rcases hr with h0 | ⟨rd, h0⟩
      · exact absurd h0 hnh
      · exact absurd h0 (hnb rd)
  meth_len := hml
  closed_log _ := hcin
  no_switch hnc := absurd hcin hnc
  close_due_ok hnc _ := absurd hcin hnc
  head_ok hl hr := by
    rcases hdead with hlf | ⟨hnh, -⟩
    · rw [hlf] at hl; cases hl
    · exact absurd hr hnh
  body_ok rd hl hr := by
    rcases hdead with hlf | ⟨-, hnb⟩
    · rw [hlf] at hl; cases hl
    · exact absurd hr (hnb rd)

/-- Shared postcondition of client close / half-close / hand-over / `finish_sending`. -/
structure ClientCloseStepPost {ch : Choices} {config : Config}
    (ctx : ClientCtx ch config HEAD LINES)
    (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (log evs : List ClientEvent) : Prop where
  evs_eq : evs = [] ∨ evs = [.close]
  inv : ClientInvFull ctx s' (log ++ evs)
  user_quiet : ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, QuietEvt e

theorem client_close_raw {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hclient : s.server = false) (hcfg : s.config = config)
    (hds : s.decoder.server = false) (hdc : s.decoder.config = config.decoder)
    (hdhb : s.decoder.head_bounds = ctx.hb)
    (hri : Http1EngineRules.ClientInv config.failed_pipeline ch s.rules log)
    (htr : ClientTraceOk ch config.failed_pipeline true log)
    (hseg : ∀ held, s.segment = some held → olen held.bytes ≤ config.stream_segment.val)
    (hml : ∀ m ∈ outstandingMethods log, m.length ≤ Usize.max)
    (h : rules.Http1.close aR aM cB hH kK cC s = ok s') :
    ∃ evs, ClientCloseStepPost ctx s s' log evs := by
  have hc := close_core aR aM cB hH kK cC s s' h
  have hcl := hc.rules
  have hri1 := Http1EngineRules.client_close_spec ch config.failed_pipeline hri s'.rules hcl
  rw [Http1EngineRules.rules_close_eq] at hcl; simp only [ok_eq_ok] at hcl
  have hstop : s'.rules.stop_requests = true := by rw [← hcl]
  obtain ⟨evs, hce⟩ := client_maybe_close hri1 htr hstop
  have hml' : ∀ m ∈ outstandingMethods (log ++ evs), m.length ≤ Usize.max := by
    rcases hce.evs_eq with rfl | rfl; simpa using hml; exact meth_len_snoc_close hml
  exact ⟨evs, {
    evs_eq := hce.evs_eq
    inv := client_closed_inv (hc.server.trans hclient) (hc.config.trans hcfg)
      (by rw [hc.decoder]; exact hds) (by rw [hc.decoder]; exact hdc) (by rw [hc.decoder]; exact hdhb)
      hce.rules_inv hce.trace_ok (fun hl => by rw [hc.not_live] at hl; cases hl)
      (by rw [hc.segment]; exact hseg) hml' hce.mem_close (Or.inl hc.not_live)
    user_quiet := hc.user_quiet
  }⟩

theorem client_close_step {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hI : ClientInvFull ctx s log)
    (h : rules.Http1.close aR aM cB hH kK cC s = ok s') :
    ∃ evs, ClientCloseStepPost ctx s s' log evs :=
  client_close_raw aR aM cB hH kK cC hI.is_client hI.cfg hI.dec_server hI.dec_config hI.dec_hb
    hI.rules_inv hI.trace_ok hI.seg_bound hI.meth_len h

theorem client_half_close_finish_raw {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s1 s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hclient : s.server = false) (hcfg : s.config = config)
    (hds : s.decoder.server = false) (hdc : s.decoder.config = config.decoder)
    (hdhb : s.decoder.head_bounds = ctx.hb)
    (hri : Http1EngineRules.ClientInv config.failed_pipeline ch s.rules log)
    (htr : ClientTraceOk ch config.failed_pipeline true log)
    (hex : s.connection.live = true → ExchangesOk false s.exchanges s.oldest s.rules)
    (hseg : ∀ held, s.segment = some held → olen held.bytes ≤ config.stream_segment.val)
    (hml : ∀ m ∈ outstandingMethods log, m.length ≤ Usize.max)
    (hhc : rules.Http1.half_close aR aM cB hH kK cC s = ok s1)
    {waited : Bool} (hfc : rules.Http1.finish_closure aR aM cB hH kK cC s1 waited = ok s') :
    ∃ evs, ClientCloseStepPost ctx s s' log evs := by
  have hc := half_close_core aR aM cB hH kK cC s s1 hhc
  have hhc_r := hc.rules
  have hri1 := client_half_close_spec ch config.failed_pipeline hri s1.rules hhc_r
  rw [Http1EngineRules.rules_half_close_eq] at hhc_r; simp only [ok_eq_ok] at hhc_r
  have hstop1 : s1.rules.stop_requests = true := by rw [← hhc_r]
  rcases finish_closure_core aR aM cB hH kK cC s1 s' hfc with rfl | hcl
  · obtain ⟨evs, hce⟩ := client_maybe_close hri1 htr hstop1
    have hml' : ∀ m ∈ outstandingMethods (log ++ evs), m.length ≤ Usize.max := by
      rcases hce.evs_eq with rfl | rfl; simpa using hml; exact meth_len_snoc_close hml
    exact ⟨evs, {
      evs_eq := hce.evs_eq
      inv := client_closed_inv (hc.server.trans hclient) (hc.config.trans hcfg)
        (by rw [hc.decoder]; exact hds) (by rw [hc.decoder]; exact hdc) (by rw [hc.decoder]; exact hdhb)
        hce.rules_inv hce.trace_ok
        (fun hl => by
          rw [hc.exchanges, hc.oldest]
          exact (hex (hc.connection ▸ hl)).of_rules_eq (by rw [← hhc_r]) (by rw [← hhc_r])
            (by rw [← hhc_r]; exact .refl))
        (by rw [hc.segment]; exact hseg) hml' hce.mem_close
        (Or.inr ⟨fun h => by rcases hc.read with h0 | h0 <;> (rw [h0] at h; cases h),
          fun rd h => by rcases hc.read with h0 | h0 <;> (rw [h0] at h; cases h)⟩)
      user_quiet := ⟨[], hc.user ▸ Pushed.refl _, by simp⟩
    }⟩
  · have hcl_r := hcl.rules
    have hri2 := Http1EngineRules.client_close_spec ch config.failed_pipeline hri1 s'.rules hcl_r
    rw [Http1EngineRules.rules_close_eq] at hcl_r; simp only [ok_eq_ok] at hcl_r
    have hstop2 : s'.rules.stop_requests = true := by rw [← hcl_r]
    obtain ⟨evs, hce⟩ := client_maybe_close hri2 htr hstop2
    have hml' : ∀ m ∈ outstandingMethods (log ++ evs), m.length ≤ Usize.max := by
      rcases hce.evs_eq with rfl | rfl; simpa using hml; exact meth_len_snoc_close hml
    obtain ⟨es, hp, hb⟩ := hcl.user_quiet
    exact ⟨evs, {
      evs_eq := hce.evs_eq
      inv := client_closed_inv (hcl.server.trans (hc.server.trans hclient))
        (hcl.config.trans (hc.config.trans hcfg))
        (by rw [hcl.decoder, hc.decoder]; exact hds) (by rw [hcl.decoder, hc.decoder]; exact hdc)
        (by rw [hcl.decoder, hc.decoder]; exact hdhb)
        hce.rules_inv hce.trace_ok (fun hl => by rw [hcl.not_live] at hl; cases hl)
        (by rw [hcl.segment, hc.segment]; exact hseg) hml' hce.mem_close (Or.inl hcl.not_live)
      user_quiet := ⟨es, hc.user ▸ hp, hb⟩
    }⟩

theorem client_hand_over_raw {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hclient : s.server = false) (hcfg : s.config = config)
    (hds : s.decoder.server = false) (hdc : s.decoder.config = config.decoder)
    (hdhb : s.decoder.head_bounds = ctx.hb)
    (hri : Http1EngineRules.ClientInv config.failed_pipeline ch s.rules log)
    (htr : ClientTraceOk ch config.failed_pipeline true log)
    (hseg : ∀ held, s.segment = some held → olen held.bytes ≤ config.stream_segment.val)
    (hml : ∀ m ∈ outstandingMethods log, m.length ≤ Usize.max)
    (hand : Handoff)
    (h : rules.Http1.hand_over aR aM cB hH kK cC s hand = ok s') :
    ∃ evs, ClientCloseStepPost ctx s s' log evs := by
  have ho := hand_over_core aR aM cB hH kK cC s hand s' h
  have her := ho.rules
  have hri1 := Http1EngineRules.client_end_requests_spec ch config.failed_pipeline hri s'.rules her
  rw [Http1EngineRules.rules_end_requests_eq] at her; simp only [ok_eq_ok] at her
  have hstop : s'.rules.stop_requests = true := by rw [← her]
  obtain ⟨evs, hce⟩ := client_maybe_close hri1 htr hstop
  have hml' : ∀ m ∈ outstandingMethods (log ++ evs), m.length ≤ Usize.max := by
    rcases hce.evs_eq with rfl | rfl; simpa using hml; exact meth_len_snoc_close hml
  exact ⟨evs, {
    evs_eq := hce.evs_eq
    inv := client_closed_inv (ho.server.trans hclient) (ho.config.trans hcfg)
      (by rw [ho.decoder]; exact hds) (by rw [ho.decoder]; exact hdc) (by rw [ho.decoder]; exact hdhb)
      hce.rules_inv hce.trace_ok (fun hl => by rw [ho.not_live] at hl; cases hl)
      (by rw [ho.segment]; exact hseg) hml' hce.mem_close (Or.inl ho.not_live)
    user_quiet := ho.user_quiet
  }⟩

theorem client_finish_sending_step {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hI : ClientInvFull ctx s log) (w : Sending)
    (h : rules.Http1.finish_sending aR aM cB hH kK cC s w = ok s') :
    ∃ evs, ClientCloseStepPost ctx s s' log evs := by
  obtain ⟨r1, hf⟩ := finish_sending_core aR aM cB hH kK cC s w s' h
  have hr1 := hf.rules_req
  rw [hI.is_client] at hr1; simp only [Bool.false_eq_true, ↓reduceIte] at hr1
  have hri1 := Http1EngineRules.request_sent_spec ch config.failed_pipeline hI.rules_inv w.number r1 hr1
  have rsm := request_sent_preserves_fields s.rules r1 w.number hr1
  have b := hf.base
  cases hf.outcome with
  | halfClosed _ hst =>
    have hhc := hst.rules
    have hri2 := client_half_close_spec ch config.failed_pipeline hri1 s'.rules hhc
    rw [Http1EngineRules.rules_half_close_eq] at hhc; simp only [ok_eq_ok] at hhc
    have hstop : s'.rules.stop_requests = true := by rw [← hhc]
    obtain ⟨evs, hce⟩ := client_maybe_close hri2 hI.trace_ok hstop
    have hml' : ∀ m ∈ outstandingMethods (log ++ evs), m.length ≤ Usize.max := by
      rcases hce.evs_eq with rfl | rfl; simpa using hI.meth_len; exact meth_len_snoc_close hI.meth_len
    exact ⟨evs, {
      evs_eq := hce.evs_eq
      inv := client_closed_inv (b.server.trans hI.is_client) (b.config.trans hI.cfg)
        (by rw [b.decoder]; exact hI.dec_server) (by rw [b.decoder]; exact hI.dec_config)
        (by rw [b.decoder]; exact hI.dec_hb) hce.rules_inv hce.trace_ok
        (fun hl => by
          rw [hst.exchanges, hst.oldest]
          exact (hI.exch (hst.connection ▸ hl)).of_rules_eq
            (by rw [← hhc]; exact rsm.first) (by rw [← hhc]; exact rsm.pending)
            (by rw [← hhc]; exact (Http1EngineRules.request_sent_fewer hr1 :)))
        (by rw [b.segment]; exact hI.seg_bound) hml' hce.mem_close
        (Or.inr ⟨fun h => by rcases hst.read with h0 | h0 <;> (rw [h0] at h; cases h),
          fun rd h => by rcases hst.read with h0 | h0 <;> (rw [h0] at h; cases h)⟩)
      user_quiet := ⟨[], hst.user ▸ Pushed.refl _, by simp⟩
    }⟩
  | closed _ r2 hcl =>
    have hri2 := client_half_close_spec ch config.failed_pipeline hri1 r2 hcl.half_close
    have hcl2 := hcl.close
    have hri3 := Http1EngineRules.client_close_spec ch config.failed_pipeline hri2 s'.rules hcl2
    rw [Http1EngineRules.rules_close_eq] at hcl2; simp only [ok_eq_ok] at hcl2
    have hstop : s'.rules.stop_requests = true := by rw [← hcl2]
    obtain ⟨evs, hce⟩ := client_maybe_close hri3 hI.trace_ok hstop
    have hml' : ∀ m ∈ outstandingMethods (log ++ evs), m.length ≤ Usize.max := by
      rcases hce.evs_eq with rfl | rfl; simpa using hI.meth_len; exact meth_len_snoc_close hI.meth_len
    exact ⟨evs, {
      evs_eq := hce.evs_eq
      inv := client_closed_inv (b.server.trans hI.is_client) (b.config.trans hI.cfg)
        (by rw [b.decoder]; exact hI.dec_server) (by rw [b.decoder]; exact hI.dec_config)
        (by rw [b.decoder]; exact hI.dec_hb) hce.rules_inv hce.trace_ok
        (fun hl => by rw [hcl.not_live] at hl; cases hl)
        (by rw [b.segment]; exact hI.seg_bound) hml' hce.mem_close (Or.inl hcl.not_live)
      user_quiet := hcl.user_quiet
    }⟩
  | ready _ hst =>
    refine ⟨[], {
      evs_eq := Or.inl rfl
      inv := {
        is_client := b.server.trans hI.is_client, cfg := b.config.trans hI.cfg
        dec_server := by rw [b.decoder]; exact hI.dec_server
        dec_config := by rw [b.decoder]; exact hI.dec_config
        dec_hb := by rw [b.decoder]; exact hI.dec_hb
        rules_inv := by simpa [hst.rules] using hri1, trace_ok := by simpa using hI.trace_ok
        exch := fun hl => by
          rw [hst.exchanges, hst.oldest, hst.rules]
          exact (hI.exch (hst.connection ▸ hl)).of_rules_eq rsm.first rsm.pending
            (Http1EngineRules.request_sent_fewer hr1)
        seg_bound := by rw [b.segment]; exact hI.seg_bound
        again_started := fun hl hr0 => by rw [b.reading]; exact hI.again_started (hst.connection ▸ hl) (hst.read ▸ hr0)
        again_seg := fun hl hr0 => by rw [b.reading, b.segment]; exact hI.again_seg (hst.connection ▸ hl) (hst.read ▸ hr0)
        meth_len := by simpa using hI.meth_len
        closed_log := fun hor => by
          simp only [List.append_nil]
          exact hI.closed_log (hor.of_eq hst.connection hst.read)
        no_switch := by simpa using hI.no_switch
        close_due_ok := fun hnc hdue => by
          simp only [List.append_nil] at hnc hdue
          obtain ⟨hd⟩ := hI.close_due_ok hnc hdue
          exact ⟨{ live := hst.connection ▸ hd.live, stop_requests := by rw [hst.rules, rsm.stop_requests]; exact hd.stop_requests,
                   rd := hd.rd, read_body := hst.read ▸ hd.read_body, close_after := hd.close_after }⟩
        head_ok := fun hl hhd => by
          have h0 := hI.head_ok (hst.connection ▸ hl) (hst.read ▸ hhd)
          refine { not_closed := by simpa using h0.not_closed,
                   not_close_due := by simpa using h0.not_close_due,
                   not_again := by rw [b.reading]; exact h0.not_again,
                   started_head := fun hs => ?_ }
          obtain ⟨hs0⟩ := h0.started_head (by rw [← b.reading]; exact hs)
          have hca0 := rsm.asked_eq 0
          rw [hs0.row0] at hca0
          cases h0' : Http1EngineRules.crowAt r1 0 with
          | none => rw [h0'] at hca0; simp at hca0
          | some info' =>
            rw [h0'] at hca0; simp only [Option.map_some, Option.some.injEq] at hca0
            exact ⟨{ info := info', m := hs0.m, row0 := by rw [hst.rules]; exact h0',
                     head_meth := by simpa using hs0.head_meth,
                     pend_pos := by rw [hst.rules, rsm.pending]; exact hs0.pend_pos,
                     asked_eq := by rw [b.decoder, hs0.asked_eq, ← hca0],
                     q := hs0.q, head_at := by rw [b.decoder]; exact hs0.head_at }⟩
        body_ok := fun rd hl hbd => by
          have h0 := hI.body_ok rd (hst.connection ▸ hl) (hst.read ▸ hbd)
          exact { not_closed := by simpa using h0.not_closed,
                  not_head := by rw [b.decoder]; exact h0.not_head,
                  started := by rw [b.reading]; exact h0.started,
                  not_stopped := by rw [b.decoder]; exact h0.not_stopped,
                  to_close_after := h0.to_close_after,
                  waits := by rw [b.decoder, b.reading]; exact h0.waits }
      }
      user_quiet := ⟨[], hst.user ▸ Pushed.refl _, by simp⟩
    }⟩
  | handedOver _ hho =>
    have her := hho.rules
    have hri2 := Http1EngineRules.client_end_requests_spec ch config.failed_pipeline hri1 s'.rules her
    rw [Http1EngineRules.rules_end_requests_eq] at her; simp only [ok_eq_ok] at her
    have hstop : s'.rules.stop_requests = true := by rw [← her]
    obtain ⟨evs, hce⟩ := client_maybe_close hri2 hI.trace_ok hstop
    have hml' : ∀ m ∈ outstandingMethods (log ++ evs), m.length ≤ Usize.max := by
      rcases hce.evs_eq with rfl | rfl; simpa using hI.meth_len; exact meth_len_snoc_close hI.meth_len
    exact ⟨evs, {
      evs_eq := hce.evs_eq
      inv := client_closed_inv (b.server.trans hI.is_client) (b.config.trans hI.cfg)
        (by rw [b.decoder]; exact hI.dec_server) (by rw [b.decoder]; exact hI.dec_config)
        (by rw [b.decoder]; exact hI.dec_hb) hce.rules_inv hce.trace_ok
        (fun hl => by rw [hho.not_live] at hl; cases hl)
        (by rw [b.segment]; exact hI.seg_bound) hml' hce.mem_close (Or.inl hho.not_live)
      user_quiet := hho.user_quiet
    }⟩

end ClientInvDefs

end Http1EngineRuns
