import Http1Engine.Lemmas.Runs.Common
import Http1Engine.Lemmas.Runs.ClientReport
import Http1Engine.Lemmas.Runs.ServerSteps
import Http1Engine.Lemmas.Rules.Client
import Http1DecoderResponse
import Http1DecoderRespStep
import Http1DecoderRespRun
import Http1DecoderRespLines

/-! # Client step preservation for HTTP/1.1 engine runs

Lifts the client rule-state proofs in `Http1EngineRules.Client` and the
response head-decoder proofs in `Http1DecoderRespStep` /
`Http1EngineRuns.ClientReport` to every step of the translated `Http1` engine
(`time`, `take_below`, `advance`, `command`, `pull`, `give_down`). -/

open Aeneas Aeneas.Std Result fictionet_engine_http1 Http1Spec Http1Spec.Ref
open Http1EngineLengthBody (ok_eq_ok Ok Pushed olen octets_len octets_bytes tail_len room_spec
  emit_spec madeOf madeOf_pushed uadd_ok usub_ok Benign)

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
  intro hk
  subst hk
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
        simp only [Except.ok.injEq] at hf
        subst hf
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact ⟨fun _ => hc, fun _ => rfl⟩
      · rename_i hnc
        simp only [Except.ok.injEq] at hf
        subst hf
        simp only [Bool.and_eq_true, beq_iff_eq] at hnc
        exact ⟨fun h => (by cases h), fun h => absurd h hnc⟩
  · split at hf
    · rename_i hc
      simp only [Except.ok.injEq] at hf
      subst hf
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
  rintro ⟨pre, m', s', v', fs', t', heq, -⟩
  have := List.append_inj_right' heq rfl
  cases this

theorem client_closeDue_snoc_unsolicited {ch : Choices} {log : List ClientEvent} :
    ¬ ClientEvent.closeDue ch (log ++ [.recvUnsolicited]) := by
  rintro ⟨pre, m', s', v', fs', t', heq, -⟩
  have := List.append_inj_right' heq rfl
  cases this

theorem client_closeDue_snoc_recv_iff {ch : Choices} {log : List ClientEvent}
    {m : Bytes} {s : Nat} {v : Version} {fs : List Field} {t : Bool} :
    ClientEvent.closeDue ch (log ++ [.recvResponse m s v fs t]) ↔
      responseClosesAfter ch s v fs t ∨
        ((∃ m', ClientEvent.sendRequest m' true ∈ log) ∧ isInformational s = false ∧
          sends log = finals log + 1) := by
  constructor
  · rintro ⟨pre, m', s', v', fs', t', heq, hdue⟩
    have h1 := List.append_inj_left' heq rfl
    have h2 := List.append_inj_right' heq rfl
    cases h1
    simp only [List.cons.injEq, ClientEvent.recvResponse.injEq, and_true] at h2
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h2
    exact hdue
  · intro hdue
    exact ⟨log, m, s, v, fs, t, rfl, hdue⟩

theorem oldest_of_crowAt {P : Usize} (r : connection.Rules P) (info : connection.Info)
    (hpn : r.pending.val ≠ 0) (hst : r.start.val < P.val)
    (hrow0 : Http1EngineRules.crowAt r 0 = some info) :
    connection.Rules.oldest r = ok (some info) := by
  unfold connection.Rules.oldest
  have hne : ¬ r.pending = 0#usize := fun e => hpn (by simp [e])
  have hge : ¬ (r.start ≥ P) := fun e => by have := (UScalar.le_equiv _ _).mp e; omega
  simp only [hne, ↓reduceIte, hge]
  unfold Http1EngineRules.crowAt at hrow0
  rw [Nat.add_zero, Nat.mod_eq_of_lt hst] at hrow0
  simp [Array.index_usize, hrow0]

theorem crowAt_of_oldest {P : Usize} (r : connection.Rules P) (info : connection.Info)
    (h : connection.Rules.oldest r = ok (some info)) :
    0 < r.pending.val ∧ r.start.val < P.val ∧ Http1EngineRules.crowAt r 0 = some info := by
  rcases Http1EngineRules.oldest_ok r (some info) h with ⟨hc, -⟩ | ⟨i0, heq, hne, hst, hrow0⟩
  · cases hc
  · simp only [Option.some.injEq] at heq; subst heq
    exact ⟨by omega, hst, hrow0⟩

theorem request_sent_preserves_fields {P : Usize} (r r' : connection.Rules P) (n : U64)
    (h : connection.Rules.request_sent r n = ok r') :
    r'.start = r.start ∧ r'.pending = r.pending ∧ r'.first = r.first ∧
    r'.stop_requests = r.stop_requests ∧
    ∀ k, (Http1EngineRules.crowAt r' k).map (fun i => i.asked) =
      (Http1EngineRules.crowAt r k).map (fun i => i.asked) := by
  rcases Http1EngineRules.request_sent_ok h with rfl | ⟨j, x, hx, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · refine ⟨rfl, rfl, rfl, rfl, fun k => ?_⟩
    unfold Http1EngineRules.crowAt
    simp only [Array.set_val_eq]
    by_cases hk : j.val = (r.start.val + k) % P.val
    · rw [← hk, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hx).1, hx]; rfl
    · rw [List.getElem?_set_ne hk]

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

/-- An engine event is neither `Event.ResponseHead` nor `Event.Interim`. -/
def NoRespEvt {B : Type} (e : Event B) : Prop :=
  match e with
  | Event.ResponseHead _ _ _ => False
  | Event.Interim _ _ _ => False
  | _ => True

theorem noRespEvt_of_quiet {B : Type} {e : Event B} (h : QuietEvt e) : NoRespEvt e := by
  cases e <;> first | exact trivial | (simp [QuietEvt, Benign] at h)

/-- A client RFC event is not `ClientEvent.sendRequest`. -/
def NoSendEv (e : ClientEvent) : Prop :=
  match e with
  | ClientEvent.sendRequest _ _ => False
  | _ => True

theorem noSendEv_of_close_or_nil {evs : List ClientEvent}
    (h : evs = [] ∨ evs = [.close]) : ∀ e ∈ evs, NoSendEv e := by
  rcases h with rfl | rfl <;> simp [NoSendEv]

/-! ## The client engine invariant -/

section Client

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Fixed client configuration and decoder scan specification for one run. -/
structure ClientCtx (ch : Choices) (config : Config) (HEAD LINES : Usize) where
  strict : StrictClient ch
  honorKA : ch.honorKeepAlive = true
  empty0 : ch.emptyLinesBeforeResponse = 0
  headHU : HEAD.val + 2 ≤ Usize.max
  segLt : config.stream_segment.val < Usize.max
  hb : fictionet_proto_http1.http1.lines.Bounds
  scan : Http1Rfc.ScanSpec LINES (Http1Rfc.cltB (serverLim config.decoder.limits)) hb
  room : Http1Rfc.respMax (serverLim config.decoder.limits) ≤ HEAD.val
  fit32 : Http1Rfc.respMax (serverLim config.decoder.limits) < 4294967296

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
  exch : s.connection.live = true → ExchangesOk s.exchanges s.oldest s.rules
  seg_bound : ∀ held, s.segment = some held → olen held.bytes ≤ config.stream_segment.val
  again_started : s.connection.live = true → (s.read = .Head ∨ ∃ rd, s.read = .Body rd) →
    s.reading.again = true → s.reading.started = true
  again_seg : s.connection.live = true → (s.read = .Head ∨ ∃ rd, s.read = .Body rd) →
    s.reading.again = true → s.segment ≠ none
  meth_len : ∀ m ∈ outstandingMethods log, m.length ≤ Usize.max
  closed_log : (s.connection.live = false ∨ s.read = .Paused ∨
      s.read = .Discard ∨ s.read = .Ended) → ClientEvent.close ∈ log
  no_switch : ClientEvent.close ∉ log → ¬ ∃ e ∈ log, Http1EngineRules.ClientEvent.switches e
  close_due_ok : ClientEvent.close ∉ log → ClientEvent.closeDue ch log →
    s.connection.live = true ∧ s.rules.stop_requests = true ∧
    ∃ rd, s.read = .Body rd ∧ rd.after.close_after = true
  head_ok : s.connection.live = true → s.read = .Head →
    ClientEvent.close ∉ log ∧ ¬ ClientEvent.closeDue ch log ∧ s.reading.again = false ∧
    (s.reading.started = true →
      ∃ info m, Http1EngineRules.crowAt s.rules 0 = some info ∧
        (outstandingMethods log).head? = some m ∧ 0 < s.rules.pending.val ∧
        s.decoder.asked = info.asked ∧ ∃ q, Http1Rfc.HeadAt ctx.scan s.decoder q)
  body_ok : ∀ rd, s.connection.live = true → s.read = .Body rd →
    ClientEvent.close ∉ log ∧ s.decoder.state ≠ .Head ∧ s.reading.started = true ∧
    (∀ a, s.decoder.state ≠ .Stopped a) ∧
    (rd.to_close = true → rd.after.close_after = true)

theorem ClientInvFull.of_sameCore {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hI : ClientInvFull ctx s log) (hsc : SameCore s s') : ClientInvFull ctx s' log :=
  ⟨hsc.server.trans hI.is_client, hsc.config.trans hI.cfg,
   by rw [hsc.decoder]; exact hI.dec_server,
   by rw [hsc.decoder]; exact hI.dec_config,
   by rw [hsc.decoder]; exact hI.dec_hb,
   by rw [hsc.rules]; exact hI.rules_inv, hI.trace_ok,
   by rw [hsc.connection, hsc.exchanges, hsc.oldest, hsc.rules]; exact hI.exch,
   by rw [hsc.segment]; exact hI.seg_bound,
   by rw [hsc.connection, hsc.read, hsc.reading]; exact hI.again_started,
   by rw [hsc.connection, hsc.read, hsc.reading, hsc.segment]; exact hI.again_seg,
   hI.meth_len,
   by rw [hsc.connection, hsc.read]; exact hI.closed_log,
   hI.no_switch,
   by rw [hsc.connection, hsc.rules, hsc.read]; exact hI.close_due_ok,
   by rw [hsc.connection, hsc.read, hsc.reading, hsc.rules, hsc.decoder]; exact hI.head_ok,
   by intro rd; rw [hsc.connection, hsc.read, hsc.decoder, hsc.reading]; exact hI.body_ok rd⟩

theorem ClientInvFull.stop_ok {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hI : ClientInvFull ctx s log)
    (hstop : s.connection.live = false ∨ ∀ rd, s.read ≠ .Body rd) :
    ClientStopOk ch config.failed_pipeline true log := by
  refine ⟨hI.trace_ok, fun howes => ?_⟩
  have hnc : ClientEvent.close ∉ log := howes.1
  have hdue : ClientEvent.closeDue ch log := howes.2
  obtain ⟨hlive, -, rd, hrd, -⟩ := hI.close_due_ok hnc hdue
  rcases hstop with hlf | hnb
  · rw [hlive] at hlf; cases hlf
  · exact hnb rd hrd

/-! ## Initial client state -/

theorem client_new_inv (ch : Choices) (config : Config) (knowledge : K) (clock : C)
    (hC : StrictClient ch) (hka : ch.honorKeepAlive = true)
    (h0 : ch.emptyLinesBeforeResponse = 0)
    (hHU : HEAD.val + 2 ≤ Usize.max) (hsegMax : config.stream_segment.val < Usize.max)
    (s0 : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hnew : Http1.new HEAD LINES PENDING USER WIRE aR aM cB hH kK cC config false knowledge clock =
      ok (some s0)) :
    ∃ ctx : ClientCtx ch config HEAD LINES, ClientInvFull ctx s0 [] := by
  unfold Http1.new at hnew
  ok_simp hnew
  obtain ⟨fit, hfit, hnew⟩ := hnew
  split at hnew
  · rename_i hfit_t
    have hPpos : 0 < PENDING.val := by
      unfold Http1.fits at hfit
      split at hfit
      · simp at hfit; rw [hfit] at hfit_t; cases hfit_t
      · rename_i hge; simp [UScalar.lt_equiv] at hge; omega
    simp only [Bool.false_eq_true, ↓reduceIte] at hnew
    ok_simp hnew
    obtain ⟨odec, hdec, hnew⟩ := hnew
    cases odec with
    | none => simp at hnew
    | some d0 =>
      ok_simp hnew
      obtain ⟨e, -, r, hr, t, ht, q, -, q1, -, hnew⟩ := hnew
      simp only [Option.some.injEq] at hnew
      subst hnew
      obtain ⟨hsrv, hcfg, hhb, -, hfits⟩ := Http1DecoderResponse.client_made config.decoder d0 hdec
      have hB := Http1BridgeLines.bounds_shape config.decoder.limits false true d0.head_bounds hhb
      have hL := Http1BridgeLines.bounds_capacity config.decoder.limits false true d0.head_bounds
        HEAD.val LINES.val hfits hhb
      obtain ⟨-, h2, -, h4, -, -, -⟩ := hfits
      dsimp [Http1BridgeDecoder.respNeed, Http1BridgeDecoder.respLimit] at h2
      have hfit1 : config.decoder.limits.max_status_line.val + config.decoder.limits.max_header.val + 1 ≤ Usize.max := by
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
        ⟨hC, hka, h0, hHU, hsegMax, d0.head_bounds, S, hroom, hfit32⟩
      have hri := Http1EngineRules.client_new_inv ch config.failed_pipeline hPpos r hr
      have htr : t.rows.val = List.replicate PENDING.val none := by
        obtain ⟨t', ht', hrep⟩ := TableProofs.new_spec U64 (Exchange H) PENDING
        rw [ht'] at ht; simp only [ok_eq_ok] at ht; subst ht; exact hrep
      have hrp : r.pending.val = 0 := by
        unfold connection.Rules.new at hr; simp only [ok_eq_ok] at hr; subst hr; rfl
      refine ⟨ctx, ⟨rfl, rfl, hsrv, hcfg, rfl, hri,
        fun _ _ _ h => (by have := congrArg List.length h; simp at this),
        fun _ => exchanges_new t htr r hrp,
        fun _ h => (by cases h),
        fun _ _ h => (by cases h),
        fun _ _ h => (by cases h),
        fun _ hm => (by simp [outstandingMethods] at hm),
        fun hor => (by rcases hor with h | h | h | h <;> cases h),
        fun _ ⟨_, hm, _⟩ => (by cases hm),
        fun _ ⟨pre, _, _, _, _, _, heq, _⟩ => (by
          have := congrArg List.length heq; simp at this),
        fun _ _ => ⟨by simp, fun ⟨pre, _, _, _, _, _, heq, _⟩ => (by
          have := congrArg List.length heq; simp at this), rfl, fun h => (by cases h)⟩,
        fun _ _ h => (by cases h)⟩⟩
  · simp at hnew

/-! ## Shared client transitions: close, half_close, hand_over, finish_sending, finish_receive, fail_body -/

/-- Helper to record `.close` in the log once `r.stop_requests = true`. -/
theorem client_maybe_close {ch : Choices} {retry : Bool} {r : connection.Rules PENDING}
    {log : List ClientEvent}
    (hri : Http1EngineRules.ClientInv retry ch r log)
    (htr : ClientTraceOk ch retry true log)
    (hstop : r.stop_requests = true) :
    ∃ evs : List ClientEvent, (evs = [] ∨ evs = [.close]) ∧
      ClientEvent.close ∈ log ++ evs ∧
      ClientTraceOk ch retry true (log ++ evs) ∧
      Http1EngineRules.ClientInv retry ch r (log ++ evs) := by
  by_cases hc : ClientEvent.close ∈ log
  · exact ⟨[], Or.inl rfl, by simpa using hc, by simpa using htr, by simpa using hri⟩
  · obtain ⟨hst, hri'⟩ := Http1EngineRules.client_close_event ch retry hri hstop hc
    exact ⟨[.close], Or.inr rfl, by simp, clientTraceOk_snoc_of htr hst, hri'⟩

/-- Any client state that has closed (or half-closed/handed-over) satisfies `ClientInvFull`
after recording `.close` in `log`. -/
theorem client_closed_inv {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hclient : s.server = false) (hcfg : s.config = config)
    (hds : s.decoder.server = false) (hdc : s.decoder.config = config.decoder)
    (hdhb : s.decoder.head_bounds = ctx.hb)
    (hri : Http1EngineRules.ClientInv config.failed_pipeline ch s.rules log)
    (htr : ClientTraceOk ch config.failed_pipeline true log)
    (hex : s.connection.live = true → ExchangesOk s.exchanges s.oldest s.rules)
    (hseg : ∀ held, s.segment = some held → olen held.bytes ≤ config.stream_segment.val)
    (hml : ∀ m ∈ outstandingMethods log, m.length ≤ Usize.max)
    (hcin : ClientEvent.close ∈ log)
    (hdead : s.connection.live = false ∨ (s.read ≠ .Head ∧ ∀ rd, s.read ≠ .Body rd)) :
    ClientInvFull ctx s log :=
  ⟨hclient, hcfg, hds, hdc, hdhb, hri, htr, hex, hseg,
   fun hl hr _ => by
     rcases hdead with hlf | ⟨hnh, hnb⟩
     · rw [hlf] at hl; cases hl
     · rcases hr with h0 | ⟨rd, h0⟩; exact absurd h0 hnh; exact absurd h0 (hnb rd),
   fun hl hr _ => by
     rcases hdead with hlf | ⟨hnh, hnb⟩
     · rw [hlf] at hl; cases hl
     · rcases hr with h0 | ⟨rd, h0⟩; exact absurd h0 hnh; exact absurd h0 (hnb rd),
   hml,
   fun _ => hcin,
   fun hnc => absurd hcin hnc,
   fun hnc _ => absurd hcin hnc,
   fun hl hr => by
     rcases hdead with hlf | ⟨hnh, -⟩
     · rw [hlf] at hl; cases hl
     · exact absurd hr hnh,
   fun rd hl hr => by
     rcases hdead with hlf | ⟨-, hnb⟩
     · rw [hlf] at hl; cases hl
     · exact absurd hr (hnb rd)⟩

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
    ∃ evs : List ClientEvent, (evs = [] ∨ evs = [.close]) ∧
      ClientInvFull ctx s' (log ++ evs) ∧
      ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, QuietEvt e := by
  obtain ⟨c1, c2, hcl, hre, hwe, hlive', c7, c8, c9, es, hp, hb⟩ :=
    close_core aR aM cB hH kK cC s s' h
  have hri1 := Http1EngineRules.client_close_spec ch config.failed_pipeline hri s'.rules hcl
  have hstop : s'.rules.stop_requests = true := by
    unfold connection.Rules.close at hcl; simp only [ok_eq_ok] at hcl; rw [← hcl]
  obtain ⟨evs, hevs, hcin, htr', hri'⟩ := client_maybe_close hri1 htr hstop
  have hml' : ∀ m ∈ outstandingMethods (log ++ evs), m.length ≤ Usize.max := by
    rcases hevs with rfl | rfl
    · simpa using hml
    · exact meth_len_snoc_close hml
  exact ⟨evs, hevs,
    client_closed_inv (c1.trans hclient) (c2.trans hcfg)
      (by rw [c7]; exact hds) (by rw [c7]; exact hdc) (by rw [c7]; exact hdhb)
      hri' htr' (fun hl => by rw [hlive'] at hl; cases hl)
      (by rw [c9]; exact hseg)
      hml' hcin (Or.inl hlive'),
    es, hp, hb⟩

theorem client_close_step {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hI : ClientInvFull ctx s log)
    (h : rules.Http1.close aR aM cB hH kK cC s = ok s') :
    ∃ evs : List ClientEvent, (evs = [] ∨ evs = [.close]) ∧
      ClientInvFull ctx s' (log ++ evs) ∧
      ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, QuietEvt e :=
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
    (hex : s.connection.live = true → ExchangesOk s.exchanges s.oldest s.rules)
    (hseg : ∀ held, s.segment = some held → olen held.bytes ≤ config.stream_segment.val)
    (hml : ∀ m ∈ outstandingMethods log, m.length ≤ Usize.max)
    (hhc : rules.Http1.half_close aR aM cB hH kK cC s = ok s1)
    (hfc : rules.Http1.finish_closure aR aM cB hH kK cC s1 = ok s') :
    ∃ evs : List ClientEvent, (evs = [] ∨ evs = [.close]) ∧
      ClientInvFull ctx s' (log ++ evs) ∧
      ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, QuietEvt e := by
  obtain ⟨c1, c2, hhc_r, hre, hwe, hconn, c7, c8, c9, c10, c11, hu, -⟩ :=
    half_close_core aR aM cB hH kK cC s s1 hhc
  have hri1 := client_half_close_spec ch config.failed_pipeline hri s1.rules hhc_r
  have hstop1 : s1.rules.stop_requests = true := by
    unfold connection.Rules.half_close at hhc_r; simp only [ok_eq_ok] at hhc_r; rw [← hhc_r]
  have hrows1 : s1.rules.pending = s.rules.pending ∧ s1.rules.first = s.rules.first := by
    unfold connection.Rules.half_close at hhc_r; simp only [ok_eq_ok] at hhc_r; rw [← hhc_r]; exact ⟨rfl, rfl⟩
  rcases finish_closure_core aR aM cB hH kK cC s1 s' hfc with rfl | hcl
  · obtain ⟨evs, hevs, hcin, htr', hri'⟩ := client_maybe_close hri1 htr hstop1
    have hml' : ∀ m ∈ outstandingMethods (log ++ evs), m.length ≤ Usize.max := by
      rcases hevs with rfl | rfl; simpa using hml; exact meth_len_snoc_close hml
    refine ⟨evs, hevs,
      client_closed_inv (c1.trans hclient) (c2.trans hcfg)
        (by rw [c7]; exact hds) (by rw [c7]; exact hdc) (by rw [c7]; exact hdhb)
        hri' htr'
        (fun hl => by
          rw [c10, c11]; have := hex (hconn ▸ hl)
          exact ⟨this.distinct,
            fun k => by unfold Http1EngineRules.offOf; rw [hrows1.2, hrows1.1]; exact this.keys k,
            fun hp => by rw [hrows1.2]; exact this.oldest_hit (hrows1.1 ▸ hp)⟩)
        (by rw [c9]; exact hseg)
        hml' hcin
        (Or.inr ⟨fun h => by rcases hre with h0 | h0 <;> (rw [h0] at h; cases h),
          fun rd h => by rcases hre with h0 | h0 <;> (rw [h0] at h; cases h)⟩),
      [], hu ▸ Pushed.refl _, by simp⟩
  · obtain ⟨f1, f2, hcl_r, -, -, hlive', f7, f8, f9, es, hp, hb⟩ := hcl
    have hri2 := Http1EngineRules.client_close_spec ch config.failed_pipeline hri1 s'.rules hcl_r
    have hstop2 : s'.rules.stop_requests = true := by
      unfold connection.Rules.close at hcl_r; simp only [ok_eq_ok] at hcl_r; rw [← hcl_r]
    obtain ⟨evs, hevs, hcin, htr', hri'⟩ := client_maybe_close hri2 htr hstop2
    have hml' : ∀ m ∈ outstandingMethods (log ++ evs), m.length ≤ Usize.max := by
      rcases hevs with rfl | rfl; simpa using hml; exact meth_len_snoc_close hml
    exact ⟨evs, hevs,
      client_closed_inv (f1.trans (c1.trans hclient)) (f2.trans (c2.trans hcfg))
        (by rw [f7, c7]; exact hds) (by rw [f7, c7]; exact hdc) (by rw [f7, c7]; exact hdhb)
        hri' htr'
        (fun hl => by rw [hlive'] at hl; cases hl)
        (by rw [f9, c9]; exact hseg)
        hml' hcin (Or.inl hlive'),
      es, hu ▸ hp, hb⟩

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
    ∃ evs : List ClientEvent, (evs = [] ∨ evs = [.close]) ∧
      ClientInvFull ctx s' (log ++ evs) ∧
      ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, QuietEvt e := by
  obtain ⟨c1, c2, her, hlive', c5, c6, c7, es, hp, hb⟩ :=
    hand_over_core aR aM cB hH kK cC s hand s' h
  have hri1 := Http1EngineRules.client_end_requests_spec ch config.failed_pipeline hri s'.rules her
  have hstop : s'.rules.stop_requests = true := by
    unfold connection.Rules.end_requests at her; simp only [ok_eq_ok] at her; rw [← her]
  obtain ⟨evs, hevs, hcin, htr', hri'⟩ := client_maybe_close hri1 htr hstop
  have hml' : ∀ m ∈ outstandingMethods (log ++ evs), m.length ≤ Usize.max := by
    rcases hevs with rfl | rfl; simpa using hml; exact meth_len_snoc_close hml
  exact ⟨evs, hevs,
    client_closed_inv (c1.trans hclient) (c2.trans hcfg)
      (by rw [c5]; exact hds) (by rw [c5]; exact hdc) (by rw [c5]; exact hdhb)
      hri' htr' (fun hl => by rw [hlive'] at hl; cases hl)
      (by rw [c7]; exact hseg)
      hml' hcin (Or.inl hlive'),
    es, hp, hb⟩

theorem client_finish_sending_step {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hI : ClientInvFull ctx s log) (w : Sending)
    (h : rules.Http1.finish_sending aR aM cB hH kK cC s w = ok s') :
    ∃ evs : List ClientEvent, (evs = [] ∨ evs = [.close]) ∧
      ClientInvFull ctx s' (log ++ evs) ∧
      ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, QuietEvt e := by
  obtain ⟨m1, m2, m3, m4, m5, r1, hr1, hbr⟩ := finish_sending_core aR aM cB hH kK cC s w s' h
  rw [hI.is_client] at hr1
  simp only [Bool.false_eq_true, ↓reduceIte] at hr1
  have hri1 := Http1EngineRules.request_sent_spec ch config.failed_pipeline hI.rules_inv w.number r1 hr1
  obtain ⟨hst1, hpn1, hfi1, hsr1, hca1⟩ := request_sent_preserves_fields s.rules r1 w.number hr1
  rcases hbr with ⟨-, hstay | hclosed⟩ | ⟨-, hstay | hhand⟩
  · obtain ⟨hhc, hre, -, hconn, hex, hold, hu, -⟩ := hstay
    have hri2 := client_half_close_spec ch config.failed_pipeline hri1 s'.rules hhc
    have hstop : s'.rules.stop_requests = true := by
      unfold connection.Rules.half_close at hhc; simp only [ok_eq_ok] at hhc; rw [← hhc]
    have hrows2 : s'.rules.pending = r1.pending ∧ s'.rules.first = r1.first := by
      unfold connection.Rules.half_close at hhc; simp only [ok_eq_ok] at hhc; rw [← hhc]; exact ⟨rfl, rfl⟩
    obtain ⟨evs, hevs, hcin, htr', hri'⟩ := client_maybe_close hri2 hI.trace_ok hstop
    have hml' : ∀ m ∈ outstandingMethods (log ++ evs), m.length ≤ Usize.max := by
      rcases hevs with rfl | rfl; simpa using hI.meth_len; exact meth_len_snoc_close hI.meth_len
    exact ⟨evs, hevs,
      client_closed_inv (m1.trans hI.is_client) (m2.trans hI.cfg)
        (by rw [m3]; exact hI.dec_server) (by rw [m3]; exact hI.dec_config)
        (by rw [m3]; exact hI.dec_hb) hri' htr'
        (fun hl => by
          rw [hex, hold]; have := hI.exch (hconn ▸ hl)
          exact ⟨this.distinct,
            fun k => by unfold Http1EngineRules.offOf; rw [hrows2.2, hrows2.1, hfi1, hpn1]; exact this.keys k,
            fun hp => by rw [hrows2.2, hfi1]; exact this.oldest_hit (hpn1 ▸ hrows2.1 ▸ hp)⟩)
        (by rw [m5]; exact hI.seg_bound)
        hml' hcin
        (Or.inr ⟨fun h => by rcases hre with h0 | h0 <;> (rw [h0] at h; cases h),
          fun rd h => by rcases hre with h0 | h0 <;> (rw [h0] at h; cases h)⟩),
      [], hu ▸ Pushed.refl _, by simp⟩
  · obtain ⟨r2, hhc, hcl2, -, -, hlive', es, hp, hb⟩ := hclosed
    have hri2 := client_half_close_spec ch config.failed_pipeline hri1 r2 hhc
    have hri3 := Http1EngineRules.client_close_spec ch config.failed_pipeline hri2 s'.rules hcl2
    have hstop : s'.rules.stop_requests = true := by
      unfold connection.Rules.close at hcl2; simp only [ok_eq_ok] at hcl2; rw [← hcl2]
    obtain ⟨evs, hevs, hcin, htr', hri'⟩ := client_maybe_close hri3 hI.trace_ok hstop
    have hml' : ∀ m ∈ outstandingMethods (log ++ evs), m.length ≤ Usize.max := by
      rcases hevs with rfl | rfl; simpa using hI.meth_len; exact meth_len_snoc_close hI.meth_len
    exact ⟨evs, hevs,
      client_closed_inv (m1.trans hI.is_client) (m2.trans hI.cfg)
        (by rw [m3]; exact hI.dec_server) (by rw [m3]; exact hI.dec_config)
        (by rw [m3]; exact hI.dec_hb) hri' htr'
        (fun hl => by rw [hlive'] at hl; cases hl)
        (by rw [m5]; exact hI.seg_bound)
        hml' hcin (Or.inl hlive'),
      es, hp, hb⟩
  · obtain ⟨hr, hre, hwe, hconn, hex, hold, hu, -⟩ := hstay
    refine ⟨[], Or.inl rfl, ?_, [], hu ▸ Pushed.refl _, by simp⟩
    simp only [List.append_nil]
    refine ⟨m1.trans hI.is_client, m2.trans hI.cfg,
      by rw [m3]; exact hI.dec_server, by rw [m3]; exact hI.dec_config,
      by rw [m3]; exact hI.dec_hb, hr ▸ hri1, hI.trace_ok,
      fun hl => by
        rw [hex, hold, hr]; have := hI.exch (hconn ▸ hl)
        exact ⟨this.distinct,
          fun k => by unfold Http1EngineRules.offOf; rw [hfi1, hpn1]; exact this.keys k,
          fun hp => by rw [hfi1]; exact this.oldest_hit (hpn1 ▸ hp)⟩,
      by rw [m5]; exact hI.seg_bound,
      fun hl hr0 => by rw [m4]; exact hI.again_started (hconn ▸ hl) (hre ▸ hr0),
      fun hl hr0 => by rw [m4, m5]; exact hI.again_seg (hconn ▸ hl) (hre ▸ hr0),
      hI.meth_len,
      fun hor => by
        rcases hor with hl | hr0 | hr0 | hr0
        · exact hI.closed_log (Or.inl (hconn ▸ hl))
        · exact hI.closed_log (Or.inr (Or.inl (hre ▸ hr0)))
        · exact hI.closed_log (Or.inr (Or.inr (Or.inl (hre ▸ hr0))))
        · exact hI.closed_log (Or.inr (Or.inr (Or.inr (hre ▸ hr0)))),
      hI.no_switch,
      fun hnc hdue => by
        rw [hconn, hr, hsr1, hre]; exact hI.close_due_ok hnc hdue,
      fun hl hhd => by
        obtain ⟨h1, h2, h3, h4⟩ := hI.head_ok (hconn ▸ hl) (hre ▸ hhd)
        refine ⟨h1, h2, by rw [m4]; exact h3, fun hs => ?_⟩
        obtain ⟨info, m, hrow0, hm, hpos, hask, q, hq⟩ := h4 (by rw [← m4]; exact hs)
        have hca0 := hca1 0
        rw [hrow0] at hca0
        cases h0' : Http1EngineRules.crowAt r1 0 with
        | none => rw [h0'] at hca0; simp at hca0
        | some info' =>
          rw [h0'] at hca0; simp only [Option.map_some, Option.some.injEq] at hca0
          exact ⟨info', m, hr ▸ h0', hm, by rw [hr, hpn1]; exact hpos,
            by rw [m3, hask, ← hca0], q, by rw [m3]; exact hq⟩,
      fun rd hl hbd => by rw [m3, m4]; exact hI.body_ok rd (hconn ▸ hl) (hre ▸ hbd)⟩
  · obtain ⟨-, her, hlive', es, hp, hb⟩ := hhand
    have hri2 := Http1EngineRules.client_end_requests_spec ch config.failed_pipeline hri1 s'.rules her
    have hstop : s'.rules.stop_requests = true := by
      unfold connection.Rules.end_requests at her; simp only [ok_eq_ok] at her; rw [← her]
    obtain ⟨evs, hevs, hcin, htr', hri'⟩ := client_maybe_close hri2 hI.trace_ok hstop
    have hml' : ∀ m ∈ outstandingMethods (log ++ evs), m.length ≤ Usize.max := by
      rcases hevs with rfl | rfl; simpa using hI.meth_len; exact meth_len_snoc_close hI.meth_len
    exact ⟨evs, hevs,
      client_closed_inv (m1.trans hI.is_client) (m2.trans hI.cfg)
        (by rw [m3]; exact hI.dec_server) (by rw [m3]; exact hI.dec_config)
        (by rw [m3]; exact hI.dec_hb) hri' htr'
        (fun hl => by rw [hlive'] at hl; cases hl)
        (by rw [m5]; exact hI.seg_bound)
        hml' hcin (Or.inl hlive'),
      es, hp, hb⟩

theorem client_fail_body_raw {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hclient : s.server = false) (hcfg : s.config = config)
    (hds : s.decoder.server = false) (hdc : s.decoder.config = config.decoder)
    (hdhb : s.decoder.head_bounds = ctx.hb)
    (hri : Http1EngineRules.ClientInv config.failed_pipeline ch s.rules log)
    (htr : ClientTraceOk ch config.failed_pipeline true log)
    (hseg : ∀ held, s.segment = some held → olen held.bytes ≤ config.stream_segment.val)
    (hml : ∀ m ∈ outstandingMethods log, m.length ≤ Usize.max)
    (rd : Receiving) (reason : fictionet_engine_http1.Error) (status : U16)
    (h : rules.Http1.fail_body aR aM cB hH kK cC s rd reason status = ok s') :
    ∃ evs : List ClientEvent, (evs = [] ∨ evs = [.close]) ∧
      ClientInvFull ctx s' (log ++ evs) ∧
      ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, NoRespEvt e := by
  unfold rules.Http1.fail_body at h
  rw [hclient] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  ok_simp h
  obtain ⟨b, -, s1, rd1, h1, s2, he2, hcl⟩ := h
  have hs1 : SameCore s s1 ∧ ∃ es1, Pushed s.user s1.user es1 ∧ ∀ e ∈ es1, NoRespEvt e := by
    split at h1
    · ok_simp h1; obtain ⟨rfl, rfl⟩ := h1; exact ⟨SameCore.refl _, [], Pushed.refl _, by simp⟩
    · ok_simp h1; obtain ⟨s2a, he1, rfl, rfl⟩ := h1
      obtain ⟨sc, hp⟩ := emit_core aR aM cB hH kK cC s _ s1 he1
      rcases hp with ⟨-, hp⟩ | ⟨-, hp⟩
      · exact ⟨sc, _, hp, by simp [NoRespEvt]⟩
      · exact ⟨sc, [], hp, by simp⟩
  obtain ⟨sc1, es1, hp1, hb1⟩ := hs1
  obtain ⟨sc2, hp2⟩ := emit_core aR aM cB hH kK cC s1 _ s2 he2
  have hsc12 := sc1.trans sc2
  obtain ⟨evs, hevs, hI', es3, hp3, hb3⟩ :=
    client_close_raw aR aM cB hH kK cC
      (hsc12.server.trans hclient) (hsc12.config.trans hcfg)
      (by rw [hsc12.decoder]; exact hds) (by rw [hsc12.decoder]; exact hdc)
      (by rw [hsc12.decoder]; exact hdhb) (hsc12.rules ▸ hri) htr
      (by rw [hsc12.segment]; exact hseg) hml hcl
  refine ⟨evs, hevs, hI', ?_⟩
  rcases hp2 with ⟨-, hp2⟩ | ⟨-, hp2⟩
  · refine ⟨es1 ++ [Event.Error rd1.number fictionet_engine_http1.Error.Incomplete] ++ es3,
      (hp1.trans hp2).trans hp3, fun e he => ?_⟩
    rcases List.mem_append.mp he with h12 | h3
    · rcases List.mem_append.mp h12 with h1' | h2'
      · exact hb1 e h1'
      · simp at h2'; subst h2'; simp [NoRespEvt]
    · exact noRespEvt_of_quiet (hb3 e h3)
  · have hp12 : Pushed s.user s2.user es1 := by simpa using hp1.trans hp2
    refine ⟨es1 ++ es3, hp12.trans hp3, fun e he => ?_⟩
    rcases List.mem_append.mp he with h1' | h3'
    · exact hb1 e h1'
    · exact noRespEvt_of_quiet (hb3 e h3')

theorem client_finish_receive_raw {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hclient : s.server = false) (hcfg : s.config = config)
    (hds : s.decoder.server = false) (hdc : s.decoder.config = config.decoder)
    (hdhb : s.decoder.head_bounds = ctx.hb)
    (hri : Http1EngineRules.ClientInv config.failed_pipeline ch s.rules log)
    (htr : ClientTraceOk ch config.failed_pipeline true log)
    (hex : ExchangesOk s.exchanges s.oldest s.rules)
    (hseg : ∀ held, s.segment = some held → olen held.bytes ≤ config.stream_segment.val)
    (hml : ∀ m ∈ outstandingMethods log, m.length ≤ Usize.max)
    (hlive : s.connection.live = true)
    (hnsw : ClientEvent.close ∉ log → ¬ ∃ e ∈ log, Http1EngineRules.ClientEvent.switches e)
    (rd : Receiving) (trailers : Usize)
    (hca_cl : ClientEvent.close ∈ log → rd.after.close_after = true)
    (hca_due : ClientEvent.close ∉ log → ClientEvent.closeDue ch log → rd.after.close_after = true)
    (hread_st : rd.after.close_after = false → s.reading.started = false ∧ s.reading.again = false)
    (h : rules.Http1.finish_receive aR aM cB hH kK cC s rd trailers = ok s') :
    ∃ evs : List ClientEvent, (evs = [] ∨ evs = [.close]) ∧
      ClientInvFull ctx s' (log ++ evs) ∧
      ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, NoRespEvt e := by
  unfold rules.Http1.finish_receive at h
  rw [hclient] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  ok_simp h
  obtain ⟨_, -, r2, r1_, rh, rb, ⟨r2', hr2, h4eq⟩, s1, hs1, h⟩ := h
  simp only [Prod.mk.injEq] at h4eq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h4eq
  have hs1_core : s1.server = false ∧ s1.config = config ∧ s1.rules = s.rules ∧
      s1.read = r2' ∧ s1.write = s.write ∧ s1.connection = s.connection ∧
      s1.decoder = s.decoder ∧ s1.reading = s.reading ∧ s1.segment = s.segment ∧
      s1.exchanges = s.exchanges ∧ s1.oldest = s.oldest ∧
      ∃ es1, Pushed s.user s1.user es1 ∧ ∀ e ∈ es1, NoRespEvt e := by
    split at hs1
    · ok_simp hs1; subst hs1
      exact ⟨rfl, hcfg, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, [], Pushed.refl _, by simp⟩
    · obtain ⟨sc, hp⟩ := emit_core aR aM cB hH kK cC _ _ s1 hs1
      refine ⟨sc.server, sc.config.trans hcfg, sc.rules, sc.read, sc.write,
        sc.connection, sc.decoder, sc.reading, sc.segment, sc.exchanges, sc.oldest, ?_⟩
      rcases hp with ⟨-, hp⟩ | ⟨-, hp⟩
      · exact ⟨_, hp, by simp [NoRespEvt]⟩
      · exact ⟨[], hp, by simp⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, es1, hp1, hb1⟩ := hs1_core
  cases hca : rd.after.close_after with
  | true =>
    simp only [hca, c1] at h
    obtain ⟨evs, hevs, hI', es2, hp2, hb2⟩ :=
      client_close_raw aR aM cB hH kK cC c1 c2 (by rw [c7]; exact hds) (by rw [c7]; exact hdc)
        (by rw [c7]; exact hdhb) (c3 ▸ hri) htr (by rw [c9]; exact hseg) hml h
    refine ⟨evs, hevs, hI', es1 ++ es2, hp1.trans hp2, fun e he => ?_⟩
    rcases List.mem_append.mp he with h1 | h2
    · exact hb1 e h1
    · exact noRespEvt_of_quiet (hb2 e h2)
  | false =>
    simp only [hca, Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at hr2
    subst hr2
    simp only [hca, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at h
    subst h
    have hnc : ClientEvent.close ∉ log := fun hc => by rw [hca_cl hc] at hca; cases hca
    have hndue : ¬ ClientEvent.closeDue ch log := fun hd => by rw [hca_due hnc hd] at hca; cases hca
    obtain ⟨hst_f, hag_f⟩ := hread_st hca
    refine ⟨[], Or.inl rfl, ?_, es1, hp1, hb1⟩
    simp only [List.append_nil]
    exact ⟨c1, c2, by rw [c7]; exact hds, by rw [c7]; exact hdc, by rw [c7]; exact hdhb,
      c3 ▸ hri, htr,
      fun _ => (by rw [c10, c11, c3]; exact hex),
      by rw [c9]; exact hseg,
      fun _ _ ha => (by rw [c8, hag_f] at ha; cases ha),
      fun _ _ ha => (by rw [c8, hag_f] at ha; cases ha),
      hml,
      fun hor => (by
        rcases hor with hl | hr | hr | hr
        · rw [c6, hlive] at hl; cases hl
        · rw [c4] at hr; cases hr
        · rw [c4] at hr; cases hr
        · rw [c4] at hr; cases hr),
      hnsw,
      fun _ hdue => absurd hdue hndue,
      fun _ _ => ⟨hnc, hndue, by rw [c8]; exact hag_f, fun hs => (by rw [c8, hst_f] at hs; cases hs)⟩,
      fun _ _ hbd => (by rw [c4] at hbd; cases hbd)⟩

/-! ## Client response head handling -/

theorem client_rejected_step {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hI : ClientInvFull ctx s log)
    (framing : Option fictionet_proto_http1.http1.head.FramingError)
    (h : rules.Http1.client_rejected aR aM cB hH kK cC s framing = ok s') :
    ∃ evs : List ClientEvent, (evs = [] ∨ evs = [.close]) ∧
      ClientInvFull ctx s' (log ++ evs) ∧
      ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, NoRespEvt e := by
  unfold rules.Http1.client_rejected at h
  ok_simp h
  obtain ⟨i, -, s1, h1, hcl⟩ := h
  have hs1 : SameCore s s1 ∧ ∃ es1, Pushed s.user s1.user es1 ∧ ∀ e ∈ es1, NoRespEvt e := by
    split at h1
    · ok_simp h1; obtain ⟨i1, -, e, -, he⟩ := h1
      obtain ⟨sc, hp⟩ := emit_core aR aM cB hH kK cC s _ s1 he
      rcases hp with ⟨-, hp⟩ | ⟨-, hp⟩
      · exact ⟨sc, _, hp, by simp [NoRespEvt]⟩
      · exact ⟨sc, [], hp, by simp⟩
    · ok_simp h1; subst h1; exact ⟨SameCore.refl _, [], Pushed.refl _, by simp⟩
  obtain ⟨sc1, es1, hp1, hb1⟩ := hs1
  obtain ⟨evs, hevs, hI', es2, hp2, hb2⟩ :=
    client_close_step aR aM cB hH kK cC (hI.of_sameCore sc1) hcl
  refine ⟨evs, hevs, hI', es1 ++ es2, hp1.trans hp2, fun e he => ?_⟩
  rcases List.mem_append.mp he with h1' | h2'
  · exact hb1 e h1'
  · exact noRespEvt_of_quiet (hb2 e h2')

theorem client_response_head_step {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hclient : s.server = false) (hcfg : s.config = config)
    (hds : s.decoder.server = false) (hdc : s.decoder.config = config.decoder)
    (hdhb : s.decoder.head_bounds = ctx.hb)
    (hri : Http1EngineRules.ClientInv config.failed_pipeline ch s.rules log)
    (htr : ClientTraceOk ch config.failed_pipeline true log)
    (hex : ExchangesOk s.exchanges s.oldest s.rules)
    (hseg : ∀ held, s.segment = some held → olen held.bytes ≤ config.stream_segment.val)
    (_hags : s.reading.again = true → s.reading.started = true)
    (hagseg : s.reading.again = true → s.segment ≠ none)
    (hml : ∀ m ∈ outstandingMethods log, m.length ≤ Usize.max)
    (hlive : s.connection.live = true)
    (hread : s.read = .Head)
    (hnc : ClientEvent.close ∉ log) (hnsw : ¬ ∃ e ∈ log, Http1EngineRules.ClientEvent.switches e)
    (hndue : ¬ ClientEvent.closeDue ch log)
    {info : connection.Info} {m : Bytes}
    (hrow0 : Http1EngineRules.crowAt s.rules 0 = some info)
    (hm : (outstandingMethods log).head? = some m)
    (hpos : 0 < s.rules.pending.val)
    {oc : Slice U8} {rows : Slice fictionet_proto_http1.http1.lines.Row}
    {sl : StatusLine} {fs : List Field} {kind : BodyKind}
    (hR : Http1Rfc.ResponseHeadReads ch oc s.decoder.response rows sl fs kind)
    (hf : framingF ch ⟨false, m, sl.code, fs⟩ = .ok kind)
    (hstop_emp : (s.decoder.response.kind = .None ∨ s.decoder.response.kind = .Length 0#u64) →
      s.reading.started = false ∧ s.reading.again = false)
    (hstop_body : (s.decoder.response.kind = .Chunked ∨ s.decoder.response.kind = .UntilClose ∨
        ∃ n, s.decoder.response.kind = .Length n ∧ n ≠ 0#u64) →
      s.reading.started = true ∧ s.decoder.state ≠ .Head ∧
        ∀ a, s.decoder.state ≠ .Stopped a)
    (h : rules.Http1.response_head aR aM cB hH kK cC s = ok s') :
    ∃ evs : List ClientEvent, (∀ e ∈ evs, NoSendEv e) ∧ ClientInvFull ctx s' (log ++ evs) ∧
      ∃ es, Pushed s.user s'.user es ∧
        (∀ num st eff, Event.ResponseHead num st eff ∈ es →
          ∃ m' v' fs' t', ClientEvent.recvResponse m' st.val v' fs' t' ∈ evs ∧
            isInformational st.val = false) ∧
        (∀ num st eff, Event.Interim num st eff ∈ es →
          ∃ m' v' fs', ClientEvent.recvResponse m' st.val v' fs' false ∈ evs ∧
            isInformational st.val = true) := by
  have hL := hri.live hnc hnsw
  have hhead : fictionet_proto_http1.http1.decoder.Decoder.response_head s.decoder =
      ok s.decoder.response := by
    unfold fictionet_proto_http1.http1.decoder.Decoder.response_head; rfl
  have hold : connection.Rules.oldest s.rules = ok (some info) :=
    oldest_of_crowAt s.rules info (by omega) hri.start hrow0
  unfold rules.Http1.response_head at h
  rw [hhead, bind_ok, hold, bind_ok] at h
  dsimp only at h
  ok_simp h
  obtain ⟨modern, -, faulty, hfaulty, h⟩ := h
  have hfaulty_iff : faulty = true ↔
      (s.decoder.response.transfer_encoding = true ∧ s.decoder.response.version.minor.val = 0) := by
    split at hfaulty
    · rename_i hte
      ok_simp hfaulty; subst hfaulty
      simp only [hte, true_and, decide_eq_true_eq]
      exact ⟨fun e => by simp [e], fun e => UScalar.eq_of_val_eq e⟩
    · rename_i hnte
      ok_simp hfaulty; subst hfaulty
      simp [hnte]
  -- Case 1: status = 101 (Upgrade)
  split at h
  · rename_i h101
    have hcode101 : sl.code = 101 := by rw [← hR.status, h101]; rfl
    ok_simp h
    obtain ⟨bsel, -, h⟩ := h
    split at h
    · -- Valid 101 upgrade: `client_upgrade`
      unfold rules.Http1.client_upgrade at h
      ok_simp h
      obtain ⟨num, -, r_sw, hsw_r, s1, hdrop, s2, hemit, w0, b_rdy, hw0, h⟩ := h
      obtain ⟨hstep, hri_sw⟩ := Http1EngineRules.switch_received_spec ch config.failed_pipeline hri hnc hnsw hndue
        m hm sl.code (Or.inl hcode101) sl.version fs false r_sw hsw_r
      have htr_sw := clientTraceOk_snoc_of htr hstep
      have hstop_sw : r_sw.stop_requests = true := by
        unfold connection.Rules.switched at hsw_r; ok_simp hsw_r
        obtain ⟨_, -, heq⟩ := hsw_r; rw [← heq]
      have hnc_sw : ClientEvent.close ∉ log ++ [.recvResponse m sl.code sl.version fs false] := by
        simp [hnc]
      obtain ⟨hstep_cl, hri_cl⟩ := Http1EngineRules.client_close_event ch config.failed_pipeline hri_sw hstop_sw hnc_sw
      have htr_cl := clientTraceOk_snoc_of htr_sw hstep_cl
      have hml_sw : ∀ m' ∈ outstandingMethods (log ++ [.recvResponse m sl.code sl.version fs false]),
          m'.length ≤ Usize.max := meth_len_snoc_switch hml
      have hml_cl := meth_len_snoc_close hml_sw
      have hsw_rm : r_sw.pending.val = s.rules.pending.val - 1 ∧
          r_sw.first.val = (s.rules.first.val + 1) % 2 ^ 64 := by
        unfold connection.Rules.switched at hsw_r; ok_simp hsw_r
        obtain ⟨r0, hrm, heq⟩ := hsw_r; subst heq
        have hR0 := Http1EngineRules.client_remove_oldest_ok hri.start hpos hrm
        exact ⟨hR0.pending, hR0.first⟩
      obtain ⟨hex1, d3, d4, d5, d6, d7, d8, d9, hu1, d1, d2, d11⟩ :=
        exchanges_drop_oldest aR aM cB hH kK cC { s with rules := r_sw } s.rules
          hex hpos hsw_rm.1 hsw_rm.2 s1 hdrop
      obtain ⟨sc2, hp2⟩ := emit_core aR aM cB hH kK cC s1 _ s2 hemit
      have hw0e : w0 = s2.write := by
        cases e : s2.write <;> rw [e] at hw0 <;> ok_simp hw0 <;> (simp only [Prod.mk.injEq] at hw0; exact hw0.1.symm)
      have hpush_101 : ∀ (es' : List (Event B)), (∀ e ∈ es', QuietEvt e) →
          Pushed s2.user s'.user es' →
          ∃ es, Pushed s.user s'.user es ∧
            (∀ num' st eff, Event.ResponseHead num' st eff ∈ es →
              ∃ m' v' fs' t', ClientEvent.recvResponse m' st.val v' fs' t' ∈
                [.recvResponse m sl.code sl.version fs false, .close] ∧
                isInformational st.val = false) ∧
            (∀ num' st eff, Event.Interim num' st eff ∈ es →
              ∃ m' v' fs', ClientEvent.recvResponse m' st.val v' fs' false ∈
                [.recvResponse m sl.code sl.version fs false, .close] ∧
                isInformational st.val = true) := by
        intro es' hb' hp'
        rcases hp2 with ⟨-, hp2⟩ | ⟨-, hp2⟩
        · refine ⟨[Event.Interim num 101#u16 101#u16] ++ es', (hu1 ▸ hp2).trans hp', ?_, ?_⟩
          · intro num' st eff hmem
            rcases List.mem_append.mp hmem with h1 | h2
            · simp at h1
            · exact False.elim (noRespEvt_of_quiet (hb' _ h2))
          · intro num' st eff hmem
            rcases List.mem_append.mp hmem with h1 | h2
            · simp at h1; rcases h1 with ⟨-, rfl, -⟩
              exact ⟨m, sl.version, fs, by simp [hcode101], by decide⟩
            · exact False.elim (noRespEvt_of_quiet (hb' _ h2))
        · have hp02 : Pushed s.user s2.user [] := by simpa using (hu1 ▸ hp2)
          refine ⟨es', by simpa using hp02.trans hp',
            fun _ _ _ hmem => False.elim (noRespEvt_of_quiet (hb' _ hmem)),
            fun _ _ _ hmem => False.elim (noRespEvt_of_quiet (hb' _ hmem))⟩
      split at h
      · obtain ⟨evs2, hevs2, hI', es3, hp3, hb3⟩ :=
          client_hand_over_raw aR aM cB hH kK cC
            (s := { s2 with read := Read.Paused, write := w0 })
            (sc2.server.trans (d1.trans hclient)) (sc2.config.trans (d2.trans hcfg))
            (by rw [sc2.decoder, d7]; exact hds)
            (by rw [sc2.decoder, d7]; exact hdc)
            (by rw [sc2.decoder, d7]; exact hdhb)
            (by rw [sc2.rules, d3]; exact hri_cl) htr_cl
            (by rw [sc2.segment, d9]; exact hseg) hml_cl _ h
        have hevs2_nil : evs2 = [] := by
          rcases hevs2 with rfl | rfl
          · rfl
          · exfalso
            have := hI'.trace_ok (log ++ [.recvResponse m sl.code sl.version fs false, .close]) .close []
              (by simp [List.append_assoc])
            exact this.1 (by simp)
        subst hevs2_nil
        exact ⟨[.recvResponse m sl.code sl.version fs false, .close],
          by simp [NoSendEv], by simpa [List.append_assoc] using hI', hpush_101 es3 hb3 hp3⟩
      · ok_simp h; subst h
        have hI' : ClientInvFull ctx _ ((log ++ [.recvResponse m sl.code sl.version fs false]) ++ [.close]) :=
          client_closed_inv
            (s := { s2 with read := Read.Paused, write := w0, pending_handoff := some (Handoff.mk num false) })
            (sc2.server.trans (d1.trans hclient)) (sc2.config.trans (d2.trans hcfg))
            (by rw [sc2.decoder, d7]; exact hds)
            (by rw [sc2.decoder, d7]; exact hdc)
            (by rw [sc2.decoder, d7]; exact hdhb)
            (by rw [sc2.rules, d3]; exact hri_cl) htr_cl
            (fun _ => by rw [sc2.exchanges, sc2.oldest, sc2.rules, d3]; exact hex1)
            (by rw [sc2.segment, d9]; exact hseg)
            hml_cl (by simp) (Or.inr ⟨by simp, fun _ h => (by cases h)⟩)
        refine ⟨[.recvResponse m sl.code sl.version fs false, .close],
          by simp [NoSendEv], by simpa [List.append_assoc] using hI',
          hpush_101 [] (by simp) (Pushed.refl _)⟩
    · -- Invalid 101 upgrade: `client_invalid_upgrade`
      unfold rules.Http1.client_invalid_upgrade at h
      ok_simp h; obtain ⟨i, -, s1, he1, hcl⟩ := h
      obtain ⟨sc1, hp1⟩ := emit_core aR aM cB hH kK cC s _ s1 he1
      obtain ⟨evs, hevs, hI', es2, hp2, hb2⟩ :=
        client_close_raw aR aM cB hH kK cC (sc1.server.trans hclient) (sc1.config.trans hcfg) (by rw [sc1.decoder]; exact hds) (by rw [sc1.decoder]; exact hdc) (by rw [sc1.decoder]; exact hdhb) (sc1.rules ▸ hri) htr (by rw [sc1.segment]; exact hseg) hml hcl
      refine ⟨evs, noSendEv_of_close_or_nil hevs, hI', ?_⟩
      rcases hp1 with ⟨-, hp1⟩ | ⟨-, hp1⟩
      · refine ⟨[Event.Error i fictionet_engine_http1.Error.InvalidSwitch] ++ es2, hp1.trans hp2,
          fun _ _ _ hm => by rcases List.mem_append.mp hm with h1 | h2; simp at h1; exact False.elim (noRespEvt_of_quiet (hb2 _ h2)),
          fun _ _ _ hm => by rcases List.mem_append.mp hm with h1 | h2; simp at h1; exact False.elim (noRespEvt_of_quiet (hb2 _ h2))⟩
      · exact ⟨es2, by simpa using hp1.trans hp2,
          fun _ _ _ hm => False.elim (noRespEvt_of_quiet (hb2 _ hm)),
          fun _ _ _ hm => False.elim (noRespEvt_of_quiet (hb2 _ hm))⟩
  · -- status ≠ 101
    rename_i hne101
    have hcode_ne101 : sl.code ≠ 101 := by
      intro hc; apply hne101; apply UScalar.eq_of_val_eq; rw [hR.status]; exact hc
    ok_simp h
    obtain ⟨b_1xx, hb_1xx, h⟩ := h
    have hb_1xx_iff : b_1xx = true ↔ isInformational sl.code = true := by
      unfold isInformational
      rw [← hR.status]
      split at hb_1xx
      · rename_i hge
        split at hb_1xx
        · rename_i hle
          ok_simp hb_1xx; subst hb_1xx
          simp [UScalar.le_equiv] at hge hle
          simp only [true_iff, Bool.and_eq_true, decide_eq_true_eq]
          omega
        · rename_i hnle
          ok_simp hb_1xx; subst hb_1xx
          simp [UScalar.le_equiv] at hge hnle
          simp only [Bool.false_eq_true, false_iff, Bool.and_eq_true, decide_eq_true_eq]
          omega
      · rename_i hnge
        ok_simp hb_1xx; subst hb_1xx
        simp [UScalar.le_equiv] at hnge
        simp only [Bool.false_eq_true, false_iff, Bool.and_eq_true, decide_eq_true_eq]
        omega
    -- Case 2: 1xx interim (not 101)
    split at h
    · rename_i hb_t
      have h1xx : isInformational sl.code = true := hb_1xx_iff.mp hb_t
      have hk_none : kind = .none := framingF_interim_none hf h1xx hcode_ne101
      have hdk_none : s.decoder.response.kind = .None := by
        have hag := hR.body; rw [hk_none] at hag
        cases e : s.decoder.response.kind <;> rw [e] at hag <;> simp [Http1Bridge.Head.KindAgrees] at hag
      unfold rules.Http1.client_interim at h
      ok_simp h
      obtain ⟨ends, hends, num, -, s1, hs1, s2, hact, r_int, hint, eff, -, s3, hemit, h⟩ := h
      have hends_iff : ends = true ↔ s.decoder.response.after = .Close := by
        cases e : s.decoder.response.after <;> rw [e] at hends <;> ok_simp hends <;> subst hends <;> simp
      have hs1_c : s1.server = s.server ∧ s1.config = s.config ∧ s1.rules = s.rules ∧
          s1.read = s.read ∧ s1.connection = s.connection ∧
          s1.decoder = s.decoder ∧ s1.reading = s.reading ∧ s1.segment = s.segment ∧
          s1.exchanges = s.exchanges ∧ s1.oldest = s.oldest ∧
          ∃ es1, Pushed s.user s1.user es1 ∧ ∀ e ∈ es1, QuietEvt e := by
        split at hs1
        · cases hw : s.write with
          | Ready | Ended => rw [hw] at hs1; ok_simp hs1; subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, [], Pushed.refl _, by simp⟩
          | Body wb =>
            rw [hw] at hs1; dsimp only at hs1
            split at hs1
            · obtain ⟨sc, hp⟩ := emit_core aR aM cB hH kK cC _ _ s1 hs1
              refine ⟨sc.server, sc.config, sc.rules, sc.read, sc.connection,
                sc.decoder, sc.reading, sc.segment, sc.exchanges, sc.oldest, ?_⟩
              rcases hp with ⟨-, hp⟩ | ⟨-, hp⟩
              · exact ⟨_, hp, by simp [QuietEvt, Benign]⟩
              · exact ⟨[], hp, by simp⟩
            · ok_simp hs1; subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, [], Pushed.refl _, by simp⟩
        · ok_simp hs1; subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, [], Pushed.refl _, by simp⟩
      obtain ⟨u1, u2, u3, u4, u6, u7, u8, u9, u10, u11, es1, hp1, hb1⟩ := hs1_c
      obtain ⟨sc2, hu2⟩ := active_core aR aM cB hH kK cC s1 s2 hact
      have hstops : responseEnds ch sl.version fs false →
          ((s.decoder.response.connection_close || ends) || faulty) = true := by
        intro hre
        rcases interim_stops hR hk_none hre with hcl | haf | hft
        · simp [hcl]
        · simp [hends_iff.mpr haf]
        · simp [hfaulty_iff.mpr hft]
      obtain ⟨hstep, hri_int⟩ := Http1EngineRules.interim_received_spec ch config.failed_pipeline hri hnc hnsw hndue
        m hm sl.code h1xx hcode_ne101 sl.version fs _ hstops r_int (by rw [← u3, ← sc2.rules]; exact hint)
      have htr_int := clientTraceOk_snoc_of htr hstep
      have hml_int : ∀ m' ∈ outstandingMethods (log ++ [.recvResponse m sl.code sl.version fs false]),
          m'.length ≤ Usize.max := meth_len_snoc_interim h1xx hml
      have hnsw_int : ¬ ∃ e ∈ log ++ [.recvResponse m sl.code sl.version fs false],
          Http1EngineRules.ClientEvent.switches e := client_noSwitch_snoc_interim h1xx hcode_ne101 hnsw
      have hr_int_eq : r_int.pending = s.rules.pending ∧ r_int.first = s.rules.first ∧
          r_int.rows = s.rules.rows ∧ r_int.start = s.rules.start := by
        unfold connection.Rules.interim_received at hint; simp only [ok_eq_ok] at hint
        rw [← hint, sc2.rules, u3]; exact ⟨rfl, rfl, rfl, rfl⟩
      obtain ⟨sc3, hp3⟩ := emit_core aR aM cB hH kK cC _ _ s3 hemit
      have hpush_int : ∀ (es' : List (Event B)), (∀ e ∈ es', NoRespEvt e) →
          Pushed s3.user s'.user es' →
          ∀ evs_tail : List ClientEvent,
          ∃ es, Pushed s.user s'.user es ∧
            (∀ num' st eff', Event.ResponseHead num' st eff' ∈ es →
              ∃ m' v' fs' t', ClientEvent.recvResponse m' st.val v' fs' t' ∈
                [.recvResponse m sl.code sl.version fs false] ++ evs_tail ∧
                isInformational st.val = false) ∧
            (∀ num' st eff', Event.Interim num' st eff' ∈ es →
              ∃ m' v' fs', ClientEvent.recvResponse m' st.val v' fs' false ∈
                [.recvResponse m sl.code sl.version fs false] ++ evs_tail ∧
                isInformational st.val = true) := by
        intro es' hb' hp' evs_tail
        have hp12 : Pushed s.user s2.user es1 := hu2 ▸ hp1
        rcases hp3 with ⟨-, hp3⟩ | ⟨-, hp3⟩
        · refine ⟨es1 ++ [Event.Interim num s.decoder.response.status eff] ++ es',
            (hp12.trans hp3).trans hp', ?_, ?_⟩
          · intro num' st eff' hmem
            rcases List.mem_append.mp hmem with h12 | h3
            · rcases List.mem_append.mp h12 with h1' | h2'
              · exact False.elim (noRespEvt_of_quiet (hb1 _ h1'))
              · simp at h2'
            · exact False.elim (hb' _ h3)
          · intro num' st eff' hmem
            rcases List.mem_append.mp hmem with h12 | h3
            · rcases List.mem_append.mp h12 with h1' | h2'
              · exact False.elim (noRespEvt_of_quiet (hb1 _ h1'))
              · simp at h2'; rcases h2' with ⟨-, rfl, -⟩
                exact ⟨m, sl.version, fs, by simp [hR.status], by rw [hR.status]; exact h1xx⟩
            · exact False.elim (hb' _ h3)
        · have hp13 : Pushed s.user s3.user es1 := by simpa using hp12.trans hp3
          refine ⟨es1 ++ es', hp13.trans hp',
            fun _ _ _ hm => by rcases List.mem_append.mp hm with h1 | h2; exact False.elim (noRespEvt_of_quiet (hb1 _ h1)); exact False.elim (hb' _ h2),
            fun _ _ _ hm => by rcases List.mem_append.mp hm with h1 | h2; exact False.elim (noRespEvt_of_quiet (hb1 _ h1)); exact False.elim (hb' _ h2)⟩
      split at h
      · -- `faulty || close = true`: emit error and close
        ok_simp h; obtain ⟨s4, he4, hcl⟩ := h
        obtain ⟨sc4, hp4⟩ := emit_core aR aM cB hH kK cC _ _ s4 he4
        obtain ⟨evs2, hevs2, hI', es5, hp5, hb5⟩ :=
          client_close_raw aR aM cB hH kK cC
            (sc4.server.trans (sc3.server.trans (sc2.server.trans (u1.trans hclient))))
            (sc4.config.trans (sc3.config.trans (sc2.config.trans (u2.trans hcfg))))
            (by rw [sc4.decoder, sc3.decoder, sc2.decoder, u7]; exact hds)
            (by rw [sc4.decoder, sc3.decoder, sc2.decoder, u7]; exact hdc)
            (by rw [sc4.decoder, sc3.decoder, sc2.decoder, u7]; exact hdhb)
            (by rw [sc4.rules, sc3.rules]; exact hri_int) htr_int
            (by rw [sc4.segment, sc3.segment, sc2.segment, u9]; exact hseg)
            hml_int hcl
        have hpush45 : ∃ es', (∀ e ∈ es', NoRespEvt e) ∧ Pushed s3.user s'.user es' := by
          rcases hp4 with ⟨-, hp4⟩ | ⟨-, hp4⟩
          · refine ⟨[Event.Error num fictionet_engine_http1.Error.Incomplete] ++ es5, fun e he => ?_, hp4.trans hp5⟩
            rcases List.mem_append.mp he with h1 | h2
            · simp at h1; subst h1; simp [NoRespEvt]
            · exact noRespEvt_of_quiet (hb5 e h2)
          · exact ⟨es5, fun e he => noRespEvt_of_quiet (hb5 e he), by simpa using hp4.trans hp5⟩
        obtain ⟨es', hb', hp'⟩ := hpush45
        exact ⟨[.recvResponse m sl.code sl.version fs false] ++ evs2,
          fun e he => by rcases List.mem_append.mp he with h1 | h2; simp at h1; subst h1; exact trivial; exact noSendEv_of_close_or_nil hevs2 e h2,
          by simpa [List.append_assoc] using hI', hpush_int es' hb' hp' evs2⟩
      · -- `faulty || close = false`: stay in Read.Head
        rename_i hnfc
        have hnf : faulty = false ∧ s.decoder.response.connection_close = false := by
          simpa [Bool.or_eq_true] using hnfc
        ok_simp h; subst h
        have hndue_int : ¬ ClientEvent.closeDue ch (log ++ [.recvResponse m sl.code sl.version fs false]) := by
          rw [client_closeDue_snoc_recv_iff]
          rintro (hrc | ⟨-, hfi, -⟩)
          · rcases hrc with hc | hcc | hfr | ⟨hfi, -⟩
            · cases hc
            · have := hR.connection_close.mpr hcc; rw [hnf.2] at this; cases this
            · have := hfaulty_iff.mpr (faulty_of_reuse hR hfr); rw [hnf.1] at this; cases this
            · rw [h1xx] at hfi; cases hfi
          · rw [h1xx] at hfi; cases hfi
        obtain ⟨hst_f, hag_f⟩ := hstop_emp (Or.inl hdk_none)
        have hnc_int : ClientEvent.close ∉ log ++ [.recvResponse m sl.code sl.version fs false] := by simp [hnc]
        refine ⟨[.recvResponse m sl.code sl.version fs false], by simp [NoSendEv], ?_,
          by simpa using hpush_int [] (by simp) (Pushed.refl _) []⟩
        exact ⟨sc3.server.trans (sc2.server.trans (u1.trans hclient)),
          sc3.config.trans (sc2.config.trans (u2.trans hcfg)),
          by rw [sc3.decoder, sc2.decoder, u7]; exact hds,
          by rw [sc3.decoder, sc2.decoder, u7]; exact hdc,
          by rw [sc3.decoder, sc2.decoder, u7]; exact hdhb,
          by rw [sc3.rules]; exact hri_int, htr_int,
          fun _ => (by
            rw [sc3.exchanges, sc3.oldest, sc3.rules, sc2.exchanges, sc2.oldest, u10, u11]
            have := hex
            exact ⟨this.distinct,
              fun k => by unfold Http1EngineRules.offOf; rw [hr_int_eq.2.1, hr_int_eq.1]; exact this.keys k,
              fun hp => by rw [hr_int_eq.2.1]; exact this.oldest_hit (hr_int_eq.1 ▸ hp)⟩),
          by rw [sc3.segment, sc2.segment, u9]; exact hseg,
          fun _ _ ha => (by rw [sc3.reading, sc2.reading, u8, hag_f] at ha; cases ha),
          fun _ _ ha => (by rw [sc3.reading, sc2.reading, u8, hag_f] at ha; cases ha),
          hml_int,
          fun hor => (by
            rcases hor with hl | hr | hr | hr
            · rw [sc3.connection] at hl; dsimp only at hl; rw [sc2.connection, u6, hlive] at hl; cases hl
            · rw [sc3.read, sc2.read, u4, hread] at hr; cases hr
            · rw [sc3.read, sc2.read, u4, hread] at hr; cases hr
            · rw [sc3.read, sc2.read, u4, hread] at hr; cases hr),
          fun _ => hnsw_int,
          fun _ hd => absurd hd hndue_int,
          fun _ _ => ⟨hnc_int, hndue_int, by rw [sc3.reading, sc2.reading, u8]; exact hag_f,
            fun hs => (by rw [sc3.reading, sc2.reading, u8, hst_f] at hs; cases hs)⟩,
          fun _ _ hbd => (by rw [sc3.read, sc2.read, u4, hread] at hbd; cases hbd)⟩
    · -- Case 3: final response (not 1xx)
      rename_i hnb_1xx
      have hfin : isInformational sl.code = false := by
        cases e : isInformational sl.code
        · rfl
        · exact absurd (hb_1xx_iff.mpr e) hnb_1xx
      ok_simp h
      obtain ⟨bk, b_tun, hbk, h⟩ := h
      have hbk_eq : bk = s.decoder.response.kind ∧ (b_tun = true ↔ s.decoder.response.kind = .Tunnel) := by
        cases e : s.decoder.response.kind <;> rw [e] at hbk <;> ok_simp hbk <;>
          (simp only [Prod.mk.injEq] at hbk; rcases hbk with ⟨rfl, rfl⟩; simp)
      rcases hbk_eq with ⟨rfl, htun_iff⟩
      split at h
      · -- Case 3a: Tunnel (`client_tunnel`)
        rename_i htun_t
        have hdk_tun : s.decoder.response.kind = .Tunnel := htun_iff.mp htun_t
        have hk_tun : kind = .tunnel := by
          have hag := hR.body; rw [hdk_tun] at hag
          cases kind <;> simp [Http1Bridge.Head.KindAgrees] at hag; rfl
        have hconn_succ : m = str "CONNECT" ∧ isSuccessful sl.code = true :=
          (framingF_tunnel_iff hf hcode_ne101).mp hk_tun
        unfold rules.Http1.client_tunnel at h
        ok_simp h
        obtain ⟨num, -, r_sw, hsw_r, s1, hdrop, s2, hemit, hho⟩ := h
        obtain ⟨hstep, hri_sw⟩ := Http1EngineRules.switch_received_spec ch config.failed_pipeline hri hnc hnsw hndue
          m hm sl.code (Or.inr hconn_succ) sl.version fs false r_sw hsw_r
        have htr_sw := clientTraceOk_snoc_of htr hstep
        have hml_sw : ∀ m' ∈ outstandingMethods (log ++ [.recvResponse m sl.code sl.version fs false]),
            m'.length ≤ Usize.max := meth_len_snoc_switch hml
        have hsw_rm : r_sw.pending.val = s.rules.pending.val - 1 ∧
            r_sw.first.val = (s.rules.first.val + 1) % 2 ^ 64 := by
          unfold connection.Rules.switched at hsw_r; ok_simp hsw_r
          obtain ⟨r0, hrm, heq⟩ := hsw_r; subst heq
          have hR0 := Http1EngineRules.client_remove_oldest_ok hri.start hpos hrm
          exact ⟨hR0.pending, hR0.first⟩
        obtain ⟨-, d3, -, -, -, d7, -, d9, hu1, d1, d2, -⟩ :=
          exchanges_drop_oldest aR aM cB hH kK cC { s with rules := r_sw } s.rules
            hex hpos hsw_rm.1 hsw_rm.2 s1 hdrop
        obtain ⟨sc2, hp2⟩ := emit_core aR aM cB hH kK cC _ _ s2 hemit
        obtain ⟨evs2, hevs2, hI', es3, hp3, hb3⟩ :=
          client_hand_over_raw aR aM cB hH kK cC
            (sc2.server.trans (d1.trans hclient)) (sc2.config.trans (d2.trans hcfg))
            (by rw [sc2.decoder, d7]; exact hds)
            (by rw [sc2.decoder, d7]; exact hdc)
            (by rw [sc2.decoder, d7]; exact hdhb)
            (by rw [sc2.rules, d3]; exact hri_sw) htr_sw
            (by rw [sc2.segment, d9]; exact hseg) hml_sw _ hho
        refine ⟨[.recvResponse m sl.code sl.version fs false] ++ evs2,
          fun e he => by rcases List.mem_append.mp he with h1 | h2; simp at h1; subst h1; exact trivial; exact noSendEv_of_close_or_nil hevs2 e h2,
          by simpa [List.append_assoc] using hI', ?_⟩
        rcases hp2 with ⟨-, hp2⟩ | ⟨-, hp2⟩
        · refine ⟨[Event.ResponseHead num s.decoder.response.status s.decoder.response.status] ++ es3,
            (hu1 ▸ hp2).trans hp3, ?_, ?_⟩
          · intro num' st eff' hm'
            rcases List.mem_append.mp hm' with h1 | h2
            · simp at h1; rcases h1 with ⟨-, rfl, -⟩
              exact ⟨m, sl.version, fs, false, by simp [hR.status], by rw [hR.status]; exact hfin⟩
            · exact False.elim (noRespEvt_of_quiet (hb3 _ h2))
          · intro num' st eff' hm'
            rcases List.mem_append.mp hm' with h1 | h2
            · simp at h1
            · exact False.elim (noRespEvt_of_quiet (hb3 _ h2))
        · have hp02 : Pushed s.user s2.user [] := by simpa using (hu1 ▸ hp2)
          exact ⟨es3, hp02.trans hp3,
            fun _ _ _ hm' => False.elim (noRespEvt_of_quiet (hb3 _ hm')),
            fun _ _ _ hm' => False.elim (noRespEvt_of_quiet (hb3 _ hm'))⟩
      · -- Case 3b: Ordinary final response (`client_final`)
        rename_i hntun
        have hdk_ntun : s.decoder.response.kind ≠ .Tunnel := fun ht => hntun (htun_iff.mpr ht)
        have hk_ntun : kind ≠ .tunnel := by
          intro hk; subst hk; have hag := hR.body
          cases e : s.decoder.response.kind <;> rw [e] at hag <;> simp [Http1Bridge.Head.KindAgrees] at hag
          exact hdk_ntun e
        have hk_nsw : kind ≠ .switched := framingF_ne_switched hf hcode_ne101
        have hconn_not : ¬ (m = str "CONNECT" ∧ isSuccessful sl.code = true) :=
          fun hc => hk_ntun ((framingF_tunnel_iff hf hcode_ne101).mpr hc)
        ok_simp h
        obtain ⟨b_af, hb_af, h⟩ := h
        have hb_af_iff : b_af = true ↔ s.decoder.response.after = .Close := by
          cases e : s.decoder.response.after <;> rw [e] at hb_af <;> ok_simp hb_af <;> subst hb_af <;> simp
        unfold rules.Http1.client_final at h
        ok_simp h
        obtain ⟨num, -, to_cl, hto_cl, r_fin, hfin_r, s1, hdrop, s2, hact, s3, hstop_b,
          eff, -, s4, hemit1, s5, hemit2, emp, hemp, h⟩ := h
        have hto_cl_eq : to_cl = toClose kind := by
          have hag := hR.body
          cases e : s.decoder.response.kind <;>
            (rw [e] at hto_cl hag; simp only [ok_eq_ok] at hto_cl; subst hto_cl;
             cases kind <;> simp [Http1Bridge.Head.KindAgrees, toClose] at hag ⊢)
        have hcloses_spec : responseEnds ch sl.version fs to_cl →
            ((info.close || ((b_af || s.decoder.response.connection_close) || faulty)) || to_cl) = true := by
          intro hre
          rw [hto_cl_eq] at hre
          rcases final_closes hR hk_ntun hk_nsw hre with haf | hcc | hft
          · simp [hb_af_iff.mpr haf]
          · simp [hcc]
          · simp [hfaulty_iff.mpr hft]
        have hreq_spec : (∃ m', ClientEvent.sendRequest m' true ∈ log) →
            sends log = finals log + 1 →
            ((info.close || ((b_af || s.decoder.response.connection_close) || faulty)) || to_cl) = true := by
          intro hex_cl hsf
          obtain ⟨info_last, hlast, hcl_last⟩ := hL.closeLast _ hex_cl.choose_spec hpos
          have hp1 : s.rules.pending.val = 1 := by have := hL.count; omega
          rw [hp1] at hlast; simp only [Nat.sub_self] at hlast
          rw [hrow0] at hlast; cases hlast
          simp [hcl_last]
        obtain ⟨hstep, hri_fin⟩ := Http1EngineRules.final_received_spec ch config.failed_pipeline hri hnc hnsw hndue
          m hm sl.code hfin hconn_not sl.version fs to_cl _ hcloses_spec hreq_spec r_fin hfin_r
        have htr_fin := clientTraceOk_snoc_of htr hstep
        have hml_fin : ∀ m' ∈ outstandingMethods (log ++ [.recvResponse m sl.code sl.version fs to_cl]),
            m'.length ≤ Usize.max := meth_len_snoc_final hfin hml
        have hnsw_fin : ¬ ∃ e ∈ log ++ [.recvResponse m sl.code sl.version fs to_cl],
            Http1EngineRules.ClientEvent.switches e := client_noSwitch_snoc_final hfin hconn_not hnsw
        have hfin_rm : r_fin.pending.val = s.rules.pending.val - 1 ∧
            r_fin.first.val = (s.rules.first.val + 1) % 2 ^ 64 ∧
            (((info.close || ((b_af || s.decoder.response.connection_close) || faulty)) || to_cl) = true →
              r_fin.stop_requests = true) := by
          unfold connection.Rules.final_received at hfin_r; ok_simp hfin_r
          obtain ⟨r0, hrm, heq⟩ := hfin_r; subst heq
          have hR0 := Http1EngineRules.client_remove_oldest_ok hri.start hpos hrm
          exact ⟨hR0.pending, hR0.first, fun hc => by simp [hc]⟩
        obtain ⟨hex1, d3, d4, d5, d6, d7, d8, d9, hu1, d1, d2, -⟩ :=
          exchanges_drop_oldest aR aM cB hH kK cC { s with rules := r_fin } s.rules
            hex hpos hfin_rm.1 hfin_rm.2.1 s1 hdrop
        obtain ⟨sc2, hu2⟩ := active_core aR aM cB hH kK cC _ s2 hact
        have hs3_c : s3.server = s2.server ∧ s3.config = s2.config ∧ s3.rules = s2.rules ∧
            s3.read = s2.read ∧ s3.connection = s2.connection ∧ s3.decoder = s2.decoder ∧
            s3.reading = s2.reading ∧ s3.segment = s2.segment ∧ s3.exchanges = s2.exchanges ∧
            s3.oldest = s2.oldest ∧
            (((info.close || ((b_af || s.decoder.response.connection_close) || faulty)) || to_cl) = false →
              s3.write = s2.write) ∧
            ∃ es3, Pushed s2.user s3.user es3 ∧ ∀ e ∈ es3, QuietEvt e := by
          split at hstop_b
          · rename_i hct
            obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, es3, hp3, hb3⟩ :=
              stop_body_core aR aM cB hH kK cC s2 s3 hstop_b
            exact ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, (fun hf => by rw [hct] at hf; cases hf), es3, hp3, hb3⟩
          · ok_simp hstop_b; subst hstop_b
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, [], Pushed.refl _, by simp⟩
        obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, bwr, es3, hp3, hb3⟩ := hs3_c
        obtain ⟨sc4, hp4⟩ := emit_core aR aM cB hH kK cC s3 _ s4 hemit1
        have hs5_c : SameCore s4 s5 ∧ ∃ es5, Pushed s4.user s5.user es5 ∧ ∀ e ∈ es5, QuietEvt e := by
          split at hemit2
          · obtain ⟨sc5, hp5⟩ := emit_core aR aM cB hH kK cC s4 _ s5 hemit2
            rcases hp5 with ⟨-, hp5⟩ | ⟨-, hp5⟩
            · exact ⟨sc5, _, hp5, by simp [QuietEvt, Benign]⟩
            · exact ⟨sc5, [], hp5, by simp⟩
          · ok_simp hemit2; subst hemit2; exact ⟨SameCore.refl _, [], Pushed.refl _, by simp⟩
        obtain ⟨sc5, es5, hp5, hb5⟩ := hs5_c
        have hsc45 := sc4.trans sc5
        have hpush_fin : ∀ (es' : List (Event B)), (∀ e ∈ es', NoRespEvt e) →
            Pushed s5.user s'.user es' →
            ∀ evs_tail : List ClientEvent,
            ∃ es, Pushed s.user s'.user es ∧
              (∀ num' st eff', Event.ResponseHead num' st eff' ∈ es →
                ∃ m' v' fs' t', ClientEvent.recvResponse m' st.val v' fs' t' ∈
                  [.recvResponse m sl.code sl.version fs to_cl] ++ evs_tail ∧
                  isInformational st.val = false) ∧
              (∀ num' st eff', Event.Interim num' st eff' ∈ es →
                ∃ m' v' fs', ClientEvent.recvResponse m' st.val v' fs' false ∈
                  [.recvResponse m sl.code sl.version fs to_cl] ++ evs_tail ∧
                  isInformational st.val = true) := by
          intro es' hb' hp' evs_tail
          have hp03 : Pushed s.user s3.user es3 := by rw [← hu1, ← hu2]; exact hp3
          have hp4' : Pushed s4.user s'.user (es5 ++ es') := hp5.trans hp'
          have hb4' : ∀ e ∈ es5 ++ es', NoRespEvt e := fun e he => by
            rcases List.mem_append.mp he with h1 | h2; exact noRespEvt_of_quiet (hb5 e h1); exact hb' e h2
          rcases hp4 with ⟨-, hp4⟩ | ⟨-, hp4⟩
          · refine ⟨es3 ++ [Event.ResponseHead num s.decoder.response.status eff] ++ (es5 ++ es'),
              (hp03.trans hp4).trans hp4', ?_, ?_⟩
            · intro num' st eff' hm'
              rcases List.mem_append.mp hm' with h12 | h3'
              · rcases List.mem_append.mp h12 with h1' | h2'
                · exact False.elim (noRespEvt_of_quiet (hb3 _ h1'))
                · simp at h2'; rcases h2' with ⟨-, rfl, -⟩
                  exact ⟨m, sl.version, fs, to_cl, by simp [hR.status], by rw [hR.status]; exact hfin⟩
              · exact False.elim (hb4' _ h3')
            · intro num' st eff' hm'
              rcases List.mem_append.mp hm' with h12 | h3'
              · rcases List.mem_append.mp h12 with h1' | h2'
                · exact False.elim (noRespEvt_of_quiet (hb3 _ h1'))
                · simp at h2'
              · exact False.elim (hb4' _ h3')
          · have hp04 : Pushed s.user s4.user es3 := by simpa using hp03.trans hp4
            refine ⟨es3 ++ (es5 ++ es'), hp04.trans hp4',
              fun _ _ _ hm' => by rcases List.mem_append.mp hm' with h1 | h2; exact False.elim (noRespEvt_of_quiet (hb3 _ h1)); exact False.elim (hb4' _ h2),
              fun _ _ _ hm' => by rcases List.mem_append.mp hm' with h1 | h2; exact False.elim (noRespEvt_of_quiet (hb3 _ h1)); exact False.elim (hb4' _ h2)⟩
        have hdue_implies_ca : ClientEvent.closeDue ch (log ++ [.recvResponse m sl.code sl.version fs to_cl]) →
            ((info.close || ((b_af || s.decoder.response.connection_close) || faulty)) || to_cl) = true := by
          rw [client_closeDue_snoc_recv_iff]
          rintro (hrc | ⟨hex_cl, -, hsf⟩)
          · exact hcloses_spec hrc.ends
          · exact hreq_spec hex_cl hsf
        have hkind_cases : (emp = true ∧ (s.decoder.response.kind = .None ∨ s.decoder.response.kind = .Length 0#u64)) ∨
            (emp = false ∧ (s.decoder.response.kind = .Chunked ∨ s.decoder.response.kind = .UntilClose ∨
              ∃ n, s.decoder.response.kind = .Length n ∧ n ≠ 0#u64)) := by
          cases hdk : s.decoder.response.kind with
          | «None» => rw [hdk] at hemp; simp [rules.empty_body] at hemp; exact Or.inl ⟨hemp, Or.inl rfl⟩
          | Length len =>
            rw [hdk] at hemp; simp [rules.empty_body] at hemp
            by_cases hz : len = 0#u64
            · subst hz; simp at hemp; exact Or.inl ⟨hemp, Or.inr rfl⟩
            · simp [hz] at hemp; exact Or.inr ⟨hemp, Or.inr (Or.inr ⟨len, rfl, hz⟩)⟩
          | Chunked => rw [hdk] at hemp; simp [rules.empty_body] at hemp; exact Or.inr ⟨hemp, Or.inl rfl⟩
          | UntilClose => rw [hdk] at hemp; simp [rules.empty_body] at hemp; exact Or.inr ⟨hemp, Or.inr (Or.inl rfl)⟩
          | Tunnel => exact absurd hdk hdk_ntun
          | Switched =>
            have hag := hR.body; rw [hdk] at hag
            cases kind <;> simp [Http1Bridge.Head.KindAgrees] at hag
            exact absurd rfl hk_nsw
        have hnc_fin : ClientEvent.close ∉ log ++ [.recvResponse m sl.code sl.version fs to_cl] := by simp [hnc]
        have hs5_live : s5.connection.live = true := by
          rw [hsc45.connection, b5, sc2.connection]; dsimp only; rw [d6]; exact hlive
        split at h
        · -- `emp = true`: calls `finish_receive`
          rename_i hemp_t
          rcases hkind_cases with ⟨-, hk_emp⟩ | ⟨hemp_f, -⟩
          · obtain ⟨evs2, hevs2, hI', es6, hp6, hb6⟩ :=
              client_finish_receive_raw aR aM cB hH kK cC
                (hsc45.server.trans (b1.trans (sc2.server.trans (d1.trans hclient))))
                (hsc45.config.trans (b2.trans (sc2.config.trans (d2.trans hcfg))))
                (by rw [hsc45.decoder, b6, sc2.decoder, d7]; exact hds)
                (by rw [hsc45.decoder, b6, sc2.decoder, d7]; exact hdc)
                (by rw [hsc45.decoder, b6, sc2.decoder, d7]; exact hdhb)
                (by rw [hsc45.rules, b3, sc2.rules, d3]; exact hri_fin) htr_fin
                (by rw [hsc45.exchanges, hsc45.oldest, hsc45.rules, b9, b10, b3, sc2.exchanges, sc2.oldest, sc2.rules, d3]; exact hex1)
                (by rw [hsc45.segment, b8, sc2.segment, d9]; exact hseg)
                hml_fin hs5_live (fun _ => hnsw_fin) _ 0#usize
                (fun hc => absurd hc hnc_fin)
                (fun _ hd => hdue_implies_ca hd)
                (fun _ => by rw [hsc45.reading, b7, sc2.reading, d8]; exact hstop_emp hk_emp)
                h
            exact ⟨[.recvResponse m sl.code sl.version fs to_cl] ++ evs2,
              fun e he => by rcases List.mem_append.mp he with h1 | h2; simp at h1; subst h1; exact trivial; exact noSendEv_of_close_or_nil hevs2 e h2,
              by simpa [List.append_assoc] using hI', hpush_fin es6 hb6 hp6 evs2⟩
          · rw [hemp_f] at hemp_t; cases hemp_t
        · -- `emp = false`: enters `Read.Body rd`
          rename_i hemp_f
          rcases hkind_cases with ⟨hemp_t, -⟩ | ⟨-, hk_bd⟩
          · exact absurd hemp_t hemp_f
          · ok_simp h; subst h
            obtain ⟨hst_t, hnh, hnst⟩ := hstop_body hk_bd
            refine ⟨[.recvResponse m sl.code sl.version fs to_cl], by simp [NoSendEv], ?_,
              by simpa using hpush_fin [] (by simp) (Pushed.refl _) []⟩
            exact ⟨hsc45.server.trans (b1.trans (sc2.server.trans (d1.trans hclient))),
              hsc45.config.trans (b2.trans (sc2.config.trans (d2.trans hcfg))),
              by rw [hsc45.decoder, b6, sc2.decoder, d7]; exact hds,
              by rw [hsc45.decoder, b6, sc2.decoder, d7]; exact hdc,
              by rw [hsc45.decoder, b6, sc2.decoder, d7]; exact hdhb,
              by rw [hsc45.rules, b3, sc2.rules, d3]; exact hri_fin, htr_fin,
              fun _ => by rw [hsc45.exchanges, hsc45.oldest, hsc45.rules, b9, b10, b3, sc2.exchanges, sc2.oldest, sc2.rules, d3]; exact hex1,
              by rw [hsc45.segment, b8, sc2.segment, d9]; exact hseg,
              fun _ _ _ => by rw [hsc45.reading, b7, sc2.reading, d8]; exact hst_t,
              fun _ _ ha => by
                rw [hsc45.reading, b7, sc2.reading, d8] at ha
                rw [hsc45.segment, b8, sc2.segment, d9]
                exact hagseg ha,
              hml_fin,
              (fun hor => by
                rcases hor with hl | hr | hr | hr
                · rw [hs5_live] at hl; cases hl
                · cases hr
                · cases hr
                · cases hr),
              fun _ => hnsw_fin,
              fun _ hd => ⟨hs5_live, by rw [hsc45.rules, b3, sc2.rules, d3]; exact hfin_rm.2.2 (hdue_implies_ca hd),
                _, rfl, hdue_implies_ca hd⟩,
              (fun _ hhd => by cases hhd),
              fun rd _ hbd => by
                cases hbd
                exact ⟨hnc_fin, by rw [hsc45.decoder, b6, sc2.decoder, d7]; exact hnh,
                  by rw [hsc45.reading, b7, sc2.reading, d8]; exact hst_t,
                  by rw [hsc45.decoder, b6, sc2.decoder, d7]; exact hnst,
                  fun htc => by dsimp only at htc; simp [htc]⟩⟩

/-! ## Client reading: receive_data, step_dispatch, end_of_stream, read_message, receive -/

theorem client_receive_data_step {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hI : ClientInvFull ctx s log) (rd : Receiving) (b : Bool)
    (h : rules.Http1.receive_data aR aM cB hH kK cC s rd = ok (b, s')) :
    ClientInvFull ctx s' log ∧
    ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, NoRespEvt e := by
  unfold rules.Http1.receive_data at h
  cases hca : s.carry with
  | none =>
    rw [hca] at h; ok_simp h; obtain ⟨-, rfl⟩ := h
    exact ⟨hI, [], Pushed.refl _, by simp⟩
  | some span =>
    rw [hca] at h; dsimp only at h
    ok_simp h
    obtain ⟨r, rd1, hbr, h⟩ := h
    rw [hI.is_client] at hbr; simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok, Prod.mk.injEq] at hbr
    obtain ⟨rfl, rfl⟩ := hbr
    split at h
    · ok_simp h; obtain ⟨s1, hact, -, rfl⟩ := h
      obtain ⟨sc, hu⟩ := active_core aR aM cB hH kK cC { s with carry := none } s' hact
      exact ⟨hI.of_sameCore ⟨sc.server, sc.config, sc.rules, sc.read, sc.write, sc.connection,
        sc.decoder, sc.reading, sc.segment, sc.exchanges, sc.oldest, sc.handoff⟩,
        [], hu ▸ Pushed.refl _, by simp⟩
    · split at h
      · ok_simp h; obtain ⟨-, rfl⟩ := h
        exact ⟨hI.of_sameCore ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          [], Pushed.refl _, by simp⟩
      · ok_simp h; obtain ⟨sp, -, len, -, cnt, -, cut, -, h⟩ := h
        split at h
        · ok_simp h; obtain ⟨-, rfl⟩ := h
          exact ⟨hI.of_sameCore ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
            [], Pushed.refl _, by simp⟩
        · ok_simp h; obtain ⟨bytes, -, o, -, s1, hact, s2, hem, -, rfl⟩ := h
          obtain ⟨sc1, hu1⟩ := active_core aR aM cB hH kK cC { s with carry := o } s1 hact
          obtain ⟨sc2, hp2⟩ := emit_core aR aM cB hH kK cC s1 (Event.Content rd.number bytes) s' hem
          have sc' : SameCore s s' :=
            SameCore.trans ⟨sc1.server, sc1.config, sc1.rules, sc1.read, sc1.write, sc1.connection,
              sc1.decoder, sc1.reading, sc1.segment, sc1.exchanges, sc1.oldest, sc1.handoff⟩ sc2
          refine ⟨hI.of_sameCore sc', ?_⟩
          rcases hp2 with ⟨-, hp2⟩ | ⟨-, hp2⟩
          · exact ⟨[Event.Content rd.number bytes], hu1 ▸ hp2, by simp [NoRespEvt]⟩
          · exact ⟨[], hu1 ▸ hp2, by simp⟩

/-- Dispatching one `Decoder.step` result on a live client (`read = .Head` or `.Body`). -/
theorem client_step_dispatch {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hI : ClientInvFull ctx s log) (hlive : s.connection.live = true)
    (hread : s.read = .Head ∨ ∃ rd, s.read = .Body rd)
    (hstart : s.reading.started = true)
    (held : Held B) (hseg : s.segment = some held)
    (bs : Slice U8) (hbytes0 : fictionet_core.byte_stream.octets.Octets.bytes aR held.bytes = ok bs)
    (s1 : Slice U8) (htail : fields.tail bs held.at = ok s1)
    (step : fictionet_proto_http1.http1.decoder.Step)
    (d' : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES)
    (hstep_dec : fictionet_proto_http1.http1.decoder.Decoder.step s.decoder s1 = ok (step, d'))
    (i : Usize) (_hi : held.at + step.consumed = ok i)
    (b3 : Bool) (hb3 : (if core.option.Option.is_some step.stop = true then ok false else ok true) = ok b3)
    (hdisp : (match step.event with
      | none => do
        let b4 ← match step.stop with
          | none => ok false
          | some a => match a with
            | .Next => ok false
            | .Tunnel => ok false
            | .Switched => ok false
            | .Close => ok true
        if b4 = true then do
          let self1 ← rules.Http1.gave_up aR aM cB hH kK cC
            { s with decoder := d', segment := some { held with «at» := i },
                     reading := { s.reading with started := b3, again := (core.option.Option.is_some step.event && core.option.Option.is_none step.stop) } }
          ok (true, self1)
        else
          ok (true, { s with decoder := d', segment := some { held with «at» := i },
                             reading := { s.reading with started := b3, again := (core.option.Option.is_some step.event && core.option.Option.is_none step.stop) } })
      | some event => do
        let self1 ← rules.Http1.decoded aR aM cB hH kK cC
          { s with decoder := d', segment := some { held with «at» := i },
                   reading := { s.reading with started := b3, again := (core.option.Option.is_some step.event && core.option.Option.is_none step.stop) } }
          event held.at
        ok (true, self1)) = ok (true, s')) :
    ∃ evs : List ClientEvent, (∀ e ∈ evs, NoSendEv e) ∧ ClientInvFull ctx s' (log ++ evs) ∧
      ∃ es, Pushed s.user s'.user es ∧
        (∀ num st eff, Event.ResponseHead num st eff ∈ es →
          ∃ m' v' fs' t', ClientEvent.recvResponse m' st.val v' fs' t' ∈ evs ∧
            isInformational st.val = false) ∧
        (∀ num st eff, Event.Interim num st eff ∈ es →
          ∃ m' v' fs', ClientEvent.recvResponse m' st.val v' fs' false ∈ evs ∧
            isInformational st.val = true) := by
  have hm := decoder_step_meta s.decoder s1 hstep_dec
  have hb3_eq : b3 = core.option.Option.is_none step.stop := by
    cases hs : step.stop <;> rw [hs] at hb3 <;>
      simp [core.option.Option.is_some] at hb3 <;> exact hb3
  have hseg' : ∀ h0, (some { held with «at» := i } : Option (Held B)) = some h0 →
      olen h0.bytes ≤ config.stream_segment.val := by
    intro h0 heq; cases heq; exact hI.seg_bound held hseg
  have hlen_lt : s1.val.length < Usize.max := by
    have h1 := tail_len bs held.at s1 htail
    have h2 := octets_bytes aR held.bytes bs hbytes0
    have h3 := hI.seg_bound held hseg
    have h4 := ctx.segLt
    simp only [Slice.length] at h1 h2
    omega
  rcases hread with hhd | ⟨rd, hbd⟩
  · -- `s.read = .Head`
    obtain ⟨hnc, hndue, -, hst_ok⟩ := hI.head_ok hlive hhd
    obtain ⟨info, m_bytes, hrow0, hm_head, hpos, hask_eq, q, hq⟩ := hst_ok hstart
    have hnsw := hI.no_switch hnc
    have hL := hI.rules_inv.live hnc hnsw
    have hrow_spec : Http1EngineRules.ClientRow m_bytes info := by
      obtain ⟨info', m', h0', hm', hr'⟩ := hL.rows 0 hpos
      rw [hrow0] at h0'; cases h0'
      rw [← List.head?_eq_getElem?, hm_head] at hm'; cases hm'
      exact hr'
    have hm_len : m_bytes.length ≤ Usize.max :=
      hI.meth_len m_bytes (List.mem_of_head? hm_head)
    obtain ⟨m_sl, hmsb⟩ := slice_of_bytes m_bytes hm_len
    have hask_m : fictionet_proto_http1.http1.head.asked m_sl = ok s.decoder.asked := by
      rw [hask_eq]
      exact asked_of_askedOf m_sl info.asked (by rw [hmsb]; exact hrow_spec.asked)
    by_cases hempty : s1.val = []
    · obtain ⟨hstep_eq, hd'_eq⟩ := decoder_step_empty_head s.decoder s1 hq.state hempty hstep_dec
      subst hd'_eq
      rw [hstep_eq] at hdisp hb3_eq
      dsimp only at hdisp; ok_simp hdisp; obtain ⟨b4, hb4, hdisp⟩ := hdisp
      subst hb4; simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok, Prod.mk.injEq] at hdisp
      obtain ⟨-, rfl⟩ := hdisp
      refine ⟨[], by simp, ?_, [], Pushed.refl _, by simp, by simp⟩
      simp only [List.append_nil]
      exact ⟨hI.is_client, hI.cfg, hI.dec_server, hI.dec_config, hI.dec_hb, hI.rules_inv, hI.trace_ok,
        hI.exch, hseg', fun _ _ ha => by simp [core.option.Option.is_some] at ha,
        fun _ _ ha => by simp [core.option.Option.is_some] at ha, hI.meth_len, hI.closed_log,
        hI.no_switch, hI.close_due_ok,
        fun _ _ => ⟨hnc, hndue, by simp [core.option.Option.is_some],
          fun _ => ⟨info, m_bytes, hrow0, hm_head, hpos, hask_eq, q, hq⟩⟩,
        fun _ _ hr => by rw [hhd] at hr; cases hr⟩
    · have hstep_hd := Http1Rfc.step_response_head (serverLim config.decoder.limits) ch
        ctx.strict ctx.honorKA ctx.empty0 ctx.scan ctx.room ctx.fit32 ctx.headHU
        s.decoder q hq hI.dec_server m_sl hask_m s1 hempty hlen_lt hstep_dec
      have hstep_ent := decoder_step_head_enter s.decoder s1 hq.state hstep_dec
      rcases hstep_ent.2.2.2.2.2 hI.dec_server with hev | hev | ⟨err, hev⟩
      · -- `step.event = none`
        rw [hev] at hdisp; dsimp only at hdisp
        have hmid_inv : ClientInvFull ctx
            { s with decoder := d', segment := some { held with «at» := i },
                     reading := { s.reading with started := b3, again := (core.option.Option.is_some (none : Option fictionet_proto_http1.http1.decoder.Event) && core.option.Option.is_none step.stop) } }
            log := by
          refine ⟨hI.is_client, hI.cfg, hm.server.trans hI.dec_server, hm.config.trans hI.dec_config,
            hm.head_bounds.trans hI.dec_hb, hI.rules_inv, hI.trace_ok, hI.exch, hseg',
            fun _ _ ha => by simp [core.option.Option.is_some] at ha,
            fun _ _ ha => by simp [core.option.Option.is_some] at ha, hI.meth_len,
            hI.closed_log, hI.no_switch, hI.close_due_ok,
            fun _ _ => ⟨hnc, hndue, by simp [core.option.Option.is_some], ?_⟩,
            fun _ _ hr => by rw [hhd] at hr; cases hr⟩
          intro hst_b3
          have hsn : step.stop = none := by
            cases hst : step.stop with
            | none => rfl
            | some _ => rw [hb3_eq, hst] at hst_b3; simp [core.option.Option.is_none] at hst_b3
          by_cases hmore : (Http1BridgeLinesFacts.ref (Http1Rfc.cltB (serverLim config.decoder.limits)) (q ++ Http1Bridge.sb s1)).out = Http1BridgeLinesFacts.Out.more
          · obtain ⟨-, -, -, hq', -, hask'⟩ := hstep_hd.1 hmore
            exact ⟨info, m_bytes, hrow0, hm_head, hpos, hask'.trans hask_eq, q ++ Http1Bridge.sb s1, hq'⟩
          · exfalso
            rcases (hstep_hd.2 hmore).1 with h1 | ⟨_, h1⟩ <;> (rw [hev] at h1; cases h1)
        ok_simp hdisp; obtain ⟨b4, -, hdisp⟩ := hdisp
        split at hdisp
        · ok_simp hdisp; obtain ⟨s_g, hg, -, rfl⟩ := hdisp
          unfold rules.Http1.gave_up at hg
          simp only [hI.is_client, Bool.false_eq_true, ↓reduceIte, hhd] at hg
          have hmid_inv' : ClientInvFull ctx
              { s with server := false, decoder := d', read := Read.Head,
                       segment := some { held with «at» := i },
                       reading := { s.reading with started := b3, again := (core.option.Option.is_some (none : Option fictionet_proto_http1.http1.decoder.Event) && core.option.Option.is_none step.stop) } }
              log :=
            hmid_inv.of_sameCore ⟨hI.is_client.symm, rfl, rfl, hhd.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          obtain ⟨evs, hevs, hI', es, hp, hb⟩ := client_rejected_step aR aM cB hH kK cC hmid_inv' none hg
          exact ⟨evs, noSendEv_of_close_or_nil hevs, hI', es, hp,
            fun _ _ _ hm' => False.elim (hb _ hm'),
            fun _ _ _ hm' => False.elim (hb _ hm')⟩
        · ok_simp hdisp; obtain ⟨-, rfl⟩ := hdisp
          exact ⟨[], by simp, by simpa using hmid_inv, [], Pushed.refl _, by simp, by simp⟩
      · -- `step.event = some .ResponseHead`
        rw [hev] at hdisp; dsimp only at hdisp; ok_simp hdisp
        obtain ⟨s_dec, hdec, -, rfl⟩ := hdisp
        have hnm : (Http1BridgeLinesFacts.ref (Http1Rfc.cltB (serverLim config.decoder.limits)) (q ++ Http1Bridge.sb s1)).out ≠ Http1BridgeLinesFacts.Out.more := by
          intro hm0; have := (hstep_hd.1 hm0).1; rw [hev] at this; cases this
        obtain ⟨sl, fs, kind, ah, hch⟩ := (hstep_hd.2 hnm).2.1.mp hev
        obtain ⟨bytes, hoct, hR, -⟩ := ((hstep_hd.2 hnm).2.2 hev).2 sl fs kind ah hch
        obtain ⟨_, _, _, _, _, hf_raw, -, -⟩ := hch
        rw [hmsb] at hf_raw
        unfold rules.Http1.decoded at hdec; dsimp only at hdec
        have hhe := hstep_ent.2.1 hev
        exact client_response_head_step aR aM cB hH kK cC
          (s := { s with decoder := d', segment := some { held with «at» := i },
                         reading := { s.reading with started := b3, again := (core.option.Option.is_some (some fictionet_proto_http1.http1.decoder.Event.ResponseHead) && core.option.Option.is_none step.stop) },
                         head_at := held.at, visible_fields := none })
          hI.is_client hI.cfg (hm.server.trans hI.dec_server) (hm.config.trans hI.dec_config)
          (hm.head_bounds.trans hI.dec_hb) hI.rules_inv hI.trace_ok (hI.exch hlive) hseg'
          (fun ha => by
            dsimp only at ha
            simp [core.option.Option.is_some, core.option.Option.is_none] at ha
            rw [hb3_eq, ha]; rfl)
          (fun _ => by simp) hI.meth_len hlive hhd hnc hnsw hndue hrow0 hm_head hpos
          hR hf_raw
          (fun hk => by
            have hne0 := hhe.1 (by rcases hk with h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inr h)))
            cases hst : step.stop with
            | none => exact absurd hst hne0
            | some _ => dsimp only; rw [hb3_eq, hst]; exact ⟨rfl, by simp [core.option.Option.is_some, core.option.Option.is_none]⟩)
          (fun hk => by
            obtain ⟨hsn, hnh, hnst⟩ := hhe.2 (by
              rcases hk with h | h | ⟨n, h, hn⟩
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr ⟨n, h, hn⟩))
            exact ⟨by rw [hb3_eq, hsn]; rfl, hnh, hnst⟩)
          hdec
      · -- `step.event = some (.RejectedResponse err)`
        rw [hev] at hdisp; dsimp only at hdisp; ok_simp hdisp
        obtain ⟨s_dec, hdec, -, rfl⟩ := hdisp
        unfold rules.Http1.decoded at hdec; dsimp only at hdec
        unfold rules.Http1.client_rejected at hdec
        ok_simp hdec; obtain ⟨i0, -, s_e, he, hcl⟩ := hdec
        have hse : s_e.server = false ∧ s_e.config = config ∧ s_e.rules = s.rules ∧
            s_e.decoder = d' ∧ s_e.segment = some { held with «at» := i } ∧
            ∃ es1, Pushed s.user s_e.user es1 ∧ ∀ e ∈ es1, NoRespEvt e := by
          split at he
          · ok_simp he; obtain ⟨i1, -, e1, -, he⟩ := he
            obtain ⟨sc, hp⟩ := emit_core aR aM cB hH kK cC _ _ s_e he
            refine ⟨sc.server.trans hI.is_client, sc.config.trans hI.cfg, sc.rules, sc.decoder, sc.segment, ?_⟩
            rcases hp with ⟨-, hp⟩ | ⟨-, hp⟩
            · exact ⟨_, hp, by simp [NoRespEvt]⟩
            · exact ⟨[], hp, by simp⟩
          · ok_simp he; subst he
            exact ⟨hI.is_client, hI.cfg, rfl, rfl, rfl, [], Pushed.refl _, by simp⟩
        obtain ⟨e1, e2, e3, e4, e5, es1, hp1, hb1⟩ := hse
        obtain ⟨evs, hevs, hI', es2, hp2, hb2⟩ :=
          client_close_raw aR aM cB hH kK cC e1 e2 (by rw [e4]; exact hm.server.trans hI.dec_server)
            (by rw [e4]; exact hm.config.trans hI.dec_config) (by rw [e4]; exact hm.head_bounds.trans hI.dec_hb)
            (e3 ▸ hI.rules_inv) hI.trace_ok (by rw [e5]; exact hseg') hI.meth_len hcl
        refine ⟨evs, noSendEv_of_close_or_nil hevs, hI', es1 ++ es2, hp1.trans hp2, ?_, ?_⟩
        · intro _ _ _ hm'; rcases List.mem_append.mp hm' with h1 | h2
          · exact False.elim (hb1 _ h1)
          · exact False.elim (noRespEvt_of_quiet (hb2 _ h2))
        · intro _ _ _ hm'; rcases List.mem_append.mp hm' with h1 | h2
          · exact False.elim (hb1 _ h1)
          · exact False.elim (noRespEvt_of_quiet (hb2 _ h2))
  · -- `s.read = .Body rd`
    obtain ⟨hnc_bd, hnh, -, hnst, htc_ca⟩ := hI.body_ok rd hlive hbd
    obtain ⟨hnh', hbe, hend, hbrk, hnst', -, hcnt⟩ := decoder_step_body s.decoder s1 hnh hnst hstep_dec
    have hns_cl := decoder_step_body_none_stop s.decoder s1 hnh hnst hstep_dec
    have hmid_body : step.stop = none →
        ClientInvFull ctx
          { s with decoder := d', segment := some { held with «at» := i },
                   reading := { s.reading with started := b3, again := (core.option.Option.is_some step.event && core.option.Option.is_none step.stop) } }
          log := by
      intro hsn
      have hb3t : b3 = true := by rw [hb3_eq, hsn]; rfl
      exact ⟨hI.is_client, hI.cfg, hm.server.trans hI.dec_server, hm.config.trans hI.dec_config,
        hm.head_bounds.trans hI.dec_hb, hI.rules_inv, hI.trace_ok, hI.exch, hseg',
        fun _ _ _ => hb3t, fun _ _ _ => by simp, hI.meth_len, hI.closed_log, hI.no_switch, hI.close_due_ok,
        fun _ hhd => (by rw [hbd] at hhd; cases hhd),
        fun rd' _ hbd' => by rw [hbd] at hbd'; cases hbd'; exact ⟨hnc_bd, hnh', hb3t, hnst' hsn, htc_ca⟩⟩
    rcases hbe with hev | ⟨span, hev⟩ | hev | ⟨err, hev⟩
    · -- `step.event = none`
      rw [hev] at hdisp; dsimp only at hdisp; ok_simp hdisp
      obtain ⟨b4, hb4, hdisp⟩ := hdisp
      cases hst : step.stop with
      | none =>
        rw [hst] at hb4; ok_simp hb4; subst hb4
        simp only [Bool.false_eq_true, ↓reduceIte] at hdisp
        ok_simp hdisp; obtain ⟨-, rfl⟩ := hdisp
        exact ⟨[], by simp, by simpa [hev, hst, core.option.Option.is_some] using hmid_body hst, [], Pushed.refl _, by simp, by simp⟩
      | some a =>
        have ha_cl : a = .Close := by
          have := hns_cl hev (by rw [hst]; simp); rw [hst] at this; cases this; rfl
        subst ha_cl
        rw [hst] at hb4; ok_simp hb4; subst hb4
        simp only [↓reduceIte] at hdisp
        ok_simp hdisp; obtain ⟨s_g, hg, -, rfl⟩ := hdisp
        unfold rules.Http1.gave_up at hg
        simp only [hI.is_client, Bool.false_eq_true, ↓reduceIte, hbd] at hg
        obtain ⟨evs, hevs, hI', es, hp, hb⟩ :=
          client_fail_body_raw aR aM cB hH kK cC
            (s := { s with server := false, decoder := d', read := Read.Body rd,
                           segment := some { held with «at» := i },
                           reading := { s.reading with started := b3, again := (core.option.Option.is_some (none : Option fictionet_proto_http1.http1.decoder.Event) && core.option.Option.is_none step.stop) } })
            rfl hI.cfg
            (hm.server.trans hI.dec_server) (hm.config.trans hI.dec_config)
            (hm.head_bounds.trans hI.dec_hb) hI.rules_inv hI.trace_ok hseg' hI.meth_len _ _ _ hg
        exact ⟨evs, noSendEv_of_close_or_nil hevs, hI', es, hp,
          fun _ _ _ hm' => False.elim (hb _ hm'),
          fun _ _ _ hm' => False.elim (hb _ hm')⟩
    · -- `step.event = some (.Content span)`
      have hsn := hcnt span hev
      rw [hev] at hdisp; dsimp only at hdisp; ok_simp hdisp
      obtain ⟨s_dec, hdec, -, rfl⟩ := hdisp
      unfold rules.Http1.decoded at hdec; rw [hbd] at hdec; dsimp only at hdec
      ok_simp hdec; obtain ⟨i0, -, i1, -, b_rd, s_rd, hrd, heq⟩ := hdec; subst heq
      have hmid := hmid_body hsn
      have hmid' : ClientInvFull ctx
          { s with decoder := d', read := Read.Body rd, segment := some { held with «at» := i },
                   reading := { s.reading with started := b3, again := (core.option.Option.is_some (some (fictionet_proto_http1.http1.decoder.Event.Content span)) && core.option.Option.is_none step.stop) },
                   carry := some { start := i0, «end» := i1 } }
          log :=
        hmid.of_sameCore ⟨rfl, rfl, rfl, hbd.symm, rfl, rfl, rfl, by simp [hev], rfl, rfl, rfl, rfl⟩
      obtain ⟨hI', es, hp, hb⟩ := client_receive_data_step aR aM cB hH kK cC hmid' rd b_rd hrd
      exact ⟨[], by simp, by simpa using hI', es, hp,
        fun _ _ _ hm' => False.elim (hb _ hm'),
        fun _ _ _ hm' => False.elim (hb _ hm')⟩
    · -- `step.event = some .EndBody`
      have hstop_ne := hend hev
      rw [hev] at hdisp; dsimp only at hdisp; ok_simp hdisp
      obtain ⟨s_dec, hdec, -, rfl⟩ := hdisp
      unfold rules.Http1.decoded at hdec; rw [hbd] at hdec; dsimp only at hdec
      unfold rules.Http1.receive_end at hdec; ok_simp hdec
      obtain ⟨s_a, hact, tr, -, hfr⟩ := hdec
      obtain ⟨sc_a, hu_a⟩ := active_core aR aM cB hH kK cC _ s_a hact
      have hst_f : b3 = false := by
        cases hst : step.stop with
        | none => exact absurd hst hstop_ne
        | some _ => rw [hb3_eq, hst]; rfl
      have hag_f : (core.option.Option.is_some (some fictionet_proto_http1.http1.decoder.Event.EndBody) &&
          core.option.Option.is_none step.stop) = false := by
        cases hst : step.stop with
        | none => exact absurd hst hstop_ne
        | some _ => simp [core.option.Option.is_some, core.option.Option.is_none]
      obtain ⟨evs, hevs, hI', es, hp, hb⟩ :=
        client_finish_receive_raw aR aM cB hH kK cC
          (sc_a.server.trans hI.is_client) (sc_a.config.trans hI.cfg)
          (by rw [sc_a.decoder]; exact hm.server.trans hI.dec_server)
          (by rw [sc_a.decoder]; exact hm.config.trans hI.dec_config)
          (by rw [sc_a.decoder]; exact hm.head_bounds.trans hI.dec_hb)
          (sc_a.rules ▸ hI.rules_inv) hI.trace_ok
          (by rw [sc_a.exchanges, sc_a.oldest, sc_a.rules]; exact hI.exch hlive)
          (by rw [sc_a.segment]; exact hseg')
          hI.meth_len (sc_a.connection ▸ hlive) hI.no_switch rd tr
          (fun hc => absurd hc hnc_bd)
          (fun hnc0 hdue => by
            obtain ⟨-, -, rd', hrd', hca'⟩ := hI.close_due_ok hnc0 hdue
            rw [hbd] at hrd'; cases hrd'; exact hca')
          (fun _ => by rw [sc_a.reading]; exact ⟨hst_f, hag_f⟩)
          hfr
      exact ⟨evs, noSendEv_of_close_or_nil hevs, hI', es, hu_a ▸ hp,
        fun _ _ _ hm' => False.elim (hb _ hm'),
        fun _ _ _ hm' => False.elim (hb _ hm')⟩
    · -- `step.event = some (.BrokenBody err)`
      rw [hev] at hdisp; dsimp only at hdisp; ok_simp hdisp
      obtain ⟨s_dec, hdec, -, rfl⟩ := hdisp
      unfold rules.Http1.decoded at hdec; rw [hbd] at hdec; dsimp only at hdec
      unfold rules.Http1.body_failure at hdec; ok_simp hdec
      obtain ⟨reason, -, st_e, -, hfb⟩ := hdec
      obtain ⟨evs, hevs, hI', es, hp, hb⟩ :=
        client_fail_body_raw aR aM cB hH kK cC
          (s := { s with decoder := d', read := Read.Body rd, segment := some { held with «at» := i },
                         reading := { s.reading with started := b3, again := (core.option.Option.is_some (some (fictionet_proto_http1.http1.decoder.Event.BrokenBody err)) && core.option.Option.is_none step.stop) } })
          hI.is_client hI.cfg
          (hm.server.trans hI.dec_server) (hm.config.trans hI.dec_config)
          (hm.head_bounds.trans hI.dec_hb) hI.rules_inv hI.trace_ok hseg' hI.meth_len _ _ _ hfb
      exact ⟨evs, noSendEv_of_close_or_nil hevs, hI', es, hp,
        fun _ _ _ hm' => False.elim (hb _ hm'),
        fun _ _ _ hm' => False.elim (hb _ hm')⟩

theorem client_end_of_stream_step {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hI : ClientInvFull ctx s log) (hlive : s.connection.live = true)
    (hseg_n : s.segment = none) (b : Bool)
    (h : rules.Http1.end_of_stream aR aM cB hH kK cC s = ok (b, s')) :
    ∃ evs : List ClientEvent, (∀ e ∈ evs, NoSendEv e) ∧ ClientInvFull ctx s' (log ++ evs) ∧
      ∃ es, Pushed s.user s'.user es ∧
        (∀ num st eff, Event.ResponseHead num st eff ∈ es →
          ∃ m' v' fs' t', ClientEvent.recvResponse m' st.val v' fs' t' ∈ evs ∧
            isInformational st.val = false) ∧
        (∀ num st eff, Event.Interim num st eff ∈ es →
          ∃ m' v' fs', ClientEvent.recvResponse m' st.val v' fs' false ∈ evs ∧
            isInformational st.val = true) := by
  have hclient_eof : ∀ (s0 s_out : Http1 B H K C HEAD LINES PENDING USER WIRE) (l0 : List ClientEvent),
      s0.server = false → s0.config = config →
      s0.decoder.server = false → s0.decoder.config = config.decoder →
      s0.decoder.head_bounds = ctx.hb →
      Http1EngineRules.ClientInv config.failed_pipeline ch s0.rules l0 →
      ClientTraceOk ch config.failed_pipeline true l0 →
      (∀ held, s0.segment = some held → olen held.bytes ≤ config.stream_segment.val) →
      (∀ m ∈ outstandingMethods l0, m.length ≤ Usize.max) →
      rules.Http1.client_eof aR aM cB hH kK cC s0 = ok s_out →
      ∃ evs, (∀ e ∈ evs, NoSendEv e) ∧ ClientInvFull ctx s_out (l0 ++ evs) ∧
        ∃ es, Pushed s0.user s_out.user es ∧ ∀ e ∈ es, NoRespEvt e := by
    have hloop : ∀ (s0 : Http1 B H K C HEAD LINES PENDING USER WIRE) (num : U64) (left : Usize),
        Ok (rules.Http1.client_eof_loop aR aM cB hH kK cC s0 num left) fun s1 =>
          SameCore s0 s1 ∧ ∃ es, Pushed s0.user s1.user es ∧ ∀ e ∈ es, NoRespEvt e := by
      apply rules.Http1.client_eof_loop.fixpoint_induct
        (motive := fun f => ∀ (s0 : Http1 B H K C HEAD LINES PENDING USER WIRE) (num : U64) (left : Usize),
          Ok (f s0 num left) fun s1 =>
            SameCore s0 s1 ∧ ∃ es, Pushed s0.user s1.user es ∧ ∀ e ∈ es, NoRespEvt e)
      · exact Ok.admissible3 (fun (s0 : Http1 B H K C HEAD LINES PENDING USER WIRE) (_ : U64) (_ : Usize)
          (s1 : Http1 B H K C HEAD LINES PENDING USER WIRE) =>
          SameCore s0 s1 ∧ ∃ es, Pushed s0.user s1.user es ∧ ∀ e ∈ es, NoRespEvt e)
      · intro f ih s0 num left s1 h1
        dsimp only at h1
        split at h1
        · ok_simp h1; obtain ⟨s_a, ha, num1, -, left1, -, h1⟩ := h1
          obtain ⟨sc_a, hp_a⟩ := emit_core aR aM cB hH kK cC s0 _ s_a ha
          obtain ⟨sc_b, es_b, hp_b, hb_b⟩ := ih s_a num1 left1 s1 h1
          refine ⟨sc_a.trans sc_b, ?_⟩
          rcases hp_a with ⟨-, hp_a⟩ | ⟨-, hp_a⟩
          · refine ⟨[Event.Error num fictionet_engine_http1.Error.Incomplete] ++ es_b,
              hp_a.trans hp_b, fun e he => ?_⟩
            rcases List.mem_append.mp he with h1' | h2'
            · simp at h1'; subst h1'; simp [NoRespEvt]
            · exact hb_b e h2'
          · exact ⟨es_b, by simpa using hp_a.trans hp_b, hb_b⟩
        · ok_simp h1; subst h1; exact ⟨SameCore.refl _, [], Pushed.refl _, by simp⟩
    intro s0 s_out l0 hc0 hcfg0 hds0 hdc0 hdhb0 hri0 htr0 hseg0 hml0 heof
    unfold rules.Http1.client_eof at heof
    ok_simp heof; obtain ⟨num, -, left, -, s1, h1, hcl⟩ := heof
    obtain ⟨sc1, es1, hp1, hb1⟩ := hloop _ num left s1 h1
    obtain ⟨evs, hevs, hI', es2, hp2, hb2⟩ :=
      client_close_raw aR aM cB hH kK cC (sc1.server.trans hc0) (sc1.config.trans hcfg0)
        (by rw [sc1.decoder]; exact hds0) (by rw [sc1.decoder]; exact hdc0)
        (by rw [sc1.decoder]; exact hdhb0) (sc1.rules ▸ hri0) htr0
        (by rw [sc1.segment]; exact hseg0) hml0 hcl
    exact ⟨evs, noSendEv_of_close_or_nil hevs, hI', es1 ++ es2, hp1.trans hp2,
      fun e he => by rcases List.mem_append.mp he with h1' | h2'; exact hb1 e h1'; exact noRespEvt_of_quiet (hb2 e h2')⟩
  unfold rules.Http1.end_of_stream at h
  cases hbel : s.below with
  | Open | Failed =>
    rw [hbel] at h; ok_simp h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], by simp, by simpa using hI, [], Pushed.refl _, by simp, by simp⟩
  | Ended ending =>
    rw [hbel] at h; dsimp only at h
    split at h
    · ok_simp h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], by simp, by simpa using hI, [], Pushed.refl _, by simp, by simp⟩
    · ok_simp h
      obtain ⟨s1, hs1, clean, -, h⟩ := h
      have hs1_core : ∃ evs1 : List ClientEvent, (∀ e ∈ evs1, NoSendEv e) ∧
          s1.server = false ∧ s1.config = config ∧
          s1.decoder.server = false ∧ s1.decoder.config = config.decoder ∧
          s1.decoder.head_bounds = ctx.hb ∧
          Http1EngineRules.ClientInv config.failed_pipeline ch s1.rules (log ++ evs1) ∧
          ClientTraceOk ch config.failed_pipeline true (log ++ evs1) ∧
          (s1.connection.live = true → ExchangesOk s1.exchanges s1.oldest s1.rules) ∧
          (∀ held, s1.segment = some held → olen held.bytes ≤ config.stream_segment.val) ∧
          (∀ m ∈ outstandingMethods (log ++ evs1), m.length ≤ Usize.max) ∧
          ((s1.connection.live = false ∨ s1.read = .Paused ∨ s1.read = .Discard ∨ s1.read = .Ended) →
            ClientEvent.close ∈ log ++ evs1) ∧
          (∃ es1, Pushed s.user s1.user es1 ∧ ∀ e ∈ es1, NoRespEvt e) := by
        split at hs1
        · rename_i hst_t
          ok_simp hs1; obtain ⟨step, d', hend, hs1⟩ := hs1
          have hdm := decoder_end_meta s.decoder hend
          rcases hdm.2.2.1 hI.dec_server with hev | hev
          · rw [hev] at hs1; ok_simp hs1; subst hs1
            exact ⟨[], by simp, hI.is_client, hI.cfg, hdm.1.server.trans hI.dec_server,
              hdm.1.config.trans hI.dec_config, hdm.1.head_bounds.trans hI.dec_hb,
              by simpa using hI.rules_inv, by simpa using hI.trace_ok, hI.exch, hI.seg_bound,
              by simpa using hI.meth_len, by simpa using hI.closed_log, [], Pushed.refl _, by simp⟩
          · rw [hev] at hs1; dsimp only at hs1
            unfold rules.Http1.decoded at hs1; dsimp only at hs1
            cases hsr : s.read with
            | Body rd =>
              rw [hsr] at hs1; dsimp only at hs1
              unfold rules.Http1.receive_end at hs1; ok_simp hs1
              obtain ⟨s_a, hact, tr, -, hfr⟩ := hs1
              obtain ⟨sc_a, hu_a⟩ := active_core aR aM cB hH kK cC _ s_a hact
              obtain ⟨hnc_bd, -, -, -, -⟩ := hI.body_ok rd hlive hsr
              have hst_n : s.reading.again = false := by
                cases ha : s.reading.again with
                | false => rfl
                | true => exact absurd hseg_n (hI.again_seg hlive (Or.inr ⟨rd, hsr⟩) ha)
              obtain ⟨evs1, hevs1, hI1, es1, hp1, hb1⟩ :=
                client_finish_receive_raw aR aM cB hH kK cC
                  (sc_a.server.trans hI.is_client) (sc_a.config.trans hI.cfg)
                  (by rw [sc_a.decoder]; exact hdm.1.server.trans hI.dec_server)
                  (by rw [sc_a.decoder]; exact hdm.1.config.trans hI.dec_config)
                  (by rw [sc_a.decoder]; exact hdm.1.head_bounds.trans hI.dec_hb)
                  (sc_a.rules ▸ hI.rules_inv) hI.trace_ok
                  (by rw [sc_a.exchanges, sc_a.oldest, sc_a.rules]; exact hI.exch hlive)
                  (by rw [sc_a.segment]; exact hI.seg_bound)
                  hI.meth_len (sc_a.connection ▸ hlive) hI.no_switch rd tr
                  (fun hc => absurd hc hnc_bd)
                  (fun hnc0 hdue => by
                    obtain ⟨-, -, rd', hrd', hca'⟩ := hI.close_due_ok hnc0 hdue
                    rw [hsr] at hrd'; cases hrd'; exact hca')
                  (fun _ => by rw [sc_a.reading]; exact ⟨rfl, hst_n⟩)
                  hfr
              exact ⟨evs1, noSendEv_of_close_or_nil hevs1, hI1.is_client, hI1.cfg,
                hI1.dec_server, hI1.dec_config, hI1.dec_hb,
                hI1.rules_inv, hI1.trace_ok, hI1.exch, hI1.seg_bound,
                hI1.meth_len, hI1.closed_log, es1, hu_a ▸ hp1, hb1⟩
            | Head | Paused | Discard | Ended =>
              rw [hsr] at hs1; ok_simp hs1; subst hs1
              exact ⟨[], by simp, hI.is_client, hI.cfg, hdm.1.server.trans hI.dec_server,
                hdm.1.config.trans hI.dec_config, hdm.1.head_bounds.trans hI.dec_hb,
                by simpa using hI.rules_inv, by simpa using hI.trace_ok, hI.exch, hI.seg_bound,
                by simpa using hI.meth_len, fun hor => by
                  rw [List.append_nil]; exact hI.closed_log (by rw [hsr]; exact hor), [], Pushed.refl _, by simp⟩
        · ok_simp hs1; subst hs1
          exact ⟨[], by simp, hI.is_client, hI.cfg, hI.dec_server, hI.dec_config, hI.dec_hb,
            by simpa using hI.rules_inv, by simpa using hI.trace_ok, hI.exch, hI.seg_bound,
            by simpa using hI.meth_len, by simpa using hI.closed_log,
            [], Pushed.refl _, by simp⟩
      obtain ⟨evs1, hns1, c1, c2, c3, c4, c5, hri1, htr1, hex1, hseg1, hml1, hcl1, es1, hp1, hb1⟩ := hs1_core
      have hwrap : ∀ (evs2 : List ClientEvent) (hns2 : ∀ e ∈ evs2, NoSendEv e)
          (hI' : ClientInvFull ctx s' ((log ++ evs1) ++ evs2))
          (es2 : List (Event B)) (hp2 : Pushed s1.user s'.user es2) (hb2 : ∀ e ∈ es2, NoRespEvt e),
          ∃ evs : List ClientEvent, (∀ e ∈ evs, NoSendEv e) ∧ ClientInvFull ctx s' (log ++ evs) ∧
            ∃ es, Pushed s.user s'.user es ∧
              (∀ num st eff, Event.ResponseHead num st eff ∈ es →
                ∃ m' v' fs' t', ClientEvent.recvResponse m' st.val v' fs' t' ∈ evs ∧
                  isInformational st.val = false) ∧
              (∀ num st eff, Event.Interim num st eff ∈ es →
                ∃ m' v' fs', ClientEvent.recvResponse m' st.val v' fs' false ∈ evs ∧
                  isInformational st.val = true) := by
        intro evs2 hns2 hI' es2 hp2 hb2
        refine ⟨evs1 ++ evs2,
          fun e he => by rcases List.mem_append.mp he with h1' | h2'; exact hns1 e h1'; exact hns2 e h2',
          by simpa [List.append_assoc] using hI', es1 ++ es2, hp1.trans hp2, ?_, ?_⟩
        · intro _ _ _ hm'; rcases List.mem_append.mp hm' with h1' | h2'
          · exact False.elim (hb1 _ h1')
          · exact False.elim (hb2 _ h2')
        · intro _ _ _ hm'; rcases List.mem_append.mp hm' with h1' | h2'
          · exact False.elim (hb1 _ h1')
          · exact False.elim (hb2 _ h2')
      cases hr1 : s1.read with
      | Head =>
        rw [hr1] at h; dsimp only at h; rw [c1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        ok_simp h; obtain ⟨s2, heof, -, rfl⟩ := h
        obtain ⟨evs2, hns2, hI', es2, hp2, hb2⟩ :=
          hclient_eof s1 s' (log ++ evs1) c1 c2 c3 c4 c5 hri1 htr1 hseg1 hml1 heof
        exact hwrap evs2 hns2 hI' es2 hp2 hb2
      | Body rd =>
        rw [hr1] at h; dsimp only at h
        split at h
        · split at h
          · ok_simp h; obtain ⟨s2, hcbe, -, rfl⟩ := h
            unfold rules.Http1.close_body_eof at hcbe
            ok_simp hcbe; obtain ⟨s_e, he, hcl⟩ := hcbe
            obtain ⟨sc_e, hp_e⟩ := emit_core aR aM cB hH kK cC _ _ s_e he
            obtain ⟨evs2, hevs2, hI', es3, hp3, hb3⟩ :=
              client_close_raw aR aM cB hH kK cC (sc_e.server.trans c1) (sc_e.config.trans c2)
                (by rw [sc_e.decoder]; exact c3) (by rw [sc_e.decoder]; exact c4)
                (by rw [sc_e.decoder]; exact c5) (sc_e.rules ▸ hri1) htr1
                (by rw [sc_e.segment]; exact hseg1) hml1 hcl
            rcases hp_e with ⟨-, hp_e⟩ | ⟨-, hp_e⟩
            · exact hwrap evs2 (noSendEv_of_close_or_nil hevs2) hI' ([Event.EndMessage rd.number 0#usize] ++ es3) (hp_e.trans hp3)
                (fun e he' => by rcases List.mem_append.mp he' with h1' | h2'; simp at h1'; subst h1'; simp [NoRespEvt]; exact noRespEvt_of_quiet (hb3 e h2'))
            · exact hwrap evs2 (noSendEv_of_close_or_nil hevs2) hI' es3 (by simpa using hp_e.trans hp3) (fun e he' => noRespEvt_of_quiet (hb3 e he'))
          · ok_simp h; obtain ⟨s2, hcbb, -, rfl⟩ := h
            unfold rules.Http1.close_body_broken at hcbb
            obtain ⟨evs2, hevs2, hI', es2, hp2, hb2⟩ :=
              client_fail_body_raw aR aM cB hH kK cC
                (s := { s1 with connection := { s1.connection with peer_ended := true } })
                c1 c2 c3 c4 c5 hri1 htr1 hseg1 hml1 _ _ _ hcbb
            exact hwrap evs2 (noSendEv_of_close_or_nil hevs2) hI' es2 hp2 hb2
        · ok_simp h; obtain ⟨s2, hbe, -, rfl⟩ := h
          unfold rules.Http1.body_eof at hbe
          ok_simp hbe; obtain ⟨s_f, hfb, heq⟩ := hbe; subst heq
          obtain ⟨evs2, hevs2, hI', es2, hp2, hb2⟩ :=
            client_fail_body_raw aR aM cB hH kK cC c1 c2 c3 c4 c5 hri1 htr1 hseg1 hml1 _ _ _ hfb
          have hcin_f : ClientEvent.close ∈ (log ++ evs1) ++ evs2 := by
            unfold rules.Http1.fail_body at hfb
            rw [c1] at hfb; simp only [Bool.false_eq_true, ↓reduceIte] at hfb
            ok_simp hfb; obtain ⟨_, -, _, _, -, _, -, hcl_f⟩ := hfb
            have := (close_core aR aM cB hH kK cC _ s_f hcl_f).2.2.2.2.2.1
            exact hI'.closed_log (Or.inl this)
          have hI'' : ClientInvFull ctx { s_f with read := Read.Ended, connection := { s_f.connection with peer_ended := true } } ((log ++ evs1) ++ evs2) :=
            client_closed_inv hI'.is_client hI'.cfg hI'.dec_server hI'.dec_config hI'.dec_hb
              hI'.rules_inv hI'.trace_ok (fun hl => hI'.exch hl) hI'.seg_bound
              hI'.meth_len hcin_f (Or.inr ⟨by simp, fun _ h => (by cases h)⟩)
          exact hwrap evs2 (noSendEv_of_close_or_nil hevs2) hI'' es2 hp2 hb2
      | Paused =>
        rw [hr1] at h; dsimp only at h
        ok_simp h; obtain ⟨s2, hpe, -, rfl⟩ := h
        unfold rules.Http1.paused_eof at hpe
        ok_simp hpe; obtain ⟨r_er, her, heq⟩ := hpe; subst heq
        have hri2 := Http1EngineRules.client_end_requests_spec ch config.failed_pipeline hri1 r_er her
        have hrows_er : r_er.pending = s1.rules.pending ∧ r_er.first = s1.rules.first := by
          unfold connection.Rules.end_requests at her; simp only [ok_eq_ok] at her; rw [← her]; exact ⟨rfl, rfl⟩
        have hcin1 := hcl1 (Or.inr (Or.inl hr1))
        have hI' : ClientInvFull ctx
            { s1 with rules := r_er, read := Read.Ended, connection := { s1.connection with peer_ended := true } }
            (log ++ evs1) :=
          client_closed_inv c1 c2 c3 c4 c5 hri2 htr1
            (fun hl => by
              have := hex1 hl
              exact ⟨this.distinct,
                fun k => by unfold Http1EngineRules.offOf; rw [hrows_er.2, hrows_er.1]; exact this.keys k,
                fun hp => by rw [hrows_er.2]; exact this.oldest_hit (hrows_er.1 ▸ hp)⟩)
            hseg1 hml1 hcin1 (Or.inr ⟨by simp, fun _ h => (by cases h)⟩)
        exact hwrap [] (by simp) (by simpa using hI') [] (Pushed.refl _) (by simp)
      | Discard =>
        rw [hr1] at h; dsimp only at h
        ok_simp h; obtain ⟨s2, hde, -, rfl⟩ := h
        unfold rules.Http1.discard_eof at hde
        have hcin1 := hcl1 (Or.inr (Or.inr (Or.inl hr1)))
        rcases finish_closure_core aR aM cB hH kK cC _ s' hde with rfl | hcl
        · have hI' : ClientInvFull ctx { s1 with read := Read.Ended, connection := { s1.connection with peer_ended := true } } (log ++ evs1) :=
            client_closed_inv c1 c2 c3 c4 c5 hri1 htr1
              (fun hl => hex1 hl) hseg1 hml1 hcin1 (Or.inr ⟨by simp, fun _ h => (by cases h)⟩)
          exact hwrap [] (by simp) (by simpa using hI') [] (Pushed.refl _) (by simp)
        · obtain ⟨f1, f2, hcl_r, -, -, hlive', f7, -, f9, es2, hp2, hb2⟩ := hcl
          have hri2 := Http1EngineRules.client_close_spec ch config.failed_pipeline hri1 s'.rules hcl_r
          have hI' : ClientInvFull ctx s' (log ++ evs1) :=
            client_closed_inv (f1.trans c1) (f2.trans c2)
              (by rw [f7]; exact c3) (by rw [f7]; exact c4) (by rw [f7]; exact c5)
              hri2 htr1 (fun hl => (by rw [hlive'] at hl; cases hl))
              (by rw [f9]; exact hseg1) hml1 hcin1 (Or.inl hlive')
          exact hwrap [] (by simp) (by simpa using hI') es2 hp2 (fun e he' => noRespEvt_of_quiet (hb2 e he'))
      | Ended =>
        rw [hr1] at h; dsimp only at h
        ok_simp h; obtain ⟨-, rfl⟩ := h
        have hcin1 := hcl1 (Or.inr (Or.inr (Or.inr hr1)))
        have hI' : ClientInvFull ctx s' (log ++ evs1) :=
          client_closed_inv c1 c2 c3 c4 c5 hri1 htr1
            (fun hl => hex1 hl) hseg1 hml1 hcin1 (Or.inr ⟨by rw [hr1]; simp, fun _ h => (by rw [hr1] at h; cases h)⟩)
        exact hwrap [] (by simp) (by simpa using hI') [] (Pushed.refl _) (by simp)

theorem client_read_message_step {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hI : ClientInvFull ctx s log) (hlive : s.connection.live = true)
    (hread : s.read = .Head ∨ ∃ rd, s.read = .Body rd) (b : Bool)
    (h : rules.Http1.read_message aR aM cB hH kK cC s = ok (b, s')) :
    ∃ evs : List ClientEvent, (∀ e ∈ evs, NoSendEv e) ∧ ClientInvFull ctx s' (log ++ evs) ∧
      ∃ es, Pushed s.user s'.user es ∧
        (∀ num st eff, Event.ResponseHead num st eff ∈ es →
          ∃ m' v' fs' t', ClientEvent.recvResponse m' st.val v' fs' t' ∈ evs ∧
            isInformational st.val = false) ∧
        (∀ num st eff, Event.Interim num st eff ∈ es →
          ∃ m' v' fs', ClientEvent.recvResponse m' st.val v' fs' false ∈ evs ∧
            isInformational st.val = true) := by
  unfold rules.Http1.read_message at h
  cases hseg : s.segment with
  | none =>
    rw [hseg] at h; dsimp only at h
    exact client_end_of_stream_step aR aM cB hH kK cC hI hlive hseg b h
  | some held =>
    rw [hseg] at h; dsimp only at h
    ok_simp h; obtain ⟨len, -, h⟩ := h
    have hnot_started_step : ∀ (hns : s.reading.started = false),
        (if s.server = true then do
            let d ← fictionet_proto_http1.http1.decoder.Decoder.impl.request s.decoder
            let s0 ← fictionet_core.byte_stream.octets.Octets.bytes aR held.bytes
            let s1 ← fields.tail s0 held.at
            let (step, d1) ← fictionet_proto_http1.http1.decoder.Decoder.step d s1
            let i ← held.at + step.consumed
            let b3 ← if core.option.Option.is_some step.stop = true then ok false else ok true
            match step.event with
            | none => do
              let b4 ← match step.stop with
                | none => ok false
                | some a => match a with
                  | .Next => ok false | .Tunnel => ok false | .Switched => ok false | .Close => ok true
              if b4 = true then do
                let self1 ← rules.Http1.gave_up aR aM cB hH kK cC
                  { s with decoder := d1, segment := some { held with «at» := i },
                           reading := { s.reading with started := b3, again := (core.option.Option.is_some step.event && core.option.Option.is_none step.stop) } }
                ok (true, self1)
              else ok (true, { s with decoder := d1, segment := some { held with «at» := i },
                                      reading := { s.reading with started := b3, again := (core.option.Option.is_some step.event && core.option.Option.is_none step.stop) } })
            | some event => do
              let self1 ← rules.Http1.decoded aR aM cB hH kK cC
                { s with decoder := d1, segment := some { held with «at» := i },
                         reading := { s.reading with started := b3, again := (core.option.Option.is_some step.event && core.option.Option.is_none step.stop) } }
                event held.at
              ok (true, self1)
          else do
            let o ← connection.Rules.oldest s.rules
            match o with
            | none => do
              let self1 ← rules.Http1.extra aR aM cB hH kK cC s
              ok (true, self1)
            | some exchange => do
              let d ← fictionet_proto_http1.http1.decoder.Decoder.impl.response s.decoder exchange.asked
              let s0 ← fictionet_core.byte_stream.octets.Octets.bytes aR held.bytes
              let s1 ← fields.tail s0 held.at
              let (step, d1) ← fictionet_proto_http1.http1.decoder.Decoder.step d s1
              let i ← held.at + step.consumed
              let b3 ← if core.option.Option.is_some step.stop = true then ok false else ok true
              match step.event with
              | none => do
                let b4 ← match step.stop with
                  | none => ok false
                  | some a => match a with
                    | .Next => ok false | .Tunnel => ok false | .Switched => ok false | .Close => ok true
                if b4 = true then do
                  let self1 ← rules.Http1.gave_up aR aM cB hH kK cC
                    { s with decoder := d1, segment := some { held with «at» := i },
                             reading := { s.reading with started := b3, again := (core.option.Option.is_some step.event && core.option.Option.is_none step.stop) } }
                  ok (true, self1)
                else ok (true, { s with decoder := d1, segment := some { held with «at» := i },
                                        reading := { s.reading with started := b3, again := (core.option.Option.is_some step.event && core.option.Option.is_none step.stop) } })
              | some event => do
                let self1 ← rules.Http1.decoded aR aM cB hH kK cC
                  { s with decoder := d1, segment := some { held with «at» := i },
                           reading := { s.reading with started := b3, again := (core.option.Option.is_some step.event && core.option.Option.is_none step.stop) } }
                  event held.at
                ok (true, self1)) = ok (b, s') →
        ∃ evs : List ClientEvent, (∀ e ∈ evs, NoSendEv e) ∧ ClientInvFull ctx s' (log ++ evs) ∧
          ∃ es, Pushed s.user s'.user es ∧
            (∀ num st eff, Event.ResponseHead num st eff ∈ es →
              ∃ m' v' fs' t', ClientEvent.recvResponse m' st.val v' fs' t' ∈ evs ∧
                isInformational st.val = false) ∧
            (∀ num st eff, Event.Interim num st eff ∈ es →
              ∃ m' v' fs', ClientEvent.recvResponse m' st.val v' fs' false ∈ evs ∧
                isInformational st.val = true) := by
      intro hns hbr
      have hhd : s.read = .Head := by
        rcases hread with h0 | ⟨rd, h0⟩
        · exact h0
        · have := (hI.body_ok rd hlive h0).2.2.1; rw [hns] at this; cases this
      obtain ⟨hnc, hndue, hag_f, -⟩ := hI.head_ok hlive hhd
      have hnsw := hI.no_switch hnc
      split at hbr
      · rename_i hst; rw [hI.is_client] at hst; cases hst
      ok_simp hbr; obtain ⟨o, ho, hbr⟩ := hbr
      cases o with
      | none =>
        dsimp only at hbr; ok_simp hbr; obtain ⟨s1, hextra, -, rfl⟩ := hbr
        unfold rules.Http1.extra at hextra
        obtain ⟨hstep_u, hri_u⟩ := Http1EngineRules.unsolicited_spec ch config.failed_pipeline hI.rules_inv hnc hnsw hndue
        have htr_u := clientTraceOk_snoc_of hI.trace_ok hstep_u
        have hml_u := meth_len_snoc_unsolicited hI.meth_len
        obtain ⟨evs2, hevs2, hI', es, hp, hb⟩ :=
          client_close_raw aR aM cB hH kK cC hI.is_client hI.cfg hI.dec_server hI.dec_config hI.dec_hb
            hri_u htr_u hI.seg_bound hml_u hextra
        exact ⟨[.recvUnsolicited] ++ evs2,
          fun e he => by rcases List.mem_append.mp he with h1 | h2; simp at h1; subst h1; exact trivial; exact noSendEv_of_close_or_nil hevs2 e h2,
          by simpa [List.append_assoc] using hI', es, hp,
          fun _ _ _ hm' => False.elim (noRespEvt_of_quiet (hb _ hm')),
          fun _ _ _ hm' => False.elim (noRespEvt_of_quiet (hb _ hm'))⟩
      | some exchange =>
        dsimp only at hbr; ok_simp hbr
        obtain ⟨d_resp, hd_resp, bs, hbytes0, s1, htail, step, d1, hstep_dec, i, hi, b3, hb3, hdisp⟩ := hbr
        have hbt : b = true := by
          cases hse : step.event with
          | none =>
            rw [hse] at hdisp; ok_simp hdisp; obtain ⟨b4, -, hdisp⟩ := hdisp
            split at hdisp
            · ok_simp hdisp; obtain ⟨_, -, rfl, -⟩ := hdisp; rfl
            · simp only [ok_eq_ok, Prod.mk.injEq] at hdisp; exact hdisp.1.symm
          | some _ => rw [hse] at hdisp; ok_simp hdisp; obtain ⟨_, -, rfl, -⟩ := hdisp; rfl
        subst hbt
        obtain ⟨hpos, -, hrow0⟩ := crowAt_of_oldest s.rules exchange ho
        have hL := hI.rules_inv.live hnc hnsw
        obtain ⟨info', m_bytes, h0', hm', -⟩ := hL.rows 0 hpos
        rw [hrow0] at h0'; cases h0'
        have hm_head : (outstandingMethods log).head? = some m_bytes := by
          rw [List.head?_eq_getElem?]; exact hm'
        obtain ⟨hq0, hds0, hdc0, hask0⟩ := Http1Rfc.response_headAt ctx.scan s.decoder d_resp exchange.asked hI.dec_hb hd_resp
        have hI_resp : ClientInvFull ctx
            { s with decoder := d_resp, reading := { s.reading with started := true } } log :=
          ⟨hI.is_client, hI.cfg, hds0.trans hI.dec_server, hdc0.trans hI.dec_config, hq0.bounds,
           hI.rules_inv, hI.trace_ok, hI.exch, hI.seg_bound,
           fun _ _ _ => rfl, hI.again_seg, hI.meth_len, hI.closed_log, hI.no_switch, hI.close_due_ok,
           fun _ _ => ⟨hnc, hndue, hag_f, fun _ => ⟨exchange, m_bytes, hrow0, hm_head, hpos, hask0, [], hq0⟩⟩,
           fun _ _ hr => by rw [hhd] at hr; cases hr⟩
        exact client_step_dispatch aR aM cB hH kK cC
          (s := { s with decoder := d_resp, reading := { s.reading with started := true } })
          hI_resp hlive hread rfl held hseg
          bs hbytes0 s1 htail step d1 hstep_dec i hi b3 hb3 hdisp
    have hstarted_step : ∀ (hst : s.reading.started = true),
        (do
          let s0 ← fictionet_core.byte_stream.octets.Octets.bytes aR held.bytes
          let s1 ← fields.tail s0 held.at
          let (step, d1) ← fictionet_proto_http1.http1.decoder.Decoder.step s.decoder s1
          let i ← held.at + step.consumed
          let b3 ← if core.option.Option.is_some step.stop = true then ok false else ok s.reading.started
          match step.event with
          | none => do
            let b4 ← match step.stop with
              | none => ok false
              | some a => match a with
                | .Next => ok false | .Tunnel => ok false | .Switched => ok false | .Close => ok true
            if b4 = true then do
              let self1 ← rules.Http1.gave_up aR aM cB hH kK cC
                { s with decoder := d1, segment := some { held with «at» := i },
                         reading := { s.reading with started := b3, again := (core.option.Option.is_some step.event && core.option.Option.is_none step.stop) } }
              ok (true, self1)
            else ok (true, { s with decoder := d1, segment := some { held with «at» := i },
                                    reading := { s.reading with started := b3, again := (core.option.Option.is_some step.event && core.option.Option.is_none step.stop) } })
          | some event => do
            let self1 ← rules.Http1.decoded aR aM cB hH kK cC
              { s with decoder := d1, segment := some { held with «at» := i },
                       reading := { s.reading with started := b3, again := (core.option.Option.is_some step.event && core.option.Option.is_none step.stop) } }
              event held.at
            ok (true, self1)) = ok (b, s') →
        ∃ evs : List ClientEvent, (∀ e ∈ evs, NoSendEv e) ∧ ClientInvFull ctx s' (log ++ evs) ∧
          ∃ es, Pushed s.user s'.user es ∧
            (∀ num st eff, Event.ResponseHead num st eff ∈ es →
              ∃ m' v' fs' t', ClientEvent.recvResponse m' st.val v' fs' t' ∈ evs ∧
                isInformational st.val = false) ∧
            (∀ num st eff, Event.Interim num st eff ∈ es →
              ∃ m' v' fs', ClientEvent.recvResponse m' st.val v' fs' false ∈ evs ∧
                isInformational st.val = true) := by
      intro hst hbr
      ok_simp hbr
      obtain ⟨bs, hbytes0, s1, htail, step, d1, hstep_dec, i, hi, b3, hb3, hdisp⟩ := hbr
      have hbt : b = true := by
        cases hse : step.event with
        | none =>
          rw [hse] at hdisp; ok_simp hdisp; obtain ⟨b4, -, hdisp⟩ := hdisp
          split at hdisp
          · ok_simp hdisp; obtain ⟨_, -, rfl, -⟩ := hdisp; rfl
          · simp only [ok_eq_ok, Prod.mk.injEq] at hdisp; exact hdisp.1.symm
        | some _ => rw [hse] at hdisp; ok_simp hdisp; obtain ⟨_, -, rfl, -⟩ := hdisp; rfl
      subst hbt
      rw [hst] at hb3
      exact client_step_dispatch aR aM cB hH kK cC hI hlive hread hst held hseg
        bs hbytes0 s1 htail step d1 hstep_dec i hi b3 hb3 hdisp
    split at h
    · split at h
      · split at h
        · exact hstarted_step ‹_› h
        · rename_i hns; exact hnot_started_step (Bool.eq_false_iff.mpr hns) h
      · unfold rules.Http1.release_segment at h
        ok_simp h; obtain ⟨b1, -, h⟩ := h
        split at h
        · ok_simp h; simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
          refine ⟨[], by simp, ?_, [], Pushed.refl _, by simp, by simp⟩
          simp only [List.append_nil]
          exact ⟨hI.is_client, hI.cfg, hI.dec_server, hI.dec_config, hI.dec_hb,
            hI.rules_inv, hI.trace_ok, hI.exch, fun _ hc => (by cases hc),
            fun _ _ ha => (by cases ha), fun _ _ ha => (by cases ha), hI.meth_len,
            hI.closed_log, hI.no_switch, hI.close_due_ok,
            fun hl hhd => by obtain ⟨h1, h2, -, h4⟩ := hI.head_ok hl hhd; exact ⟨h1, h2, rfl, h4⟩,
            hI.body_ok⟩
        · ok_simp h; obtain ⟨-, rfl⟩ := h
          exact ⟨[], by simp, by simpa using hI, [], Pushed.refl _, by simp, by simp⟩
    · split at h
      · exact hstarted_step ‹_› h
      · rename_i hns; exact hnot_started_step (Bool.eq_false_iff.mpr hns) h

theorem client_receive_step {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hI : ClientInvFull ctx s log) (hlive : s.connection.live = true) (b : Bool)
    (h : rules.Http1.receive aR aM cB hH kK cC s = ok (b, s')) :
    ∃ evs : List ClientEvent, (∀ e ∈ evs, NoSendEv e) ∧ ClientInvFull ctx s' (log ++ evs) ∧
      ∃ es, Pushed s.user s'.user es ∧
        (∀ num st eff, Event.ResponseHead num st eff ∈ es →
          ∃ m' v' fs' t', ClientEvent.recvResponse m' st.val v' fs' t' ∈ evs ∧
            isInformational st.val = false) ∧
        (∀ num st eff, Event.Interim num st eff ∈ es →
          ∃ m' v' fs', ClientEvent.recvResponse m' st.val v' fs' false ∈ evs ∧
            isInformational st.val = true) := by
  have hrel : ∀ (allow : Bool) (b0 : Bool) (s1 : Http1 B H K C HEAD LINES PENDING USER WIRE),
      rules.Http1.release_segment aR aM cB hH kK cC s allow = ok (b0, s1) →
      ClientInvFull ctx s1 log ∧ s1.user = s.user := by
    intro allow b0 s1 hr
    unfold rules.Http1.release_segment at hr
    ok_simp hr; obtain ⟨b1, -, hr⟩ := hr
    split at hr
    · ok_simp hr; simp only [Prod.mk.injEq] at hr; obtain ⟨-, rfl⟩ := hr
      refine ⟨⟨hI.is_client, hI.cfg, hI.dec_server, hI.dec_config, hI.dec_hb,
        hI.rules_inv, hI.trace_ok, hI.exch, fun _ hc => (by cases hc),
        fun _ _ ha => (by cases ha), fun _ _ ha => (by cases ha), hI.meth_len,
        hI.closed_log, hI.no_switch, hI.close_due_ok,
        fun hl hhd => by obtain ⟨h1, h2, -, h4⟩ := hI.head_ok hl hhd; exact ⟨h1, h2, rfl, h4⟩,
        hI.body_ok⟩, rfl⟩
    · ok_simp hr; obtain ⟨-, rfl⟩ := hr; exact ⟨hI, rfl⟩
  unfold rules.Http1.receive at h
  ok_simp h; obtain ⟨br, -, h⟩ := h
  split at h
  · cases hsr : s.read with
    | Head =>
      rw [hsr] at h; dsimp only at h
      exact client_read_message_step aR aM cB hH kK cC hI hlive (Or.inl hsr) b h
    | Body rd =>
      rw [hsr] at h; dsimp only at h
      cases hca : s.carry with
      | none =>
        rw [hca] at h; dsimp only at h
        exact client_read_message_step aR aM cB hH kK cC hI hlive (Or.inr ⟨rd, hsr⟩) b h
      | some _ =>
        rw [hca] at h; dsimp only at h
        obtain ⟨hI', es, hp, hb⟩ := client_receive_data_step aR aM cB hH kK cC hI rd b h
        exact ⟨[], by simp, by simpa using hI', es, hp,
          fun _ _ _ hm' => False.elim (hb _ hm'),
          fun _ _ _ hm' => False.elim (hb _ hm')⟩
    | Paused =>
      rw [hsr] at h; dsimp only at h
      have hcin := hI.closed_log (Or.inr (Or.inl hsr))
      unfold rules.Http1.end_of_stream at h
      cases hbel : s.below with
      | Open | Failed => rw [hbel] at h; ok_simp h; obtain ⟨-, rfl⟩ := h; exact ⟨[], by simp, by simpa using hI, [], Pushed.refl _, by simp, by simp⟩
      | Ended ending =>
        rw [hbel] at h; dsimp only at h
        split at h
        · ok_simp h; obtain ⟨-, rfl⟩ := h; exact ⟨[], by simp, by simpa using hI, [], Pushed.refl _, by simp, by simp⟩
        · ok_simp h; obtain ⟨s1, hs1, clean, -, h⟩ := h
          have hs1_c : s1.server = false ∧ s1.config = config ∧ s1.rules = s.rules ∧
              s1.read = .Paused ∧ s1.connection = s.connection ∧
              s1.decoder.server = false ∧ s1.decoder.config = config.decoder ∧
              s1.decoder.head_bounds = ctx.hb ∧ s1.segment = s.segment ∧
              s1.exchanges = s.exchanges ∧ s1.oldest = s.oldest ∧ s1.user = s.user := by
            split at hs1
            · ok_simp hs1; obtain ⟨step, d', hend, hs1⟩ := hs1
              have hdm := decoder_end_meta s.decoder hend
              rcases hdm.2.2.1 hI.dec_server with hev | hev
              · rw [hev] at hs1; ok_simp hs1; subst hs1
                exact ⟨hI.is_client, hI.cfg, rfl, hsr, rfl, hdm.1.server.trans hI.dec_server,
                  hdm.1.config.trans hI.dec_config, hdm.1.head_bounds.trans hI.dec_hb,
                  rfl, rfl, rfl, rfl⟩
              · rw [hev] at hs1; dsimp only at hs1; unfold rules.Http1.decoded at hs1; rw [hsr] at hs1
                ok_simp hs1; subst hs1
                exact ⟨hI.is_client, hI.cfg, rfl, rfl, rfl, hdm.1.server.trans hI.dec_server,
                  hdm.1.config.trans hI.dec_config, hdm.1.head_bounds.trans hI.dec_hb,
                  rfl, rfl, rfl, rfl⟩
            · ok_simp hs1; subst hs1
              exact ⟨hI.is_client, hI.cfg, rfl, hsr, rfl, hI.dec_server, hI.dec_config, hI.dec_hb,
                rfl, rfl, rfl, rfl⟩
          obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := hs1_c
          rw [c4] at h; dsimp only at h
          ok_simp h; obtain ⟨s2, hpe, -, rfl⟩ := h
          unfold rules.Http1.paused_eof at hpe
          ok_simp hpe; obtain ⟨r_er, her, heq⟩ := hpe; subst heq
          have hri2 := Http1EngineRules.client_end_requests_spec ch config.failed_pipeline (c3 ▸ hI.rules_inv) r_er her
          have hrows_er : r_er.pending = s.rules.pending ∧ r_er.first = s.rules.first := by
            unfold connection.Rules.end_requests at her; simp only [ok_eq_ok] at her; rw [← her, c3]; exact ⟨rfl, rfl⟩
          have hI' : ClientInvFull ctx
              { s1 with rules := r_er, read := Read.Ended, connection := { s1.connection with peer_ended := true } } log :=
            client_closed_inv c1 c2 c6 c7 c8 hri2 hI.trace_ok
              (fun hl => by
                have := hI.exch (c5 ▸ hl)
                rw [c10, c11]
                exact ⟨this.distinct,
                  fun k => by unfold Http1EngineRules.offOf; rw [hrows_er.2, hrows_er.1]; exact this.keys k,
                  fun hp => by rw [hrows_er.2]; exact this.oldest_hit (hrows_er.1 ▸ hp)⟩)
              (by rw [c9]; exact hI.seg_bound)
              hI.meth_len hcin (Or.inr ⟨by simp, fun _ h0 => (by cases h0)⟩)
          exact ⟨[], by simp, by simpa using hI', [], c12 ▸ Pushed.refl _, by simp, by simp⟩
    | Discard =>
      rw [hsr] at h; dsimp only at h
      split at h
      · rename_i hnone
        have hsn : s.segment = none := by cases hsg : s.segment <;> simp [hsg, core.option.Option.is_none] at hnone ⊢
        exact client_end_of_stream_step aR aM cB hH kK cC hI hlive hsn b h
      · ok_simp h; obtain ⟨bu, -, h⟩ := h
        split at h
        · ok_simp h; obtain ⟨s1, hdisc, -, rfl⟩ := h
          unfold rules.Http1.discard at hdisc
          ok_simp hdisc; obtain ⟨seg', hseg', hact⟩ := hdisc
          obtain ⟨sc, hu⟩ := active_core aR aM cB hH kK cC _ s' hact
          have hseg_b : ∀ held, seg' = some held → olen held.bytes ≤ config.stream_segment.val := by
            cases hsg : s.segment with
            | none => rw [hsg] at hseg'; ok_simp hseg'; subst hseg'; intro _ hc; cases hc
            | some held =>
              rw [hsg] at hseg'; ok_simp hseg'; obtain ⟨_, -, hseg'⟩ := hseg'; subst hseg'
              intro held' h'; cases h'; exact hI.seg_bound held hsg
          have hcin := hI.closed_log (Or.inr (Or.inr (Or.inl hsr)))
          have hI1 : ClientInvFull ctx { s with segment := seg', carry := none, reading := { s.reading with again := false } } log :=
            client_closed_inv hI.is_client hI.cfg hI.dec_server hI.dec_config hI.dec_hb
              hI.rules_inv hI.trace_ok hI.exch hseg_b
              hI.meth_len hcin (Or.inr ⟨by rw [hsr]; simp, fun _ h0 => (by rw [hsr] at h0; cases h0)⟩)
          exact ⟨[], by simp, by simpa using hI1.of_sameCore sc, [], hu ▸ Pushed.refl _, by simp, by simp⟩
        · obtain ⟨hI', hu'⟩ := hrel true b s' h
          exact ⟨[], by simp, by simpa using hI', [], hu' ▸ Pushed.refl _, by simp, by simp⟩
    | Ended =>
      rw [hsr] at h; dsimp only at h
      obtain ⟨hI', hu'⟩ := hrel true b s' h
      exact ⟨[], by simp, by simpa using hI', [], hu' ▸ Pushed.refl _, by simp, by simp⟩
  · ok_simp h; obtain ⟨-, rfl⟩ := h
    exact ⟨[], by simp, by simpa using hI, [], Pushed.refl _, by simp, by simp⟩

/-! ## Client drive, request command, and the six engine step theorems -/

theorem client_drive_step {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hI : ClientInvFull ctx s log) (b : Bool)
    (h : rules.Http1.drive aR aM cB hH kK cC s = ok (b, s')) :
    ∃ evs : List ClientEvent, (∀ e ∈ evs, NoSendEv e) ∧ ClientInvFull ctx s' (log ++ evs) ∧
      ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, NoRespEvt e := by
  unfold rules.Http1.drive at h
  ok_simp h; obtain ⟨o, ho, h⟩ := h
  have hclient_own : o = none ∨ o = some .Tick ∨ o = some .Timeout := by
    unfold rules.Http1.own_work at ho
    ok_simp ho; obtain ⟨br, -, ho⟩ := ho
    split at ho
    · cases hw : s.write with
      | Ready =>
        rw [hw] at ho; dsimp only at ho; rw [hI.is_client] at ho
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at ho
        ok_simp ho; obtain ⟨bt, -, ho⟩ := ho
        split at ho <;> (ok_simp ho; subst ho; simp)
      | Body wb =>
        rw [hw] at ho; dsimp only at ho
        cases hwt : wb.waiting with
        | none =>
          rw [hwt] at ho; dsimp only at ho; rw [hI.is_client] at ho
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at ho
          ok_simp ho; obtain ⟨bt, -, ho⟩ := ho
          split at ho <;> (ok_simp ho; subst ho; simp)
        | some dl =>
          rw [hwt] at ho; dsimp only at ho
          split at ho
          · ok_simp ho; subst ho; simp
          · rw [hI.is_client] at ho; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at ho
            ok_simp ho; obtain ⟨bt, -, ho⟩ := ho
            split at ho <;> (ok_simp ho; subst ho; simp)
      | Ended =>
        rw [hw] at ho; dsimp only at ho; rw [hI.is_client] at ho
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at ho
        ok_simp ho; obtain ⟨bt, -, ho⟩ := ho
        split at ho <;> (ok_simp ho; subst ho; simp)
    · ok_simp ho; subst ho; simp
  rcases hclient_own with rfl | rfl | rfl
  · ok_simp h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], by simp, by simpa using hI, [], Pushed.refl _, by simp⟩
  · ok_simp h; obtain ⟨s1, htick, -, rfl⟩ := h
    unfold rules.Http1.tick at htick
    cases hw : s.write with
    | Ready | Ended =>
      rw [hw] at htick; ok_simp htick; subst htick
      exact ⟨[], by simp, by simpa using hI, [], Pushed.refl _, by simp⟩
    | Body wb =>
      rw [hw] at htick; dsimp only at htick
      obtain ⟨sc, hp⟩ := emit_core aR aM cB hH kK cC _ _ s' htick
      have hI' : ClientInvFull ctx s' log :=
        ⟨sc.server.trans hI.is_client, sc.config.trans hI.cfg,
         by rw [sc.decoder]; exact hI.dec_server, by rw [sc.decoder]; exact hI.dec_config,
         by rw [sc.decoder]; exact hI.dec_hb, sc.rules ▸ hI.rules_inv, hI.trace_ok,
         by rw [sc.connection, sc.exchanges, sc.oldest, sc.rules]; exact hI.exch,
         by rw [sc.segment]; exact hI.seg_bound,
         by rw [sc.connection, sc.read, sc.reading]; exact hI.again_started,
         by rw [sc.connection, sc.read, sc.reading, sc.segment]; exact hI.again_seg,
         hI.meth_len, by rw [sc.connection, sc.read]; exact hI.closed_log,
         hI.no_switch, by rw [sc.connection, sc.rules, sc.read]; exact hI.close_due_ok,
         by rw [sc.connection, sc.read, sc.reading, sc.rules, sc.decoder]; exact hI.head_ok,
         by intro rd; rw [sc.connection, sc.read, sc.decoder, sc.reading]; exact hI.body_ok rd⟩
      rcases hp with ⟨-, hp⟩ | ⟨-, hp⟩
      · exact ⟨[], by simp, by simpa using hI', _, hp, by simp [NoRespEvt]⟩
      · exact ⟨[], by simp, by simpa using hI', [], hp, by simp⟩
  · ok_simp h; obtain ⟨s1, hto, -, rfl⟩ := h
    unfold rules.Http1.timeout at hto
    ok_simp hto; obtain ⟨s_a, hab, s_hc, hhc, hfc⟩ := hto
    obtain ⟨sc_a, es_a, hp_a, h_a⟩ := abandon_response_core aR aM cB hH kK cC s s_a hab
    have hb_a : ∀ e ∈ es_a, NoRespEvt e := fun e he => by
      rcases h_a with rfl | ⟨_, _, rfl⟩
      · cases he
      · simp at he; subst he; simp [NoRespEvt]
    have hI_a := hI.of_sameCore sc_a
    obtain ⟨evs, hevs, hI', es_b, hp_b, hb_b⟩ :=
      client_half_close_finish_raw aR aM cB hH kK cC hI_a.is_client hI_a.cfg
        hI_a.dec_server hI_a.dec_config hI_a.dec_hb hI_a.rules_inv hI_a.trace_ok
        hI_a.exch hI_a.seg_bound hI_a.meth_len hhc hfc
    exact ⟨evs, noSendEv_of_close_or_nil hevs, hI', es_a ++ es_b, hp_a.trans hp_b,
      fun e he => by rcases List.mem_append.mp he with h1 | h2; exact hb_a e h1; exact noRespEvt_of_quiet (hb_b e h2)⟩

/-- Shared commit tail for all eight branches of `rules.Http1.client_request`. -/
theorem client_request_commit {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hI : ClientInvFull ctx s log) (hlive : s.connection.live = true)
    (hallow : connection.Rules.request_allowed s.rules = ok true)
    (head : H) (line : rules.RequestLine) (room : B)
    (kind : fictionet_proto_http1.http1.head.BodyKind) (wait : Bool)
    (rctx : RequestContext) (facts : fields.Facts) (empty : Bool) (done : Bool)
    (h : (do
      let (o, self1) ← rules.Http1.encode_request aR aM cB hH kK cC s head line room kind wait rctx
      match o with
      | none => ok (false, self1)
      | some t =>
        let (bytes, asked, traits) := t
        let i ← connection.Rules.impl.pending self1.rules
        let (r1, b4) ← match self1.read with
          | Read.Head => ok (Read.Head, false) | Read.Body _ => ok (self1.read, true)
          | Read.Paused => ok (Read.Paused, false) | Read.Discard => ok (Read.Discard, false)
          | Read.Ended => ok (Read.Ended, false)
        let kept ← if facts.connection.upgrade = true then ok (some head) else ok none
        let (o1, r2) ← connection.Rules.send_request self1.rules
          { asked, close := facts.connection.close, received := empty,
            work := connection.Work.Waiting, upgrade := facts.connection.upgrade, error := none,
            traits, expect := { continue_due := false, sent100 := false, expects := facts.expects } }
        match o1 with
        | none => ok (false, { self1 with read := r1, rules := r2, overrun := true })
        | some number =>
          let (o2, self2) ← rules.Http1.insert aR aM cB hH kK cC
            { self1 with read := r1, rules := r2 } number kept
          let b5 := core.option.Option.is_none o2
          if b5 = true then ok (false, self2)
          else do
            let self3 ← rules.Http1.active aR aM cB hH kK cC
              { self2 with history := { self2.history with pipelined :=
                (self2.history.pipelined || ((i != 0#usize) || b4)) } }
            let self4 ← if empty = true then ok self3
              else rules.Http1.start_request_body aR aM cB hH kK cC self3 number kind wait facts.expects
            let self5 ← rules.Http1.send aR aM cB hH kK cC self4
              (Wire.Octets (fictionet_core.byte_stream.octets.Octets.Range bytes) false)
            ok (true, self5)) = ok (done, s')) :
    ∃ evs : List ClientEvent, ClientInvFull ctx s' (log ++ evs) ∧
      (done = false → evs = [] ∧ s'.user = s.user) ∧
      (done = true → ∃ oc meth c, hH.octets head = ok oc ∧
        fields.part oc line.method.start line.method.end = ok meth ∧
        ClientEvent.sendRequest (Http1Bridge.sb meth) c ∈ evs) := by
  ok_simp h; obtain ⟨o, s1, henc, h⟩ := h
  obtain ⟨sc1, hu1, hmeth_of⟩ := encode_request_core aR aM cB hH kK cC s head line room kind wait rctx (o, s1) henc
  cases o with
  | none =>
    ok_simp h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], by simpa using hI.of_sameCore sc1, fun _ => ⟨rfl, hu1⟩, fun hc => by cases hc⟩
  | some t =>
    rcases t with ⟨bytes, asked, traits⟩
    dsimp only at h
    obtain ⟨oc, meth, safe, idem, hoc, hmp, hmf, hts, hti⟩ := hmeth_of bytes asked traits rfl
    ok_simp h
    obtain ⟨i, -, r1, b4, hr1, kept, -, o1, r2, hsr, h⟩ := h
    have hr1_eq : r1 = s1.read := by
      cases e : s1.read <;> rw [e] at hr1 <;> ok_simp hr1 <;> (simp only [Prod.mk.injEq] at hr1; exact hr1.1.symm)
    have hI1 := hI.of_sameCore sc1
    have hallow1 : connection.Rules.request_allowed s1.rules = ok true := sc1.rules ▸ hallow
    obtain ⟨hstop0, -, -, hpend_lt⟩ := Http1EngineRules.request_allowed_true hallow1
    obtain ⟨hcl0, hsw0, -, -⟩ := hI1.rules_inv.open_ hstop0
    have hL1 := hI1.rules_inv.live hcl0 hsw0
    obtain ⟨asked', safe', idem', hmf', hask_of, hsafe_of, hidem_of⟩ := method_facts_client meth
    rw [hmf] at hmf'; simp only [ok_eq_ok, Prod.mk.injEq] at hmf'
    obtain ⟨rfl, rfl, rfl⟩ := hmf'
    have hrow : Http1EngineRules.ClientRow (Http1Bridge.sb meth)
        { asked, close := facts.connection.close, received := empty,
          work := connection.Work.Waiting, upgrade := facts.connection.upgrade, error := none,
          traits, expect := { continue_due := false, sent100 := false, expects := facts.expects } } :=
      ⟨hask_of, hti.trans hidem_of⟩
    obtain ⟨ho1_eq, hstep, hri2⟩ := Http1EngineRules.send_request_spec ch config.failed_pipeline hI1.rules_inv hallow1
      (Http1Bridge.sb meth) facts.connection.close _ hrow rfl (o1, r2) hsr
    dsimp only at ho1_eq
    subst ho1_eq
    obtain ⟨-, r_ins, hins_r, hr2_eq⟩ := Http1EngineRules.send_request_ok hI1.rules_inv.start hpend_lt hsr
    have hsr_pf : r2.first = s1.rules.first ∧ r2.pending.val = s1.rules.pending.val + 1 ∧
        r2.start = s1.rules.start ∧
        (∀ k < s1.rules.pending.val, Http1EngineRules.crowAt r2 k = Http1EngineRules.crowAt s1.rules k) := by
      subst hr2_eq
      refine ⟨hins_r.first, hins_r.pending, hins_r.start, fun k hk => ?_⟩
      have := Http1EngineRules.crow_insert hins_r hI1.rules_inv.start hpend_lt k (by dsimp only; omega)
      simp [Nat.ne_of_lt hk] at this
      exact this
    have hnext_mod : s1.rules.next_number.val = (s1.rules.first.val + s1.rules.pending.val) % 2 ^ 64 := by
      rw [hL1.next, hL1.first, hL1.count]; simp [Nat.add_mod]
    ok_simp h; obtain ⟨o2, s2, hins, h⟩ := h
    obtain ⟨ho2_ne, hex2, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, hi9, hi10, hi11⟩ :=
      http1_insert_ok aR aM cB hH kK cC (s := { s1 with read := r1, rules := r2 })
        (hI1.exch (sc1.connection ▸ hlive)) hpend_lt hsr_pf.1 hsr_pf.2.1 hnext_mod hins
    have hb5 : core.option.Option.is_none o2 = false := by
      cases o2 with
      | none => exact absurd rfl ho2_ne
      | some _ => rfl
    rw [hb5] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    ok_simp h; obtain ⟨s3, hact, s4, hs4, s5, hsend, rfl, rfl⟩ := h
    obtain ⟨sc3, hu3⟩ := active_core aR aM cB hH kK cC _ s3 hact
    have hs4_c : s4.server = s3.server ∧ s4.config = s3.config ∧ s4.rules = s3.rules ∧
        s4.read = s3.read ∧ s4.connection = s3.connection ∧ s4.decoder = s3.decoder ∧
        s4.reading = s3.reading ∧ s4.segment = s3.segment ∧
        s4.exchanges = s3.exchanges ∧ s4.oldest = s3.oldest ∧ s4.user = s3.user := by
      split at hs4
      · ok_simp hs4; subst hs4; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · unfold rules.Http1.start_request_body at hs4; ok_simp hs4
        obtain ⟨s3a, wt, hwt, hs4⟩ := hs4
        have hs3a : s3a = s3 := by
          split at hwt
          · ok_simp hwt; obtain ⟨_, -, rfl, -⟩ := hwt; rfl
          · ok_simp hwt; obtain ⟨rfl, -⟩ := hwt; rfl
        subst hs3a
        cases kind <;> (ok_simp hs4; subst hs4; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11⟩ := hs4_c
    obtain ⟨sc5, hu5⟩ := send_core aR aM cB hH kK cC s4 _ s' hsend
    have htr2 := clientTraceOk_snoc_of hI1.trace_ok hstep
    have hml2 : ∀ m' ∈ outstandingMethods (log ++ [.sendRequest (Http1Bridge.sb meth) facts.connection.close]),
        m'.length ≤ Usize.max :=
      meth_len_snoc_send hI1.meth_len (by unfold Http1Bridge.sb; simp)
    have hnsw2 : ¬ ∃ e ∈ log ++ [.sendRequest (Http1Bridge.sb meth) facts.connection.close],
        Http1EngineRules.ClientEvent.switches e :=
      client_noSwitch_snoc_send hsw0
    have hndue2 : ¬ ClientEvent.closeDue ch (log ++ [.sendRequest (Http1Bridge.sb meth) facts.connection.close]) :=
      client_closeDue_snoc_send
    have hnc2 : ClientEvent.close ∉ log ++ [.sendRequest (Http1Bridge.sb meth) facts.connection.close] := by
      simp [hcl0]
    refine ⟨[.sendRequest (Http1Bridge.sb meth) facts.connection.close], ?_,
      fun hc => (by cases hc), fun _ => ⟨oc, meth, facts.connection.close, hoc, hmp, by simp⟩⟩
    have hread_eq : s'.read = s1.read := sc5.read.trans (u4.trans (sc3.read.trans (hi4.trans hr1_eq)))
    have hconn_eq : s'.connection = s1.connection := sc5.connection.trans (u5.trans (sc3.connection.trans hi6))
    exact ⟨sc5.server.trans (u1.trans (sc3.server.trans (hi1.trans hI1.is_client))),
      sc5.config.trans (u2.trans (sc3.config.trans (hi2.trans hI1.cfg))),
      by rw [sc5.decoder, u6, sc3.decoder, hi7]; exact hI1.dec_server,
      by rw [sc5.decoder, u6, sc3.decoder, hi7]; exact hI1.dec_config,
      by rw [sc5.decoder, u6, sc3.decoder, hi7]; exact hI1.dec_hb,
      by rw [sc5.rules, u3, sc3.rules, hi3]; exact hri2, htr2,
      fun _ => by rw [sc5.exchanges, sc5.oldest, sc5.rules, u9, u10, u3, sc3.exchanges, sc3.oldest, sc3.rules, hi3]; exact hex2,
      by rw [sc5.segment, u8, sc3.segment, hi9]; exact hI1.seg_bound,
      fun hl hr0 => by
        rw [sc5.reading, u7, sc3.reading, hi8]
        exact hI1.again_started (hconn_eq ▸ hl) (hread_eq ▸ hr0),
      fun hl hr0 => by
        rw [sc5.reading, sc5.segment, u7, u8, sc3.reading, sc3.segment, hi8, hi9]
        exact hI1.again_seg (hconn_eq ▸ hl) (hread_eq ▸ hr0),
      hml2,
      fun hor => by
        rcases hor with hl | hr | hr | hr
        · rw [hconn_eq, sc1.connection, hlive] at hl; cases hl
        · exact absurd (hI1.closed_log (Or.inr (Or.inl (hread_eq ▸ hr)))) hcl0
        · exact absurd (hI1.closed_log (Or.inr (Or.inr (Or.inl (hread_eq ▸ hr))))) hcl0
        · exact absurd (hI1.closed_log (Or.inr (Or.inr (Or.inr (hread_eq ▸ hr))))) hcl0,
      fun _ => hnsw2,
      fun _ hd => absurd hd hndue2,
      fun hl hhd => by
        have hhd1 : s1.read = .Head := hread_eq ▸ hhd
        obtain ⟨-, -, hag_f, hst_ok⟩ := hI1.head_ok (sc1.connection ▸ hlive) hhd1
        refine ⟨hnc2, hndue2, by rw [sc5.reading, u7, sc3.reading, hi8]; exact hag_f, fun hs => ?_⟩
        obtain ⟨info0, m0, hrow0, hm0, hpos0, hask0, q, hq⟩ := hst_ok (by rw [← hi8, ← sc3.reading, ← u7, ← sc5.reading]; exact hs)
        refine ⟨info0, m0, by rw [sc5.rules, u3, sc3.rules, hi3, hsr_pf.2.2.2 0 hpos0]; exact hrow0, ?_,
          by rw [sc5.rules, u3, sc3.rules, hi3, hsr_pf.2.1]; omega,
          by rw [sc5.decoder, u6, sc3.decoder, hi7]; exact hask0,
          q, by rw [sc5.decoder, u6, sc3.decoder, hi7]; exact hq⟩
        rw [Http1EngineRules.om_send, List.head?_append_of_ne_nil _ (by intro he; rw [he] at hm0; cases hm0)]
        exact hm0,
      fun rd hl hbd => by
        have hbd1 : s1.read = .Body rd := hread_eq ▸ hbd
        obtain ⟨-, hnh, hst, hnst, htc⟩ := hI1.body_ok rd (sc1.connection ▸ hlive) hbd1
        exact ⟨hnc2, by rw [sc5.decoder, u6, sc3.decoder, hi7]; exact hnh,
          by rw [sc5.reading, u7, sc3.reading, hi8]; exact hst,
          by rw [sc5.decoder, u6, sc3.decoder, hi7]; exact hnst, htc⟩⟩

theorem client_request_step {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hI : ClientInvFull ctx s log) (hlive : s.connection.live = true)
    (head : H) (line : rules.RequestLine) (room : B)
    (kind : fictionet_proto_http1.http1.head.BodyKind) (wait : Bool)
    (rctx : RequestContext) (done : Bool)
    (h : rules.Http1.client_request aR aM cB hH kK cC s head line room kind wait rctx = ok (done, s')) :
    ∃ evs : List ClientEvent, ClientInvFull ctx s' (log ++ evs) ∧
      (done = false → evs = [] ∧ s'.user = s.user) ∧
      (done = true → ∃ oc meth c, hH.octets head = ok oc ∧
        fields.part oc line.method.start line.method.end = ok meth ∧
        ClientEvent.sendRequest (Http1Bridge.sb meth) c ∈ evs) := by
  unfold rules.Http1.client_request at h
  have hfalse : ok (false, s) = ok (done, s') →
      ∃ evs : List ClientEvent, ClientInvFull ctx s' (log ++ evs) ∧
        (done = false → evs = [] ∧ s'.user = s.user) ∧
        (done = true → ∃ oc meth c, hH.octets head = ok oc ∧
          fields.part oc line.method.start line.method.end = ok meth ∧
          ClientEvent.sendRequest (Http1Bridge.sb meth) c ∈ evs) := by
    intro hf; simp only [ok_eq_ok, Prod.mk.injEq] at hf; obtain ⟨rfl, rfl⟩ := hf
    exact ⟨[], by simpa using hI, fun _ => ⟨rfl, rfl⟩, fun hc => by cases hc⟩
  rw [Http1EngineLengthBody.bind_eq_ok] at h
  obtain ⟨⟨w, b⟩, hwb, h⟩ := h
  rw [uncurry_apply_pair] at h
  cases hsw : s.write with
  | Body _ | Ended =>
    rw [hsw] at hwb; simp only [ok_eq_ok, Prod.mk.injEq] at hwb; obtain ⟨hw, rfl⟩ := hwb
    have hws : w = s.write := hw.symm.trans hsw.symm; subst hws
    simp only [Bool.false_eq_true, not_false_eq_true, decide_true, Bool.or_true, ↓reduceIte] at h
    exact hfalse h
  | Ready =>
    rw [hsw] at hwb; simp only [ok_eq_ok, Prod.mk.injEq] at hwb; obtain ⟨hw, rfl⟩ := hwb
    have hws : w = s.write := hw.symm.trans hsw.symm; subst hws
    have hcond : (s.server || decide ¬ true = true) = false := by simp [hI.is_client]
    rw [hcond] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [Http1EngineLengthBody.bind_eq_ok] at h
    obtain ⟨⟨r, b1⟩, hrb, h⟩ := h
    rw [uncurry_apply_pair] at h
    cases hsr : s.read with
    | Paused | Discard | Ended =>
      rw [hsr] at hrb; simp only [ok_eq_ok, Prod.mk.injEq] at hrb; obtain ⟨hr, rfl⟩ := hrb
      have hrs : r = s.read := hr.symm.trans hsr.symm; subst hrs
      simp only [Bool.false_eq_true, ↓reduceIte] at h; exact hfalse h
    | Head | Body _ =>
      rw [hsr] at hrb; simp only [ok_eq_ok, Prod.mk.injEq] at hrb; obtain ⟨hr, rfl⟩ := hrb
      have hrs : r = s.read := hr.symm.trans hsr.symm; subst hrs
      simp only [↓reduceIte] at h
      rw [Http1EngineLengthBody.bind_eq_ok] at h
      obtain ⟨b2, hb2, h⟩ := h
      have hite_f : ∀ {α : Type} {a b : α}, (if false = true then a else b) = b := fun {_ _ _} => rfl
      have hite_t : ∀ {α : Type} {a b : α}, (if true = true then a else b) = a := fun {_ _ _} => rfl
      cases b2 with
      | false =>
        rw [hite_f] at h; exact hfalse h
      | true =>
        rw [hite_t] at h
        rw [Http1EngineLengthBody.bind_eq_ok] at h
        obtain ⟨b3, -, h⟩ := h
        cases b3 with
        | true =>
          rw [hite_t] at h; exact hfalse h
        | false =>
          rw [hite_f] at h
          rw [Http1EngineLengthBody.bind_eq_ok] at h
          obtain ⟨facts, -, h⟩ := h
          rw [Http1EngineLengthBody.bind_eq_ok] at h
          obtain ⟨empty, -, h⟩ := h
          have hgo := client_request_commit aR aM cB hH kK cC (s' := s') hI hlive hb2 head line room kind wait rctx facts empty done
          have hite : ∀ {P : Prop} {c : Bool} {t e : Result (Bool × Http1 B H K C HEAD LINES PENDING USER WIRE)},
              (t = ok (done, s') → P) → (e = ok (done, s') → P) →
              (if c then t else e) = ok (done, s') → P := fun {_ c _ _} ht he h => by
            cases c; exact he h; exact ht h
          revert h
          repeat (first | exact hfalse | exact hgo | apply hite)

/-! ## The six engine step theorems (client) -/

theorem client_time_step {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hI : ClientInvFull ctx s log) (now : fictionet_core.Time)
    (h : rules.Http1.time aR aM cB hH kK cC s now = ok s') :
    ClientInvFull ctx s' log := by
  unfold rules.Http1.time at h
  split at h <;> (ok_simp h; subst h; exact hI.of_sameCore ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem client_take_below_step {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hI : ClientInvFull ctx s log)
    (ev : fictionet_interface_byte_stream.Event B)
    (h : rules.Http1.take_below aR aM cB hH kK cC s ev = ok s') :
    ClientInvFull ctx s' log := by
  unfold rules.Http1.take_below at h
  cases ev with
  | Data span =>
    dsimp only at h; ok_simp h
    obtain ⟨len, hlen, blen, -, h⟩ := h
    split at h
    · ok_simp h; subst h; exact hI.of_sameCore ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rename_i hok
      have hle : olen span ≤ config.stream_segment.val := by
        have h1 : len.val ≤ s.config.stream_segment.val := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, gt_iff_lt, UScalar.lt_equiv] at hok; omega
        have := octets_len aR span len hlen
        rw [hI.cfg] at h1; omega
      ok_simp h; subst h
      exact ⟨hI.is_client, hI.cfg, hI.dec_server, hI.dec_config, hI.dec_hb,
        hI.rules_inv, hI.trace_ok, hI.exch,
        fun held hh => by cases hh; exact hle,
        hI.again_started, fun _ _ _ => by simp, hI.meth_len, hI.closed_log, hI.no_switch,
        hI.close_due_ok, hI.head_ok, hI.body_ok⟩
  | Ended ending =>
    dsimp only at h; ok_simp h
    obtain ⟨b, b1, -, h⟩ := h
    split at h <;> (ok_simp h; subst h; exact hI.of_sameCore ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  | _ =>
    dsimp only at h; ok_simp h; subst h
    exact hI.of_sameCore ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem client_give_down_step {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hI : ClientInvFull ctx s log)
    {r : Option (fictionet_codec.machine.Down (fictionet_interface_byte_stream.Command B)) ×
      Http1 B H K C HEAD LINES PENDING USER WIRE}
    (h : Http1.Insts.Fictionet_codecMachineSourceDownCommand.next aR aM cB hH kK cC s = ok r) :
    ClientInvFull ctx r.2 log := by
  unfold Http1.Insts.Fictionet_codecMachineSourceDownCommand.next rules.Http1.give_down at h
  generalize core.option.Option.take s.front = p at h
  obtain ⟨o, o1⟩ := p
  ok_simp h
  split at h
  · ok_simp h; subst h; exact hI.of_sameCore ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · split at h
    · ok_simp h
      obtain ⟨len, -, count, -, i, -, h⟩ := h
      split at h
      · ok_simp h; obtain ⟨f, -, o2, -, h⟩ := h; subst h
        exact hI.of_sameCore ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · ok_simp h; obtain ⟨o2, q, -, h⟩ := h; subst h
        exact hI.of_sameCore ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    all_goals
      ok_simp h; obtain ⟨o2, q, -, h⟩ := h; subst h
      exact hI.of_sameCore ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem client_pull_step {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hI : ClientInvFull ctx s log)
    {r : Option (fictionet_codec.machine.Up (Event B)) ×
      Http1 B H K C HEAD LINES PENDING USER WIRE}
    (h : Http1.Insts.Fictionet_codecMachineSourceUpEvent.next aR aM cB hH kK cC s = ok r) :
    ClientInvFull ctx r.2 log := by
  have hunp : ∀ (s0 s1 : Http1 B H K C HEAD LINES PENDING USER WIRE),
      rules.Http1.unpark aR aM cB hH kK cC s0 = ok s1 → SameCore s0 s1 := by
    intro s0 s1 hu; unfold rules.Http1.unpark at hu
    split at hu
    · ok_simp hu; obtain ⟨i, -, hu⟩ := hu; subst hu
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · ok_simp hu; subst hu; exact SameCore.refl _
  unfold Http1.Insts.Fictionet_codecMachineSourceUpEvent.next at h
  ok_simp h; obtain ⟨o, q, -, h⟩ := h
  cases o with
  | none =>
    ok_simp h; subst h
    exact hI.of_sameCore ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | some ev =>
    dsimp only at h
    have hq : SameCore s { s with user := q } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    cases ev with
    | RequestHead _ | ResponseHead _ _ _ | Interim _ _ _ =>
      ok_simp h; obtain ⟨s1, h1, rfl⟩ := h
      exact (hI.of_sameCore hq).of_sameCore (hunp { s with user := q } s1 h1)
    | Content _ _ =>
      ok_simp h; obtain ⟨l, -, i, -, rfl⟩ := h
      exact hI.of_sameCore ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | EndMessage _ _ =>
      dsimp only at h
      split at h
      · ok_simp h; obtain ⟨s1, h1, rfl⟩ := h
        exact (hI.of_sameCore hq).of_sameCore (hunp { s with user := q } s1 h1)
      · ok_simp h; subst h; exact hI.of_sameCore hq
    | _ =>
      ok_simp h; subst h; exact hI.of_sameCore hq

theorem client_advance_step {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hI : ClientInvFull ctx s log) (b : Bool)
    (h : rules.Http1.advance aR aM cB hH kK cC s = ok (b, s')) :
    ∃ evs : List ClientEvent, (∀ e ∈ evs, NoSendEv e) ∧ ClientInvFull ctx s' (log ++ evs) ∧
      ∃ es, Pushed s.user s'.user es ∧
        (∀ num st eff, Event.ResponseHead num st eff ∈ es →
          ∃ m' v' fs' t', ClientEvent.recvResponse m' st.val v' fs' t' ∈ evs ∧
            isInformational st.val = false) ∧
        (∀ num st eff, Event.Interim num st eff ∈ es →
          ∃ m' v' fs', ClientEvent.recvResponse m' st.val v' fs' false ∈ evs ∧
            isInformational st.val = true) := by
  unfold rules.Http1.advance at h
  split at h
  · rename_i hlive
    ok_simp h; obtain ⟨b0, b1, hb0, h⟩ := h
    have hb0e : b0 = s.below := by
      cases e : s.below <;> rw [e] at hb0 <;> ok_simp hb0 <;> (simp only [Prod.mk.injEq] at hb0; exact hb0.1.symm)
    have hseq : ({ s with below := b0 } : Http1 B H K C HEAD LINES PENDING USER WIRE) = s := by rw [hb0e]
    rw [hseq] at h
    split at h
    · ok_simp h; obtain ⟨b2, -, h⟩ := h
      split at h
      · ok_simp h; obtain ⟨s1, htf, -, rfl⟩ := h
        unfold rules.Http1.transport_failed at htf
        ok_simp htf; obtain ⟨s2, hab, len, -, q, -, hcl⟩ := htf
        obtain ⟨sc2, es2, hp2, h2⟩ := abandon_response_core aR aM cB hH kK cC s s2 hab
        have hb2 : ∀ e ∈ es2, NoRespEvt e := fun e he => by
          rcases h2 with rfl | ⟨_, _, rfl⟩; cases he; simp at he; subst he; simp [NoRespEvt]
        have hI2 := hI.of_sameCore sc2
        obtain ⟨evs, hevs, hI', es3, hp3, hb3⟩ :=
          client_close_raw aR aM cB hH kK cC
            (s := { s2 with read := .Ended, wire := q, front := none, wire_octets := 0#usize,
                            reading := { s2.reading with settled := true } })
            hI2.is_client hI2.cfg hI2.dec_server hI2.dec_config hI2.dec_hb
            hI2.rules_inv hI2.trace_ok hI2.seg_bound hI2.meth_len hcl
        refine ⟨evs, noSendEv_of_close_or_nil hevs, hI', es2 ++ es3, hp2.trans hp3, ?_, ?_⟩
        · intro _ _ _ hm'; rcases List.mem_append.mp hm' with h1' | h2'
          · exact False.elim (hb2 _ h1')
          · exact False.elim (noRespEvt_of_quiet (hb3 _ h2'))
        · intro _ _ _ hm'; rcases List.mem_append.mp hm' with h1' | h2'
          · exact False.elim (hb2 _ h1')
          · exact False.elim (noRespEvt_of_quiet (hb3 _ h2'))
      · ok_simp h; obtain ⟨-, rfl⟩ := h
        exact ⟨[], by simp, by simpa using hI, [], Pushed.refl _, by simp, by simp⟩
    · ok_simp h; obtain ⟨b_d, s1, hd, h⟩ := h
      obtain ⟨evs1, hns1, hI1, es1, hp1, hb1⟩ := client_drive_step aR aM cB hH kK cC hI b_d hd
      split at h
      · ok_simp h; obtain ⟨-, rfl⟩ := h
        exact ⟨evs1, hns1, hI1, es1, hp1,
          fun _ _ _ hm' => False.elim (hb1 _ hm'),
          fun _ _ _ hm' => False.elim (hb1 _ hm')⟩
      · rename_i hbd_f
        have hbdf : b_d = false := by simpa using hbd_f
        subst hbdf
        have hs1 : s1 = s := by
          unfold rules.Http1.drive at hd; ok_simp hd; obtain ⟨ow, -, hd⟩ := hd
          cases ow with
          | none => ok_simp hd; simp only [Prod.mk.injEq] at hd; exact hd.2.symm
          | some w =>
            cases w with
            | Tick | FinishServer | Timeout =>
              ok_simp hd; obtain ⟨_, -, heq⟩ := hd; simp only [Prod.mk.injEq] at heq; cases heq.1
            | SendError | ContinueNow =>
              ok_simp hd; obtain ⟨o1, -, hd⟩ := hd
              cases o1 with
              | none => ok_simp hd; simp only [Prod.mk.injEq] at hd; cases hd.1
              | some _ => ok_simp hd; obtain ⟨_, -, heq⟩ := hd; simp only [Prod.mk.injEq] at heq; cases heq.1
        subst hs1
        exact client_receive_step aR aM cB hH kK cC hI hlive b h
  · rename_i hnlive
    have hlf : s.connection.live = false := by simpa using hnlive
    split at h
    · ok_simp h; obtain ⟨-, rfl⟩ := h
      exact ⟨[], by simp, by simpa using hI, [], Pushed.refl _, by simp, by simp⟩
    · unfold rules.Http1.release_segment at h
      ok_simp h; obtain ⟨b1, -, h⟩ := h
      split at h
      · ok_simp h; simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
        refine ⟨[], by simp, ?_, [], Pushed.refl _, by simp, by simp⟩
        simp only [List.append_nil]
        exact client_closed_inv hI.is_client hI.cfg hI.dec_server hI.dec_config hI.dec_hb
          hI.rules_inv hI.trace_ok (fun hl => (by rw [hlf] at hl; cases hl))
          (fun _ hc => (by cases hc)) hI.meth_len (hI.closed_log (Or.inl hlf)) (Or.inl hlf)
      · ok_simp h; simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
        exact ⟨[], by simp, by simpa using hI, [], Pushed.refl _, by simp, by simp⟩

theorem client_command_step {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hI : ClientInvFull ctx s log)
    (cmd : Command B H)
    (h : rules.Http1.command aR aM cB hH kK cC s cmd = ok s') :
    ∃ evs : List ClientEvent, ClientInvFull ctx s' (log ++ evs) ∧
      ((s.user.len.val + 1 ≤ USER.val → s'.user.len.val = s.user.len.val + 1 ∧
          ∃ r', s'.user.slots.val[if s.user.head.val + s.user.len.val < USER.val
            then s.user.head.val + s.user.len.val
            else s.user.head.val + s.user.len.val - USER.val]? = some (some (Event.Refused r'))) ∨
        match cmd with
        | .Request head _ method _ _ _ _ _ =>
          ∃ oc meth c, hH.octets head = ok oc ∧
            fields.part oc method.start method.end = ok meth ∧
            ClientEvent.sendRequest (Http1Bridge.sb meth) c ∈ evs
        | _ => True) := by
  have href : ∀ (s0 : Http1 B H K C HEAD LINES PENDING USER WIRE) (ref : Refusal),
      s0.user = s.user → ClientInvFull ctx s0 log →
      rules.Http1.emit aR aM cB hH kK cC s0 (Event.Refused ref) = ok s' →
      ClientInvFull ctx s' log ∧
        (s.user.len.val + 1 ≤ USER.val → s'.user.len.val = s.user.len.val + 1 ∧
          ∃ r', s'.user.slots.val[if s.user.head.val + s.user.len.val < USER.val
            then s.user.head.val + s.user.len.val
            else s.user.head.val + s.user.len.val - USER.val]? = some (some (Event.Refused r'))) := by
    intro s0 ref hu0 hI0 hem
    obtain ⟨sc, hp⟩ := emit_core aR aM cB hH kK cC s0 (Event.Refused ref) s' hem
    refine ⟨hI0.of_sameCore sc, fun hroom => ?_⟩
    rw [← hu0] at hroom ⊢
    rcases hp with ⟨-, hp⟩ | ⟨hfull, -⟩
    · refine ⟨by simpa using hp.len, ref, ?_⟩
      have hs0 := hp.slots 0 (by simp)
      simpa [Http1EngineLengthBody.qpos] using hs0
    · omega
  unfold rules.Http1.command at h
  split at h
  · rename_i hlive
    ok_simp h; obtain ⟨s1, done1, hcmd, hfin⟩ := h
    have hcancel : s1.user = s.user → ClientInvFull ctx s1 log → done1 = false →
        ClientInvFull ctx s' log ∧
          (s.user.len.val + 1 ≤ USER.val → s'.user.len.val = s.user.len.val + 1 ∧
            ∃ r', s'.user.slots.val[if s.user.head.val + s.user.len.val < USER.val
              then s.user.head.val + s.user.len.val
              else s.user.head.val + s.user.len.val - USER.val]? = some (some (Event.Refused r'))) := by
      intro hu hI1 hdf
      rw [hdf] at hfin; simp only [Bool.false_eq_true, ↓reduceIte] at hfin
      ok_simp hfin; obtain ⟨e1, -, hem⟩ := hfin
      have hsc1 : SameCore s1 { s1 with encoder := e1 } :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact href { s1 with encoder := e1 } Refusal.Invalid hu (hI1.of_sameCore hsc1) hem
    cases cmd with
    | Request head context method target version room kind wait =>
      dsimp only at hcmd; ok_simp hcmd
      obtain ⟨d2, s2, hcr, heq⟩ := hcmd
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
      obtain ⟨evs, hI2, hdf, hdt⟩ :=
        client_request_step aR aM cB hH kK cC hI hlive head { method, target, version } room kind wait context d2 hcr
      cases d2 with
      | false =>
        obtain ⟨rfl, hu2⟩ := hdf rfl
        obtain ⟨hI', href'⟩ := hcancel hu2 (by simpa using hI2) rfl
        exact ⟨[], by simpa using hI', Or.inl href'⟩
      | true =>
        simp only [↓reduceIte, ok_eq_ok] at hfin; subst hfin
        exact ⟨evs, hI2, Or.inr (hdt rfl)⟩
    | Response head context version status reason room kind drain =>
      dsimp only at hcmd; ok_simp hcmd
      obtain ⟨d2, s2, hresp, heq⟩ := hcmd
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
      unfold rules.Http1.respond at hresp
      have hresp' : d2 = false ∧ s2 = s := by
        cases hsw : s.write <;> rw [hsw] at hresp <;> rw [bind_ok, uncurry_apply_pair] at hresp <;> dsimp only at hresp <;>
          (simp only [hI.is_client, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.true_or, ↓reduceIte, ok_eq_ok, Prod.mk.injEq] at hresp;
           exact ⟨hresp.1.symm, by rw [← hresp.2, ← hsw, ← hI.is_client]⟩)
      obtain ⟨rfl, rfl⟩ := hresp'
      obtain ⟨hI', href'⟩ := hcancel rfl hI rfl
      exact ⟨[], by simpa using hI', Or.inl href'⟩
    | Content bytes =>
      dsimp only at hcmd; ok_simp hcmd
      obtain ⟨d2, s2, hsd, heq⟩ := hcmd
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
      rcases send_data_core aR aM cB hH kK cC s bytes (d2, s2) hsd with
        ⟨rfl, sc2, hu2⟩ | ⟨rfl, w, hw, m1, m2, m3, m4, m5, hstay | hfin_s⟩
      · obtain ⟨hI', href'⟩ := hcancel hu2 (hI.of_sameCore sc2) rfl
        exact ⟨[], by simpa using hI', Or.inl href'⟩
      · simp only [↓reduceIte, ok_eq_ok] at hfin; subst hfin
        obtain ⟨hr, hre, hco, hex, hold, hu, hph, w', hw', -⟩ := hstay
        refine ⟨[], ?_, Or.inr trivial⟩
        simp only [List.append_nil]
        exact ⟨m1.symm.trans hI.is_client, m2.symm.trans hI.cfg,
          by rw [← m3]; exact hI.dec_server, by rw [← m3]; exact hI.dec_config,
          by rw [← m3]; exact hI.dec_hb, hr ▸ hI.rules_inv, hI.trace_ok,
          by rw [hco, hex, hold, hr]; exact hI.exch,
          by rw [← m5]; exact hI.seg_bound,
          by rw [hco, hre, ← m4]; exact hI.again_started,
          by rw [hco, hre, ← m4, ← m5]; exact hI.again_seg, hI.meth_len,
          by rw [hco, hre]; exact hI.closed_log, hI.no_switch,
          by rw [hco, hr, hre]; exact hI.close_due_ok,
          by rw [hco, hre, ← m4, hr, ← m3]; exact hI.head_ok,
          by intro rd; rw [hco, hre, ← m3, ← m4]; exact hI.body_ok rd⟩
      · simp only [↓reduceIte, ok_eq_ok] at hfin; subst hfin
        obtain ⟨s_pre, hfs, c1, c2, c3, c4, -, c5, c6, c7, c8, c9, c10, hu, -⟩ := hfin_s
        have hI_pre : ClientInvFull ctx s_pre log :=
          ⟨c1.trans hI.is_client, c2.trans hI.cfg,
           by rw [c6]; exact hI.dec_server, by rw [c6]; exact hI.dec_config,
           by rw [c6]; exact hI.dec_hb, c3 ▸ hI.rules_inv, hI.trace_ok,
           by rw [c5, c9, c10, c3]; exact hI.exch,
           by rw [c8]; exact hI.seg_bound,
           by rw [c5, c4, c7]; exact hI.again_started,
           by rw [c5, c4, c7, c8]; exact hI.again_seg, hI.meth_len,
           by rw [c5, c4]; exact hI.closed_log, hI.no_switch,
           by rw [c5, c3, c4]; exact hI.close_due_ok,
           by rw [c5, c4, c7, c3, c6]; exact hI.head_ok,
           by intro rd; rw [c5, c4, c6, c7]; exact hI.body_ok rd⟩
        obtain ⟨evs, -, hI', -, -, -⟩ :=
          client_finish_sending_step aR aM cB hH kK cC hI_pre _ hfs
        exact ⟨evs, hI', Or.inr trivial⟩
    | Finish =>
      dsimp only at hcmd
      cases hw : s.write with
      | Body w =>
        rw [hw] at hcmd; dsimp only at hcmd
        split at hcmd
        · ok_simp hcmd; obtain ⟨d2, s2, hscde, heq⟩ := hcmd
          simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
          unfold rules.Http1.send_close_delimited_end at hscde
          rw [hI.is_client] at hscde; simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok, Prod.mk.injEq] at hscde
          obtain ⟨rfl, rfl⟩ := hscde
          obtain ⟨hI', href'⟩ := hcancel rfl hI rfl
          exact ⟨[], by simpa using hI', Or.inl href'⟩
        · ok_simp hcmd; obtain ⟨d2, s2, hse, heq⟩ := hcmd
          simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
          rcases send_end_core aR aM cB hH kK cC s none (d2, s2) hse with
            ⟨rfl, sc2, hu2⟩ | ⟨rfl, w', hw', s_pre, hfs, sc_pre, hu_pre⟩
          · obtain ⟨hI', href'⟩ := hcancel hu2 (hI.of_sameCore sc2) rfl
            exact ⟨[], by simpa using hI', Or.inl href'⟩
          · simp only [↓reduceIte, ok_eq_ok] at hfin; subst hfin
            obtain ⟨evs, -, hI', -, -, -⟩ :=
              client_finish_sending_step aR aM cB hH kK cC (hI.of_sameCore sc_pre) w' hfs
            exact ⟨evs, hI', Or.inr trivial⟩
      | _ =>
        rw [hw] at hcmd; dsimp only at hcmd
        ok_simp hcmd; obtain ⟨d2, s2, hse, heq⟩ := hcmd
        simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
        rcases send_end_core aR aM cB hH kK cC s none (d2, s2) hse with
          ⟨rfl, sc2, hu2⟩ | ⟨rfl, w', hw', -⟩
        · obtain ⟨hI', href'⟩ := hcancel hu2 (hI.of_sameCore sc2) rfl
          exact ⟨[], by simpa using hI', Or.inl href'⟩
        · rw [hw] at hw'; cases hw'
    | FinishWith trailers room =>
      dsimp only at hcmd; ok_simp hcmd
      obtain ⟨d2, s2, hse, heq⟩ := hcmd
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
      rcases send_end_core aR aM cB hH kK cC s (some (trailers, room)) (d2, s2) hse with
        ⟨rfl, sc2, hu2⟩ | ⟨rfl, w', hw', s_pre, hfs, sc_pre, hu_pre⟩
      · obtain ⟨hI', href'⟩ := hcancel hu2 (hI.of_sameCore sc2) rfl
        exact ⟨[], by simpa using hI', Or.inl href'⟩
      · simp only [↓reduceIte, ok_eq_ok] at hfin; subst hfin
        obtain ⟨evs, -, hI', -, -, -⟩ :=
          client_finish_sending_step aR aM cB hH kK cC (hI.of_sameCore sc_pre) w' hfs
        exact ⟨evs, hI', Or.inr trivial⟩
    | Process number =>
      dsimp only at hcmd; ok_simp hcmd
      obtain ⟨d2, s2, hp, heq⟩ := hcmd
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
      unfold rules.Http1.process at hp
      rw [hI.is_client] at hp; simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      obtain ⟨hI', href'⟩ := hcancel rfl hI rfl
      exact ⟨[], by simpa using hI', Or.inl href'⟩
    | Processed number =>
      dsimp only at hcmd; ok_simp hcmd
      obtain ⟨d2, s2, hp, heq⟩ := hcmd
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
      unfold rules.Http1.processed at hp
      rw [hI.is_client] at hp; simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      obtain ⟨hI', href'⟩ := hcancel rfl hI rfl
      exact ⟨[], by simpa using hI', Or.inl href'⟩
    | Close =>
      dsimp only at hcmd; ok_simp hcmd
      obtain ⟨d2, s2, hac, heq⟩ := hcmd
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
      unfold rules.Http1.application_close at hac
      unfold rules.Http1.may_close_locally at hac
      rw [hI.is_client] at hac; simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at hac
      ok_simp hac; obtain ⟨s_a, hab, s_hc, hhc, s_fc, hfc, rfl, rfl⟩ := hac
      simp only [↓reduceIte, ok_eq_ok] at hfin; subst hfin
      obtain ⟨sc_a, -, -, -⟩ := abandon_response_core aR aM cB hH kK cC s s_a hab
      have hI_a := hI.of_sameCore sc_a
      obtain ⟨evs, -, hI', -, -, -⟩ :=
        client_half_close_finish_raw aR aM cB hH kK cC hI_a.is_client hI_a.cfg
          hI_a.dec_server hI_a.dec_config hI_a.dec_hb hI_a.rules_inv hI_a.trace_ok
          hI_a.exch hI_a.seg_bound hI_a.meth_len hhc hfc
      exact ⟨evs, hI', Or.inr trivial⟩
  · obtain ⟨hI', href'⟩ := href s Refusal.Closed rfl hI h
    exact ⟨[], by simpa using hI', Or.inl href'⟩

end Client

end Http1EngineRuns
