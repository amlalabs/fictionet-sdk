module
public import Http1Engine.Effect.Http1.Shared
import all FictionetEngineHttp1.Groups.rules_Http1_command
@[expose] public section

/-! # Effect lemma for `rules.Http1.command` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok Ok)

namespace Http1EngineRuns

set_option autoImplicit false

section CommandEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Field-wise specification of `rules.RequestLine` built by `command`. -/
structure RequestLinePost (method target : fictionet_codec.parse.Span)
    (version : fictionet_proto_http1.http1.start.Version) (line : rules.RequestLine) : Prop where
  method_eq : line.method = method
  target_eq : line.target = target
  version_eq : line.version = version

/-- Field-wise specification of `rules.ResponseMessage` built by `command`. -/
structure ResponseMessagePost (version : fictionet_proto_http1.http1.start.Version)
    (status : U16) (reason : fictionet_codec.parse.Span)
    (kind : fictionet_proto_http1.http1.head.BodyKind) (context : ResponseContext)
    (resp : rules.ResponseMessage) : Prop where
  version_eq : resp.version = version
  status_eq : resp.status = status
  reason_eq : resp.reason = reason
  kind_eq : resp.kind = kind
  context_eq : resp.context = context

/-- Exact command dispatch relation for `rules.Http1.command` on a live state. -/
inductive CommandStepRun (s s1 : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (cmd : Command B H) (done1 : Bool) : Prop where
  | request (head : H) (context : RequestContext) (method target : fictionet_codec.parse.Span)
      (version : fictionet_proto_http1.http1.start.Version) (room : B)
      (kind : fictionet_proto_http1.http1.head.BodyKind) (wait : Bool)
      (line : rules.RequestLine) (hline : RequestLinePost method target version line)
      (hcmd : cmd = .Request head context method target version room kind wait)
      (h : rules.Http1.client_request aR aM cB hH kK cC s head
        line room kind wait context = ok (done1, s1))
  | response (head : H) (context : ResponseContext)
      (version : fictionet_proto_http1.http1.start.Version) (status : U16)
      (reason : fictionet_codec.parse.Span) (room : B)
      (kind : fictionet_proto_http1.http1.head.BodyKind) (drain : Bool)
      (resp : rules.ResponseMessage)
      (hresp : ResponseMessagePost version status reason kind context resp)
      (hcmd : cmd = .Response head context version status reason room kind drain)
      (h : rules.Http1.respond aR aM cB hH kK cC s head
        resp room drain = ok (done1, s1))
  | content (bytes : fictionet_core.byte_stream.octets.Octets B)
      (hcmd : cmd = .Content bytes)
      (h : rules.Http1.send_data aR aM cB hH kK cC s bytes = ok (done1, s1))
  | finishCloseDelim (hcmd : cmd = .Finish)
      (w : Sending) (hw : s.write = .Body w) (htc : w.close.to_close = true)
      (h : rules.Http1.send_close_delimited_end aR aM cB hH kK cC s = ok (done1, s1))
  | finishBody (hcmd : cmd = .Finish)
      (hnot : ∀ w, s.write = .Body w → w.close.to_close = false)
      (h : rules.Http1.send_end aR aM cB hH kK cC s none = ok (done1, s1))
  | finishWith (trailers : H) (room : B) (hcmd : cmd = .FinishWith trailers room)
      (h : rules.Http1.send_end aR aM cB hH kK cC s (some (trailers, room)) = ok (done1, s1))
  | process (number : U64) (hcmd : cmd = .Process number)
      (h : rules.Http1.process aR aM cB hH kK cC s number = ok (done1, s1))
  | processed (number : U64) (hcmd : cmd = .Processed number)
      (h : rules.Http1.processed aR aM cB hH kK cC s number = ok (done1, s1))
  | close (hcmd : cmd = .Close)
      (h : rules.Http1.application_close aR aM cB hH kK cC s = ok (done1, s1))

/-- Exact branch relation for `rules.Http1.command`. -/
inductive CommandRun (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (cmd : Command B H) : Prop where
  | dead
      (hdead : s.connection.live = false)
      (hem : rules.Http1.emit aR aM cB hH kK cC s (Event.Refused Refusal.Closed) = ok s')
  | accepted
      (hlive : s.connection.live = true)
      (hstep : CommandStepRun aR aM cB hH kK cC s s' cmd true)
  | refused
      (hlive : s.connection.live = true)
      (s1 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (e : fictionet_proto_http1.http1.encoder.Encoder K LINES)
      (hstep : CommandStepRun aR aM cB hH kK cC s s1 cmd false)
      (hcancel : fictionet_proto_http1.http1.encoder.Encoder.cancel_pending kK s1.encoder = ok e)
      (hem : rules.Http1.emit aR aM cB hH kK cC { s1 with encoder := e }
        (Event.Refused Refusal.Invalid) = ok s')

/-- Exact two-way effect lemma for `rules.Http1.command`. -/
theorem command_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (cmd : Command B H) :
    rules.Http1.command aR aM cB hH kK cC s cmd = ok s' ↔
    CommandRun aR aM cB hH kK cC s s' cmd := by
  constructor
  · intro h
    unfold rules.Http1.command at h
    cases hlive : s.connection.live with
    | false =>
      rw [hlive] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact .dead hlive h
    | true =>
      rw [hlive] at h; simp only [↓reduceIte] at h; ok_simp h
      obtain ⟨s1, h⟩ := h
      obtain ⟨done1, hcmd, hfin⟩ := h
      have hstep : CommandStepRun aR aM cB hH kK cC s s1 cmd done1 := by
        cases cmd with
        | Request head context method target version room kind wait =>
          dsimp only at hcmd; ok_simp hcmd
          obtain ⟨d2, hcmd⟩ := hcmd; obtain ⟨s2, hcr, heq⟩ := hcmd
          simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
          exact .request head context method target version room kind wait _
            { method_eq := rfl, target_eq := rfl, version_eq := rfl } rfl hcr
        | Response head context version status reason room kind drain =>
          dsimp only at hcmd; ok_simp hcmd
          obtain ⟨d2, hcmd⟩ := hcmd; obtain ⟨s2, hresp, heq⟩ := hcmd
          simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
          exact .response head context version status reason room kind drain _
            { version_eq := rfl, status_eq := rfl, reason_eq := rfl, kind_eq := rfl, context_eq := rfl }
            rfl hresp
        | Content bytes =>
          dsimp only at hcmd; ok_simp hcmd
          obtain ⟨d2, hcmd⟩ := hcmd; obtain ⟨s2, hsd, heq⟩ := hcmd
          simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
          exact .content bytes rfl hsd
        | Finish =>
          dsimp only at hcmd
          cases hw : s.write with
          | Ready =>
            rw [hw] at hcmd; dsimp only at hcmd; ok_simp hcmd
            obtain ⟨d2, hcmd⟩ := hcmd; obtain ⟨s2, hse, heq⟩ := hcmd
            simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
            exact .finishBody rfl (fun _ hw' => by rw [hw] at hw'; cases hw') hse
          | Ended =>
            rw [hw] at hcmd; dsimp only at hcmd; ok_simp hcmd
            obtain ⟨d2, hcmd⟩ := hcmd; obtain ⟨s2, hse, heq⟩ := hcmd
            simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
            exact .finishBody rfl (fun _ hw' => by rw [hw] at hw'; cases hw') hse
          | Body w =>
            rw [hw] at hcmd; dsimp only at hcmd
            cases htc : w.close.to_close with
            | true =>
              rw [htc] at hcmd; simp only [↓reduceIte] at hcmd; ok_simp hcmd
              obtain ⟨d2, hcmd⟩ := hcmd; obtain ⟨s2, hsc, heq⟩ := hcmd
              simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
              exact .finishCloseDelim rfl w hw htc hsc
            | false =>
              rw [htc] at hcmd; simp only [Bool.false_eq_true, ↓reduceIte] at hcmd; ok_simp hcmd
              obtain ⟨d2, hcmd⟩ := hcmd; obtain ⟨s2, hse, heq⟩ := hcmd
              simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
              exact .finishBody rfl (fun w' hw' => by rw [hw] at hw'; cases hw'; exact htc) hse
        | FinishWith trailers room =>
          dsimp only at hcmd; ok_simp hcmd
          obtain ⟨d2, hcmd⟩ := hcmd; obtain ⟨s2, hse, heq⟩ := hcmd
          simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
          exact .finishWith trailers room rfl hse
        | Process number =>
          dsimp only at hcmd; ok_simp hcmd
          obtain ⟨d2, hcmd⟩ := hcmd; obtain ⟨s2, hp, heq⟩ := hcmd
          simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
          exact .process number rfl hp
        | Processed number =>
          dsimp only at hcmd; ok_simp hcmd
          obtain ⟨d2, hcmd⟩ := hcmd; obtain ⟨s2, hp, heq⟩ := hcmd
          simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
          exact .processed number rfl hp
        | Close =>
          dsimp only at hcmd; ok_simp hcmd
          obtain ⟨d2, hcmd⟩ := hcmd; obtain ⟨s2, hac, heq⟩ := hcmd
          simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
          exact .close rfl hac
      cases done1 with
      | true =>
        simp only [↓reduceIte, ok_eq_ok] at hfin; subst hfin
        exact .accepted hlive hstep
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hfin; ok_simp hfin
        obtain ⟨e, hcancel, hem⟩ := hfin
        exact .refused hlive s1 e hstep hcancel hem
  · intro h
    unfold rules.Http1.command
    cases h with
    | dead hdead hem => simp only [hdead, Bool.false_eq_true, ↓reduceIte]; exact hem
    | accepted hlive hstep =>
      simp only [hlive, ↓reduceIte]
      cases hstep with
      | request _ _ _ _ _ _ _ _ line hline hcmd hcall =>
        have h1 := hline.method_eq; have h2 := hline.target_eq; have h3 := hline.version_eq
        cases line; simp only at h1 h2 h3; subst h1 h2 h3 hcmd
        dsimp only; rw [hcall]; simp
      | response _ _ _ _ _ _ _ _ resp hresp hcmd hcall =>
        have h1 := hresp.version_eq; have h2 := hresp.status_eq; have h3 := hresp.reason_eq
        have h4 := hresp.kind_eq; have h5 := hresp.context_eq
        cases resp; simp only at h1 h2 h3 h4 h5; subst h1 h2 h3 h4 h5 hcmd
        dsimp only; rw [hcall]; simp
      | content _ hcmd hcall => subst hcmd; dsimp only; rw [hcall]; simp
      | finishCloseDelim hcmd w hw htc hcall =>
        subst hcmd; dsimp only; rw [hw]; simp only [htc, ↓reduceIte]; rw [hcall]; simp
      | finishBody hcmd hnot hcall =>
        subst hcmd; dsimp only
        cases hw : s.write with
        | Ready => rw [hcall]; simp
        | Ended => rw [hcall]; simp
        | Body w => simp only [hnot w hw, Bool.false_eq_true, ↓reduceIte]; rw [hcall]; simp
      | finishWith _ _ hcmd hcall => subst hcmd; dsimp only; rw [hcall]; simp
      | process _ hcmd hcall => subst hcmd; dsimp only; rw [hcall]; simp
      | processed _ hcmd hcall => subst hcmd; dsimp only; rw [hcall]; simp
      | close hcmd hcall => subst hcmd; dsimp only; rw [hcall]; simp
    | refused hlive s1 e hstep hcancel hem =>
      simp only [hlive, ↓reduceIte]
      cases hstep with
      | request _ _ _ _ _ _ _ _ line hline hcmd hcall =>
        have h1 := hline.method_eq; have h2 := hline.target_eq; have h3 := hline.version_eq
        cases line; simp only at h1 h2 h3; subst h1 h2 h3 hcmd
        simp [hcall, hcancel, hem]
      | response _ _ _ _ _ _ _ _ resp hresp hcmd hcall =>
        have h1 := hresp.version_eq; have h2 := hresp.status_eq; have h3 := hresp.reason_eq
        have h4 := hresp.kind_eq; have h5 := hresp.context_eq
        cases resp; simp only at h1 h2 h3 h4 h5; subst h1 h2 h3 h4 h5 hcmd
        simp [hcall, hcancel, hem]
      | content _ hcmd hcall => subst hcmd; simp [hcall, hcancel, hem]
      | finishCloseDelim hcmd w hw htc hcall => subst hcmd; simp [hw, htc, hcall, hcancel, hem]
      | finishBody hcmd hnot hcall =>
        subst hcmd
        cases hw : s.write with
        | Ready => simp [hcall, hcancel, hem]
        | Ended => simp [hcall, hcancel, hem]
        | Body w => simp [hnot w hw, hcall, hcancel, hem]
      | finishWith _ _ hcmd hcall => subst hcmd; simp [hcall, hcancel, hem]
      | process _ hcmd hcall => subst hcmd; simp [hcall, hcancel, hem]
      | processed _ hcmd hcall => subst hcmd; simp [hcall, hcancel, hem]
      | close hcmd hcall => subst hcmd; simp [hcall, hcancel, hem]

/-- Outcome of `rules.Http1.command` on a live state when a command handler returns `(done1, s1)`. -/
structure CommandRefusedTail (s s1 s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  enc_emit : ∃ e1, rules.Http1.emit aR aM cB hH kK cC { s1 with encoder := e1 }
    (Event.Refused Refusal.Invalid) = ok s'

/-- Outcome of `rules.Http1.command` dispatched by command variant. -/
inductive CommandDispatch (s s1 : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (cmd : Command B H) (done1 : Bool) : Prop where
  | request (head : H) (context : RequestContext) (method target : fictionet_codec.parse.Span)
      (version : fictionet_proto_http1.http1.start.Version) (room : B)
      (kind : fictionet_proto_http1.http1.head.BodyKind) (wait : Bool)
      (line : rules.RequestLine) (hmeth : line.method = method)
      (hcmd : cmd = .Request head context method target version room kind wait)
      (h : rules.Http1.client_request aR aM cB hH kK cC s head line room kind wait context =
        ok (done1, s1))
  | response (head : H) (context : ResponseContext)
      (version : fictionet_proto_http1.http1.start.Version) (status : U16) (reason : fictionet_codec.parse.Span)
      (room : B) (kind : fictionet_proto_http1.http1.head.BodyKind) (drain : Bool)
      (resp : rules.ResponseMessage) (hst : resp.status = status)
      (hcmd : cmd = .Response head context version status reason room kind drain)
      (h : rules.Http1.respond aR aM cB hH kK cC s head resp room drain = ok (done1, s1))
  | content (bytes : fictionet_core.byte_stream.octets.Octets B)
      (hcmd : cmd = .Content bytes)
      (h : rules.Http1.send_data aR aM cB hH kK cC s bytes = ok (done1, s1))
  | finishCloseDelim (hcmd : cmd = .Finish)
      (h : rules.Http1.send_close_delimited_end aR aM cB hH kK cC s = ok (done1, s1))
  | finishBody (hcmd : cmd = .Finish)
      (h : rules.Http1.send_end aR aM cB hH kK cC s none = ok (done1, s1))
  | finishWith (trailers : H) (room : B) (hcmd : cmd = .FinishWith trailers room)
      (h : rules.Http1.send_end aR aM cB hH kK cC s (some (trailers, room)) = ok (done1, s1))
  | process (number : U64) (hcmd : cmd = .Process number)
      (h : rules.Http1.process aR aM cB hH kK cC s number = ok (done1, s1))
  | processed (number : U64) (hcmd : cmd = .Processed number)
      (h : rules.Http1.processed aR aM cB hH kK cC s number = ok (done1, s1))
  | close (hcmd : cmd = .Close)
      (h : rules.Http1.application_close aR aM cB hH kK cC s = ok (done1, s1))

/-- Top-level outcome of `rules.Http1.command`. -/
inductive CommandOutcome (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (cmd : Command B H) : Prop where
  | dead (hem : rules.Http1.emit aR aM cB hH kK cC s (Event.Refused Refusal.Closed) = ok s')
  | live (hlive : s.connection.live = true) (done1 : Bool)
      (s1 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (disp : CommandDispatch aR aM cB hH kK cC s s1 cmd done1)
      (after : (done1 = true ∧ s' = s1) ∨
        (done1 = false ∧ CommandRefusedTail aR aM cB hH kK cC s s1 s'))

private theorem command_dispatch_of_step {s s1 : Http1 B H K C HEAD LINES PENDING USER WIRE}
    {cmd : Command B H} {d : Bool}
    (hs : CommandStepRun aR aM cB hH kK cC s s1 cmd d) :
    CommandDispatch aR aM cB hH kK cC s s1 cmd d := by
  cases hs with
  | request head context method target version room kind wait line hline hcmd h =>
    exact .request head context method target version room kind wait line hline.method_eq hcmd h
  | response head context version status reason room kind drain resp hresp hcmd h =>
    exact .response head context version status reason room kind drain resp hresp.status_eq hcmd h
  | content bytes hcmd h => exact .content bytes hcmd h
  | finishCloseDelim hcmd _ _ _ h => exact .finishCloseDelim hcmd h
  | finishBody hcmd _ h => exact .finishBody hcmd h
  | finishWith trailers room hcmd h => exact .finishWith trailers room hcmd h
  | process number hcmd h => exact .process number hcmd h
  | processed number hcmd h => exact .processed number hcmd h
  | close hcmd h => exact .close hcmd h

theorem http1_command_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (cmd : Command B H)
    (h : rules.Http1.command aR aM cB hH kK cC s cmd = ok s') :
    CommandOutcome aR aM cB hH kK cC s s' cmd := by
  cases (command_iff aR aM cB hH kK cC s s' cmd).mp h with
  | dead _ hem => exact .dead hem
  | accepted hlive hstep =>
    exact .live hlive true s' (command_dispatch_of_step aR aM cB hH kK cC hstep) (Or.inl ⟨rfl, rfl⟩)
  | refused hlive s1 e hstep _ hem =>
    exact .live hlive false s1 (command_dispatch_of_step aR aM cB hH kK cC hstep)
      (Or.inr ⟨rfl, { enc_emit := ⟨e, hem⟩ }⟩)

end CommandEffect

end Http1EngineRuns
