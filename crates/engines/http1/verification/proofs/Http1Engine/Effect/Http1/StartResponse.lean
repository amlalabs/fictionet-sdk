module
public import Http1Engine.Effect.Http1.Active
public import Http1Engine.Effect.Http1.Send
public import Http1Engine.Effect.Http1.HalfClose
public import Http1Engine.Effect.Http1.FinishClosure
import all FictionetEngineHttp1.Groups.rules_Http1_start_response
@[expose] public section

/-! # Effect lemma for `rules.Http1.start_response` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok Ok)

namespace Http1EngineRuns

set_option autoImplicit false

section StartResponseEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Pure remaining length derived from `BodyKind` in `start_response`. -/
def startRespLeft : fictionet_proto_http1.http1.head.BodyKind → Option U64
  | .Length length => some length
  | _ => none

/-- Pure close-to-EOF flag derived from `BodyKind` in `start_response`. -/
def startRespToClose : fictionet_proto_http1.http1.head.BodyKind → Bool
  | .UntilClose => true
  | _ => false

/-- Field-wise specification of the `Sending` state built by `start_response`. -/
structure StartResponseSendingPost (number : U64) (cl : Bool)
    (kind : fictionet_proto_http1.http1.head.BodyKind) (ca : Bool) (w : Sending) : Prop where
  number_eq : w.number = number
  left_eq : w.left = startRespLeft kind
  waiting_eq : w.waiting = none
  content_allowed_eq : w.content_allowed = ca
  expects_eq : w.expects = false
  sent_eq : w.sent = false
  to_close_eq : w.close.to_close = startRespToClose kind
  closing_eq : w.close.closing = cl

/-- Exact branch relation for `rules.Http1.start_response`. -/
inductive StartResponseRun (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (number : U64) (cl : Bool) (kind : fictionet_proto_http1.http1.head.BodyKind)
    (content_allowed : Bool) (bytes : fictionet_core.byte_stream.octets.Octets B) : Prop where
  | emptyClose
      (s1 s3 s4 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (hact : rules.Http1.active aR aM cB hH kK cC s = ok s1)
      (hcl : cl = true)
      (hsend : rules.Http1.send aR aM cB hH kK cC { s1 with read := .Discard }
        (Wire.Octets bytes false) = ok s3)
      (hemp : rules.empty_body kind = ok true)
      (hhc : rules.Http1.half_close aR aM cB hH kK cC s3 = ok s4)
      (hfc : rules.Http1.finish_closure aR aM cB hH kK cC s4 false = ok s')
  | emptyKeep
      (s1 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (hact : rules.Http1.active aR aM cB hH kK cC s = ok s1)
      (hcl : cl = false)
      (hsend : rules.Http1.send aR aM cB hH kK cC s1 (Wire.Octets bytes false) = ok s')
      (hemp : rules.empty_body kind = ok true)
  | body
      (s1 s3 : Http1 B H K C HEAD LINES PENDING USER WIRE) (w : Sending)
      (hact : rules.Http1.active aR aM cB hH kK cC s = ok s1)
      (hsend : rules.Http1.send aR aM cB hH kK cC
        (if cl then { s1 with read := .Discard } else s1) (Wire.Octets bytes false) = ok s3)
      (hemp : rules.empty_body kind = ok false)
      (hw : StartResponseSendingPost number cl kind content_allowed w)
      (hs' : s' = { s3 with write := .Body w })

/-- Exact two-way effect lemma for `rules.Http1.start_response`. -/
theorem start_response_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (number : U64) (cl : Bool) (kind : fictionet_proto_http1.http1.head.BodyKind)
    (ca : Bool) (bytes : fictionet_core.byte_stream.octets.Octets B) :
    rules.Http1.start_response aR aM cB hH kK cC s number cl kind ca bytes = ok s' ↔
    StartResponseRun aR aM cB hH kK cC s s' number cl kind ca bytes := by
  constructor
  · intro h
    unfold rules.Http1.start_response at h
    ok_simp h
    obtain ⟨s1, hact, h⟩ := h
    obtain ⟨s2, hs2, h⟩ := h
    obtain ⟨s3, hsend, h⟩ := h
    obtain ⟨b, hemp, h⟩ := h
    have hs2_eq : s2 = if cl then { s1 with read := .Discard } else s1 := by
      cases cl <;> simp at hs2 ⊢ <;> exact hs2.symm
    subst hs2_eq
    cases b with
    | true =>
      simp only [↓reduceIte] at h
      cases cl with
      | true =>
        simp only [↓reduceIte] at hsend h
        ok_simp h; obtain ⟨s4, hhc, hfc⟩ := h
        exact .emptyClose s1 s3 s4 hact rfl hsend hemp hhc hfc
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at hsend h
        subst h
        exact .emptyKeep s1 hact rfl hsend hemp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases kind <;> (
        ok_simp h; obtain ⟨o, ho, h⟩ := h; subst ho
        refine .body s1 s3 _ hact hsend hemp ?_ h.symm
        exact { number_eq := rfl, left_eq := rfl, waiting_eq := rfl, content_allowed_eq := rfl
                expects_eq := rfl, sent_eq := rfl, to_close_eq := rfl, closing_eq := rfl })
  · intro h
    unfold rules.Http1.start_response
    cases h with
    | emptyClose s1 s3 s4 hact hcl hsend hemp hhc hfc =>
      subst hcl; rw [hact]; simp only [bind_ok, ↓reduceIte]
      rw [hsend]; simp only [bind_ok]; rw [hemp]; simp only [bind_ok, ↓reduceIte]
      rw [hhc]; simp only [bind_ok]; exact hfc
    | emptyKeep s1 hact hcl hsend hemp =>
      subst hcl; rw [hact]; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
      rw [hsend]; simp only [bind_ok]; rw [hemp]; simp
    | body s1 s3 w hact hsend hemp hw hs' =>
      have h1 := hw.number_eq; have h2 := hw.left_eq; have h3 := hw.waiting_eq
      have h4 := hw.content_allowed_eq; have h5 := hw.expects_eq; have h6 := hw.sent_eq
      have h7 := hw.to_close_eq; have h8 := hw.closing_eq
      cases w; cases ‹SendClose›
      simp only at h1 h2 h3 h4 h5 h6 h7 h8
      simp only [h1, h2, h3, h4, h5, h6, h7, h8] at hs'
      rw [hact]; simp only [bind_ok]
      have hs2 : (if cl = true then ok { s1 with read := Read.Discard } else ok s1) =
          ok (if cl then { s1 with read := Read.Discard } else s1) := by
        cases cl <;> rfl
      rw [hs2]; simp only [bind_ok]; rw [hsend]; simp only [bind_ok]
      rw [hemp]; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
      cases kind <;> simp [hs', startRespLeft, startRespToClose]

/-- Fields of the intermediate state `s3` inside `start_response`. -/
structure StartResponseMid (s s3 : Http1 B H K C HEAD LINES PENDING USER WIRE) (cl : Bool) : Prop where
  server : s3.server = s.server
  config : s3.config = s.config
  rules : s3.rules = s.rules
  write : s3.write = s.write
  connection : s3.connection = s.connection
  decoder : s3.decoder = s.decoder
  reading : s3.reading = s.reading
  segment : s3.segment = s.segment
  carry : s3.carry = s.carry
  below : s3.below = s.below
  exchanges : s3.exchanges = s.exchanges
  oldest : s3.oldest = s.oldest
  user : s3.user = s.user
  handoff : s3.pending_handoff = s.pending_handoff
  read_close : cl = true → s3.read = .Discard
  read_keep : cl = false → s3.read = s.read

/-- Outcome of `rules.Http1.start_response`. -/
inductive StartResponseOutcome (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (cl : Bool) : Prop where
  | closeFinish (hcl : cl = true) (s3 s4 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (mid : StartResponseMid s s3 cl)
      (hhc : rules.Http1.half_close aR aM cB hH kK cC s3 = ok s4)
      (hfc : rules.Http1.finish_closure aR aM cB hH kK cC s4 false = ok s')
  | stay (hcl : cl = false) (mid : StartResponseMid s s' cl)
  | body (s3 : Http1 B H K C HEAD LINES PENDING USER WIRE) (w : Sending)
      (mid : StartResponseMid s s3 cl)
      (w_close : w.close.closing = cl)
      (eq : s' = { s3 with write := .Body w })

private theorem start_response_mid (s s1 s3 : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (cl : Bool) (bytes : fictionet_core.byte_stream.octets.Octets B)
    (hact : rules.Http1.active aR aM cB hH kK cC s = ok s1)
    (hsend : rules.Http1.send aR aM cB hH kK cC
      (if cl then { s1 with read := .Discard } else s1) (Wire.Octets bytes false) = ok s3) :
    StartResponseMid s s3 cl := by
  obtain ⟨sc1, hu1⟩ := active_core aR aM cB hH kK cC s s1 hact
  obtain ⟨sc3, hu3⟩ := send_core aR aM cB hH kK cC _ _ s3 hsend
  cases cl
  · simp only [Bool.false_eq_true, ↓reduceIte] at sc3 hu3
    exact {
      server := sc3.server.trans sc1.server, config := sc3.config.trans sc1.config
      rules := sc3.rules.trans sc1.rules, write := sc3.write.trans sc1.write
      connection := sc3.connection.trans sc1.connection, decoder := sc3.decoder.trans sc1.decoder
      reading := sc3.reading.trans sc1.reading, segment := sc3.segment.trans sc1.segment
      carry := sc3.carry.trans sc1.carry, below := sc3.below.trans sc1.below
      exchanges := sc3.exchanges.trans sc1.exchanges, oldest := sc3.oldest.trans sc1.oldest
      user := hu3.trans hu1, handoff := sc3.handoff.trans sc1.handoff
      read_close := by simp, read_keep := fun _ => sc3.read.trans sc1.read
    }
  · simp only [↓reduceIte] at sc3 hu3
    exact {
      server := sc3.server.trans sc1.server, config := sc3.config.trans sc1.config
      rules := sc3.rules.trans sc1.rules, write := sc3.write.trans sc1.write
      connection := sc3.connection.trans sc1.connection, decoder := sc3.decoder.trans sc1.decoder
      reading := sc3.reading.trans sc1.reading, segment := sc3.segment.trans sc1.segment
      carry := sc3.carry.trans sc1.carry, below := sc3.below.trans sc1.below
      exchanges := sc3.exchanges.trans sc1.exchanges, oldest := sc3.oldest.trans sc1.oldest
      user := hu3.trans hu1, handoff := sc3.handoff.trans sc1.handoff
      read_close := fun _ => sc3.read, read_keep := by simp
    }

theorem start_response_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (number : U64) (cl : Bool) (kind : fictionet_proto_http1.http1.head.BodyKind)
    (ca : Bool) (bytes : fictionet_core.byte_stream.octets.Octets B)
    (h : rules.Http1.start_response aR aM cB hH kK cC s number cl kind ca bytes = ok s') :
    StartResponseOutcome aR aM cB hH kK cC s s' cl := by
  cases (start_response_iff aR aM cB hH kK cC s s' number cl kind ca bytes).mp h with
  | emptyClose s1 s3 s4 hact hcl hsend _ hhc hfc =>
    subst hcl
    exact .closeFinish rfl s3 s4
      (start_response_mid aR aM cB hH kK cC s s1 s3 true bytes hact hsend) hhc hfc
  | emptyKeep s1 hact hcl hsend _ =>
    subst hcl
    exact .stay rfl (start_response_mid aR aM cB hH kK cC s s1 s' false bytes hact hsend)
  | body s1 s3 w hact hsend _ hw hs' =>
    exact .body s3 w (start_response_mid aR aM cB hH kK cC s s1 s3 cl bytes hact hsend) hw.closing_eq hs'

end StartResponseEffect

end Http1EngineRuns
