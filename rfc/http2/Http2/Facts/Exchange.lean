import HpackProperties
import Http2.Facts.Liveness
import Http2.Spec.Exchange

section

set_option autoImplicit false
namespace Http2.Properties.Exchange
open Http2 Http2.Properties.RunWitness Http2.Messages
open Http2.Layers (ascii)
theorem event_late (k : Nat) (hk : 8 ≤ k) : event k = .peerSaw 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 8 := ⟨k - 8, by omega⟩
  rfl

theorem received_le (q : Frame → Bool) (i : Nat) : run.received q i ≤ run.received q 8 := by
  apply sumBelow_const
  intro k hk
  show (match (event k).accepted with | some f => if q f then 1 else 0 | none => 0) = 0
  rw [event_late k hk]
  rfl

theorem received_settings : run.received Frame.owesSettingsAck 8 = 1 := by decide +kernel
theorem sent_settingsAck : run.sent Frame.isSettingsAck 8 = 1 := by decide +kernel

theorem no_pings (payload : Bytes) :
    run.received (fun f => f == .ping false payload) 8 = 0 := by
  simp only [Conn.Run.received, sumBelow, run, event, Event.accepted, fSettings, fAck, fResp,
    fBody]
  simp

/-- §6.5.3, §6.7: every owed reply is sent. -/
theorem run_repliesSent : run.RepliesSent := by
  refine ⟨fun i => ⟨8, ?_⟩, fun payload i => ⟨8, ?_⟩⟩
  · have := received_le Frame.owesSettingsAck i
    rw [received_settings] at this
    rw [sent_settingsAck]
    exact this
  · have := received_le (fun f => f == .ping false payload) i
    rw [no_pings] at this
    omega

/-- §4.3: the request's field block is complete in one HEADERS frame. -/
theorem run_noBlock (i : Nat) : (run.state i).sendBlock = none := by
  show (state i).sendBlock = none
  match i with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | 2 => decide +kernel
  | 3 => decide +kernel
  | 4 => decide +kernel
  | 5 => decide +kernel
  | 6 => decide +kernel
  | 7 => decide +kernel
  | n + 8 => show e7.sendBlock = none; decide +kernel

/-- Satisfiable: the run conforms. -/
theorem run_conforms : run.Conforms :=
  ⟨run_repliesSent, fun i h => absurd (run_noBlock i) (by rw [Option.isSome_iff_ne_none] at h; exact h)⟩

/-- The run does real work: it opens stream 1 with the request (END_STREAM),
accepts the response's HEADERS and its DATA with END_STREAM, and delivers the
stream to the application; the stream ends closed. -/
theorem run_exchange :
    (run.event 3).sentFrames = [fReq] ∧ (run.event 5).accepted = some fResp ∧
      (run.event 6).accepted = some fBody ∧ run.event 7 = .process 1 ∧
      (run.state 4).streamState 1 = .halfClosedLocal ∧
      (run.state 8).streamState 1 = .closed (.peerClosed true) false false ∧
      1 ∈ (run.state 7).applicationStreams := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## The message rules for what the frames carry -/

/-- §8.2, §8.2.2, §8.3: the request field section is one an endpoint may
generate. -/
theorem request_generated : Generated neg .request reqFields := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- §8.1.1: the request (its header section with END_STREAM) is not
malformed. -/
theorem request_wellFormed : requestMalformed neg [.fields reqFields true] = false := by
  decide +kernel

/-- The HEADERS frame the run sends carries the encoding of exactly the
request's fields. -/
theorem request_carried : fReq.fragment = some reqBlock ∧ reqInputs.map (·.field) = reqFields :=
  ⟨rfl, rfl⟩

/-- RFC 7541 §3.2: the response block decodes, in the client's decoding
context when it arrives, to ":status" 200, following the encoder's rules. -/
theorem response_block :
    Hpack.Decodes L0 true e4.decoder respBlock [⟨⟨ascii ":status", ascii "200"⟩, false⟩]
      e4.decoder := by
  rw [← Hpack.Reference.decode_iff]
  decide +kernel

/-- §8.1.1: the response the client accepts, its field section and its DATA
frame of `body.length` octets with END_STREAM, is not malformed: "Clients
MUST NOT accept a malformed response." -/
theorem response_accepted :
    ClientAccepts neg (ascii "GET") [.fields respFields false, .data body.length true] := by
  unfold ClientAccepts
  decide +kernel

/-- The parts are what the frames carry: the response HEADERS has no
END_STREAM, its DATA carries `body` with END_STREAM. -/
theorem response_carried :
    fResp.fragment = some respBlock ∧ fResp.endsBlock = true ∧ fBody = .data 1 true none body := by
  exact ⟨rfl, rfl, rfl⟩

open Http2.Layers in
/-- §3.2, §9.2, §9.2.2, Appendix A: the session carries HTTP/2 over TLS:
"h2" is negotiated, the version is at least TLS 1.2 without compression, the
client sent the server's name, the implementation supports what §9.2
requires, and the session gives no reason for INADEQUATE_SECURITY. -/
theorem tls_carries :
    TlsCarries session ∧ ClientServerName (.domain (ascii "example.com")) false session ∧
      Supports .client true support ∧ securityInadequate session = false := by
  refine ⟨?_, fun _ => rfl, ?_, by decide⟩
  · refine ⟨by unfold ClientOffer; decide +kernel, by unfold ServerSelection; decide +kernel, rfl,
      by decide, rfl⟩
  · refine ⟨rfl, fun _ => ⟨fun _ => ⟨⟨2048, by decide, by decide⟩, fun _ n h1 h2 => ?_⟩,
      fun _ => ⟨256, by decide, rfl⟩, by decide, by decide⟩⟩
    simp [support, h1, h2]

open Http2.Layers in
/-- §3.4: the client's first octets are the client magic and its preface
SETTINGS frame. -/
theorem run_preface : PrefaceOctets .client fSettings (Liveness.written run 1) :=
  ⟨[], [], rfl, by decide +kernel⟩

open Http2.Layers in
/-- §3.4: writing nothing is not a preface. -/
theorem silent_preface_fails : ¬ PrefaceOctets .client fSettings [] := by
  rintro ⟨ps, rest, -, h⟩
  have := congrArg List.length h
  simp [clientMagic] at this

theorem badRequest_malformed : requestMalformed neg [.fields badRequest true] = true := by
  decide +kernel

/-- §8.1.1: "Malformed requests or responses that are detected MUST be
treated as a stream error (Section 5.4.2) of type PROTOCOL_ERROR." A server
that sends nothing on detecting the malformed request does not report it. -/
theorem silent_server_fails : ¬ MalformedReported 1 [] := by
  rintro (⟨e, he, -⟩ | ⟨last, e, dbg, he, -⟩) <;> simp at he

/-- §8.1.1: "Clients MUST NOT accept a malformed response." A response
without ":status" cannot be accepted. -/
theorem accept_any_fails :
    ¬ ClientAccepts neg (ascii "GET") [.fields [⟨ascii "x", ascii "y"⟩] false, .data 2 true] := by
  unfold ClientAccepts
  decide +kernel

end Http2.Properties.Exchange

end
