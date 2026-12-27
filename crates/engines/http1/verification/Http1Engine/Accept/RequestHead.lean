import Http1DecoderRequest
import Http1Properties.ServerWitness

/-! # Decoding the fixed-length request head from the engine test -/

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1Spec Http1Spec.Ref Http1Rfc Http1Rfc.Lines
open Http1Bridge (sb)
open Http1BridgeLinesFacts (NoDec ref)

namespace Http1AcceptanceRequestHead

private def postStart : Bytes := str "POST /a HTTP/1.1"

private def postLines : List Bytes := [str "Host: h", str "Content-Length: 5"]

def postHead : Bytes :=
  postStart ++ str "\r\n" ++ postLines.flatMap (fun line => line ++ str "\r\n") ++ str "\r\n"

def postLine : RequestLine := ⟨str "POST", .origin (str "/a") none, http11⟩

def postFields : List Field := [⟨str "Host", str "h"⟩, ⟨str "Content-Length", str "5"⟩]

private def limits : Limits where
  maxTarget := 256
  maxHeader := 512
  maxMethod := 16
  maxTrailer := 256
  maxFieldLine := 256
  maxChunkExt := 0
  maxStatusLine := 282

private theorem postAccepted :
    ServerAccepts limits serverChoices postHead postStart postLines [] postLine postFields (.length 5) := by
  have complete : headOf serverChoices true postHead = .complete postStart postLines [] := by
    decide +kernel
  apply (headVerdict_accepts_iff Http1Spec.Properties.serverChoices_strict
    complete postLine postFields (.length 5)).mp
  decide +kernel

structure PostHeadReadback {HEAD LINES : Usize}
    (d d' : http1.decoder.Decoder HEAD LINES) (seg bytes : Slice U8)
    (answer : http1.decoder.Step) : Prop where
  step : http1.decoder.Decoder.step d seg = ok (answer, d')
  event : answer.event = some .RequestHead
  consumed : answer.consumed.val = 48
  kind : d'.request.kind = .Length 5#u64
  octets : http1.decoder.Decoder.octets d' seg = ok bytes
  parsed : RequestHeadReads serverChoices bytes d'.request (Array.to_slice d'.rows)
    postLine postFields (.length 5)
  fieldCount : d'.fields.val = postFields.length

/-- The initialized server accepts the complete ordinary request head in one
decoder step, leaving the body length from its Content-Length field. -/
theorem step_post_length {HEAD LINES : Usize} {config : http1.head.Config}
    {d0 d : http1.decoder.Decoder HEAD LINES}
    (server : http1.decoder.Decoder.impl.server HEAD LINES config = ok (some d0))
    (request : http1.decoder.Decoder.impl.request d0 = ok d) (headFits : HEAD.val < Usize.max)
    (targetLimit : config.limits.max_target.val = 256) (methodLimit : config.limits.max_method.val = 16)
    (headerLimit : config.limits.max_header.val = 512) (fieldLimit : config.limits.max_field_line.val = 256)
    (contentLimit : config.max_content.val = 1048576)
    (seg : Slice U8) (bytesEq : sb seg = postHead) :
    ∃ answer d' bytes, PostHeadReadback d d' seg bytes answer := by
  obtain ⟨isServer, configEq, bounds, rest⟩ := Http1DecoderRequest.server_made config d0 server
  obtain ⟨_, fits⟩ := rest
  have boundsShape := Http1BridgeLines.bounds_shape config.limits true true d0.head_bounds bounds
  have rowCapacity := Http1BridgeLines.bounds_capacity config.limits true true d0.head_bounds
    HEAD.val LINES.val fits bounds
  have boundsEq := Http1Rfc.lbOf_server config.limits d0.head_bounds limits bounds
    targetLimit methodLimit headerLimit fieldLimit
  have scanner := Http1Rfc.scanSpec_tracks true d0.head_bounds boundsShape rowCapacity
  rw [boundsEq] at scanner
  obtain ⟨atHead, serverEq, nextConfig⟩ := Http1Rfc.request_headAt scanner d0 d rfl request
  rw [isServer] at serverEq
  rw [configEq] at nextConfig
  have hereTarget : d.config.limits.max_target.val = limits.maxTarget := by
    rw [nextConfig]; exact targetLimit
  have hereMethod : d.config.limits.max_method.val = limits.maxMethod := by
    rw [nextConfig]; exact methodLimit
  have hereContent : d.config.max_content.val = serverChoices.maxContent := by
    rw [nextConfig]; exact contentLimit
  have headRoom : ∀ w n, n ≤ w.length → NoDec (srvLB limits) w n → n < HEAD.val := by
    intro w n within undecided
    have len := Http1Rfc.Lines.unsettled_le limits w n within undecided
    have capacity := fits.1
    rw [methodLimit, targetLimit, headerLimit] at capacity
    change n ≤ 16 + 256 + 512 + 14 at len
    omega
  have len : seg.val.length = 48 := by
    have readLen := congrArg List.length bytesEq
    rw [Http1Rfc.sb_length] at readLen
    exact readLen
  have nonempty : seg.val ≠ [] := by
    intro empty
    rw [empty] at len
    contradiction
  have small : seg.val.length < Usize.max := by rw [len]; scalar_tac
  have strict := Http1Spec.Properties.serverChoices_strict
  have fit32 : limits.maxMethod + limits.maxTarget + limits.maxHeader + 15 < 4294967296 := by decide
  obtain ⟨answer, d', step⟩ := Http1Rfc.step_head_total limits serverChoices strict rfl rfl scanner
    headRoom fit32 headFits d [] atHead serverEq hereTarget hereMethod hereContent seg nonempty small
  have decoded := (Http1Rfc.step_head limits serverChoices strict rfl rfl scanner headRoom fit32 d []
    atHead serverEq hereTarget hereMethod hereContent seg nonempty small headFits step).2
  simp only [List.nil_append, bytesEq] at decoded
  have ready : (ref (srvLB limits) postHead).out ≠ .more := by
    rw [Http1Rfc.accepts_done strict postAccepted]
    intro h
    cases h
  obtain ⟨_, reports, read⟩ := decoded ready
  have event := reports.mpr (Exists.intro postStart (Exists.intro postLines (Exists.intro []
    (Exists.intro postLine (Exists.intro postFields (Exists.intro (.length 5) postAccepted))))))
  obtain ⟨consumed, reads⟩ := read event
  obtain ⟨bytes, octets, parsed, fieldCount⟩ := reads _ _ _ _ _ _ postAccepted
  have consumedBytes : answer.consumed.val = 48 := by
    rw [Http1Rfc.accepts_settledAt strict postAccepted] at consumed
    exact consumed
  have kind : d'.request.kind = .Length 5#u64 := by
    have agrees := parsed.body
    generalize d'.request.kind = actualKind at agrees ⊢
    cases actualKind <;> simp only [Http1Bridge.Head.KindAgrees] at agrees
    case Length n => exact congrArg http1.head.BodyKind.Length (UScalar.eq_of_val_eq agrees)
  exact ⟨answer, d', bytes, { step, event, consumed := consumedBytes, kind, octets, parsed, fieldCount }⟩

end Http1AcceptanceRequestHead
