import SshProofs.Effect.Write.Auth

/-! # The user authentication message writer against the RFC spec

`ssh.authentication.Message.write` (RFC 4252 sections 5 and 5.1,
`crates/protocols/ssh/src/ssh/authentication.rs`) against `encodeMsg`,
`Msg.SendValid` and `MaySendIn` of the RFC spec (`rfc/ssh`). A failure
report and a success are written as `encodeMsg` of the message, one the
server may send; a request is written as its user name, service name and
method name strings, each of its kind, then its method's octets. When the
writer fails, the message breaks a sender rule, makes more than a payload,
does not fit in `out`, or has a span outside `input` or a name-list span
that does not hold its list. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace SshAuthWrite

open Ssh Ssh.WireProps SshPacket SshCodec SshReaders SshMessages SshWriters SshMessageWriters
open SshRfcMessages SshRfcWrite

/-- What `Message::write` gives. -/
def AuthPost (m : ssh.authentication.Message) (input out : Slice U8) (a : Usize)
    (r : core.result.Result Usize ssh.Error) (out' : Slice U8) : Prop :=
  match r with
  | .Ok n => Frame out a n out' ∧
      match m with
      | .Request q => Ssh.validUtf8 (spb input.val q.user) = true ∧ Ssh.validAlgName (spb input.val q.service) = true ∧
          Ssh.validAlgName (spb input.val q.method) = true ∧
          ((octs out'.val).drop a.val).take (n.val - a.val) = [50] ++ Ssh.encStr (spb input.val q.user) ++ Ssh.encStr (spb input.val q.service) ++ Ssh.encStr (spb input.val q.method) ++ (spb input.val q.data)
      | .Failure f => ((octs out'.val).drop a.val).take (n.val - a.val) = Ssh.encodeMsg (.userauthFailure ((Ssh.splitNameList (spb input.val f.methods)).getD []) (UInt8.ofBitVec f.partial.value.bv != 0)) ∧
          ∀ ctx, Ssh.MaySendIn ctx .server (.userauthFailure ((Ssh.splitNameList (spb input.val f.methods)).getD []) (UInt8.ofBitVec f.partial.value.bv != 0))
      | .Success => ((octs out'.val).drop a.val).take (n.val - a.val) = Ssh.encodeMsg .userauthSuccess ∧
          ∀ ctx, Ssh.MaySendIn ctx .server .userauthSuccess
  | .Err _ =>
      match m with
      | .Request q => ¬ (SpanIn input q.user ∧ SpanIn input q.service ∧ SpanIn input q.method ∧ SpanIn input q.data ∧
          Ssh.validUtf8 (spb input.val q.user) = true ∧ Ssh.validAlgName (spb input.val q.service) = true ∧ Ssh.validAlgName (spb input.val q.method) = true ∧
          13 + (spb input.val q.user).length + (spb input.val q.service).length + (spb input.val q.method).length + (spb input.val q.data).length ≤ 32768 ∧ a.val + 13 + (spb input.val q.user).length + (spb input.val q.service).length + (spb input.val q.method).length + (spb input.val q.data).length ≤ out.length)
      | .Failure f => ¬ (SpanIn input f.methods ∧ Ssh.joinWith 44 ((Ssh.splitNameList (spb input.val f.methods)).getD []) = (spb input.val f.methods) ∧
          Ssh.Msg.SendValid (.userauthFailure ((Ssh.splitNameList (spb input.val f.methods)).getD []) (UInt8.ofBitVec f.partial.value.bv != 0)) ∧ (Ssh.encodeMsg (.userauthFailure ((Ssh.splitNameList (spb input.val f.methods)).getD []) (UInt8.ofBitVec f.partial.value.bv != 0))).length ≤ 32768 ∧ a.val + (Ssh.encodeMsg (.userauthFailure ((Ssh.splitNameList (spb input.val f.methods)).getD []) (UInt8.ofBitVec f.partial.value.bv != 0))).length ≤ out.length)
      | .Success => ¬ (a.val + (Ssh.encodeMsg .userauthSuccess).length ≤ out.length)

/-- The user authentication message writer against RFC 4252 sections 4, 5
and 5.1: when `Message::write` succeeds, it changed only the bytes from `a`
to `n` of `out`; a failure report and a success are `encodeMsg` of the
message, which the server may send in every context and which reads back as
itself, so a failure report never lists "none" ("MUST NOT be listed as
supported"); a request is its user name in UTF-8, its service and method
names, then the octets of its method. When it fails, the message breaks a
sender rule, makes more than a payload of 32768 bytes, does not fit in
`out`, or has a span outside `input` or a name-list span that does not hold
its list. -/
theorem auth_write_rfc (m : ssh.authentication.Message) (input out : Slice U8) (a : Usize) :
    ssh.authentication.Message.write m input out a ⦃ r out' =>
      match r with
      | .Ok n => (a.val ≤ n.val ∧ n.val ≤ out.length ∧ out'.length = out.length ∧
        (out'.val.map (fun b => UInt8.ofBitVec b.bv)).take a.val = (out.val.map (fun b => UInt8.ofBitVec b.bv)).take a.val ∧
        (out'.val.map (fun b => UInt8.ofBitVec b.bv)).drop n.val = (out.val.map (fun b => UInt8.ofBitVec b.bv)).drop n.val) ∧
        match m with
        | .Request q => Ssh.validUtf8 ((input.val.slice q.user.start.val q.user.end.val).map (fun b => UInt8.ofBitVec b.bv)) = true ∧ Ssh.validAlgName ((input.val.slice q.service.start.val q.service.end.val).map (fun b => UInt8.ofBitVec b.bv)) = true ∧
            Ssh.validAlgName ((input.val.slice q.method.start.val q.method.end.val).map (fun b => UInt8.ofBitVec b.bv)) = true ∧
            ((out'.val.map (fun b => UInt8.ofBitVec b.bv)).drop a.val).take (n.val - a.val) = [50] ++ Ssh.encStr ((input.val.slice q.user.start.val q.user.end.val).map (fun b => UInt8.ofBitVec b.bv)) ++ Ssh.encStr ((input.val.slice q.service.start.val q.service.end.val).map (fun b => UInt8.ofBitVec b.bv)) ++ Ssh.encStr ((input.val.slice q.method.start.val q.method.end.val).map (fun b => UInt8.ofBitVec b.bv)) ++ ((input.val.slice q.data.start.val q.data.end.val).map (fun b => UInt8.ofBitVec b.bv))
        | .Failure f => ((out'.val.map (fun b => UInt8.ofBitVec b.bv)).drop a.val).take (n.val - a.val) = Ssh.encodeMsg (.userauthFailure ((Ssh.splitNameList ((input.val.slice f.methods.start.val f.methods.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []) (UInt8.ofBitVec f.partial.value.bv != 0)) ∧
            ∀ ctx, Ssh.MaySendIn ctx .server (.userauthFailure ((Ssh.splitNameList ((input.val.slice f.methods.start.val f.methods.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []) (UInt8.ofBitVec f.partial.value.bv != 0))
        | .Success => ((out'.val.map (fun b => UInt8.ofBitVec b.bv)).drop a.val).take (n.val - a.val) = Ssh.encodeMsg .userauthSuccess ∧
            ∀ ctx, Ssh.MaySendIn ctx .server .userauthSuccess
      | .Err _ =>
        match m with
        | .Request q => ¬ ((q.user.start.val ≤ q.user.end.val ∧ q.user.end.val ≤ input.length) ∧ (q.service.start.val ≤ q.service.end.val ∧ q.service.end.val ≤ input.length) ∧ (q.method.start.val ≤ q.method.end.val ∧ q.method.end.val ≤ input.length) ∧ (q.data.start.val ≤ q.data.end.val ∧ q.data.end.val ≤ input.length) ∧
            Ssh.validUtf8 ((input.val.slice q.user.start.val q.user.end.val).map (fun b => UInt8.ofBitVec b.bv)) = true ∧ Ssh.validAlgName ((input.val.slice q.service.start.val q.service.end.val).map (fun b => UInt8.ofBitVec b.bv)) = true ∧ Ssh.validAlgName ((input.val.slice q.method.start.val q.method.end.val).map (fun b => UInt8.ofBitVec b.bv)) = true ∧
            13 + ((input.val.slice q.user.start.val q.user.end.val).map (fun b => UInt8.ofBitVec b.bv)).length + ((input.val.slice q.service.start.val q.service.end.val).map (fun b => UInt8.ofBitVec b.bv)).length + ((input.val.slice q.method.start.val q.method.end.val).map (fun b => UInt8.ofBitVec b.bv)).length + ((input.val.slice q.data.start.val q.data.end.val).map (fun b => UInt8.ofBitVec b.bv)).length ≤ 32768 ∧ a.val + 13 + ((input.val.slice q.user.start.val q.user.end.val).map (fun b => UInt8.ofBitVec b.bv)).length + ((input.val.slice q.service.start.val q.service.end.val).map (fun b => UInt8.ofBitVec b.bv)).length + ((input.val.slice q.method.start.val q.method.end.val).map (fun b => UInt8.ofBitVec b.bv)).length + ((input.val.slice q.data.start.val q.data.end.val).map (fun b => UInt8.ofBitVec b.bv)).length ≤ out.length)
        | .Failure f => ¬ ((f.methods.start.val ≤ f.methods.end.val ∧ f.methods.end.val ≤ input.length) ∧ Ssh.joinWith 44 ((Ssh.splitNameList ((input.val.slice f.methods.start.val f.methods.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []) = ((input.val.slice f.methods.start.val f.methods.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧
            Ssh.Msg.SendValid (.userauthFailure ((Ssh.splitNameList ((input.val.slice f.methods.start.val f.methods.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []) (UInt8.ofBitVec f.partial.value.bv != 0)) ∧ (Ssh.encodeMsg (.userauthFailure ((Ssh.splitNameList ((input.val.slice f.methods.start.val f.methods.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []) (UInt8.ofBitVec f.partial.value.bv != 0))).length ≤ 32768 ∧ a.val + (Ssh.encodeMsg (.userauthFailure ((Ssh.splitNameList ((input.val.slice f.methods.start.val f.methods.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []) (UInt8.ofBitVec f.partial.value.bv != 0))).length ≤ out.length)
        | .Success => ¬ (a.val + (Ssh.encodeMsg .userauthSuccess).length ≤ out.length) ⦄ := by
  apply WP.spec_mono (auth_write_spec m input out a)
  rintro ⟨r, out'⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  rcases r with n | e
  · obtain ⟨hf, hrest⟩ := h
    refine ⟨?_, hrest⟩
    refine ⟨hf.ordered, hf.in_bounds, hf.len_eq, ?_⟩
    exact ⟨hf.prefix_eq, hf.suffix_eq⟩
  · cases m with
    | Request q =>
      intro hreq
      apply h
      casesm* _ ∧ _
      exact {
        user_in := ⟨by assumption, by assumption⟩
        service_in := ⟨by assumption, by assumption⟩
        method_in := ⟨by assumption, by assumption⟩
        data_in := ⟨by assumption, by assumption⟩
        user_utf8 := by assumption
        service_name := by assumption
        method_name := by assumption
        total_le := by assumption
        has_room := by assumption
      }
    | Failure f =>
      intro hreq
      apply h
      casesm* _ ∧ _
      exact {
        methods_in := ⟨by assumption, by assumption⟩
        join_eq := by assumption
        send_valid := by assumption
        payload_le := by assumption
        has_room := by assumption
      }
    | Success => exact h

end SshAuthWrite
