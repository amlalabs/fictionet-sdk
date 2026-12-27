import SshProofs.Effect.Messages.Read

/-! # The transport messages against the RFC spec

`ssh.Message.parse` (the transport messages of RFC 4253,
`crates/protocols/ssh/src/ssh.rs`) against `decodeMsg` and `RecvAllowed` of the RFC
spec (`rfc/ssh`): a payload it reads is one message that takes the whole
payload, which `RecvAllowed` lets a receiver accept as what `decodeMsg`
reads, and when it refuses a payload of at most 32768 bytes, every reading
of that payload is one `RecvAllowed` lets a receiver refuse. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace SshRfcMessages

open Ssh Ssh.WireProps SshPacket SshCodec SshReaders SshMessages SshDecodeFacts SshNameFacts

/-- What `Message::read` gives: the message at the start of the payload. -/
def MsgPost (source : Slice U8) (r : core.result.Result (ssh.Message × Usize) ssh.Error) : Prop :=
  match r with
  | .Ok (m, n) => n.val ≤ source.length ∧
      match m with
      | .Disconnect d => ∃ c : U32, ssh.DisconnectReason.code d.reason = ok c ∧
          ∀ ctx, Ssh.decodeMsg ctx ((source.val.map (fun b => UInt8.ofBitVec b.bv)).take n.val) =
            .ok (.disconnect (UInt32.ofNat c.val) (spb source.val d.description) (spb source.val d.language))
      | .Ignore d => ∀ ctx, Ssh.decodeMsg ctx ((source.val.map (fun b => UInt8.ofBitVec b.bv)).take n.val) =
          .ok (.ignore (spb source.val d.data))
      | .Unimplemented u => ∃ c : U32, fictionet_pz.byteorder.U32.get u.sequence = ok c ∧
          ∀ ctx, Ssh.decodeMsg ctx ((source.val.map (fun b => UInt8.ofBitVec b.bv)).take n.val) =
            .ok (.unimplemented (UInt32.ofNat c.val))
      | .Debug d => ∀ ctx, Ssh.decodeMsg ctx ((source.val.map (fun b => UInt8.ofBitVec b.bv)).take n.val) =
          .ok (.debug (UInt8.ofBitVec d.always_display.value.bv != 0) (spb source.val d.message) (spb source.val d.language))
      | .ServiceRequest s => ∀ ctx, Ssh.decodeMsg ctx ((source.val.map (fun b => UInt8.ofBitVec b.bv)).take n.val) =
          .ok (.serviceRequest (spb source.val s.name))
      | .ServiceAccept s => ∀ ctx, Ssh.decodeMsg ctx ((source.val.map (fun b => UInt8.ofBitVec b.bv)).take n.val) =
          .ok (.serviceAccept (spb source.val s.name))
      | .KexInit k => ∀ ctx, Ssh.decodeMsg ctx ((source.val.map (fun b => UInt8.ofBitVec b.bv)).take n.val) =
          .ok (.kexinit {
            cookie := k.cookie.val.map (fun b => UInt8.ofBitVec b.bv)
            kexAlgs := (Ssh.splitNameList (spb source.val k.kex_algorithms)).getD []
            hostKeyAlgs := (Ssh.splitNameList (spb source.val k.server_host_key_algorithms)).getD []
            encC2S := (Ssh.splitNameList (spb source.val k.encryption_client_to_server)).getD []
            encS2C := (Ssh.splitNameList (spb source.val k.encryption_server_to_client)).getD []
            macC2S := (Ssh.splitNameList (spb source.val k.mac_client_to_server)).getD []
            macS2C := (Ssh.splitNameList (spb source.val k.mac_server_to_client)).getD []
            compC2S := (Ssh.splitNameList (spb source.val k.compression_client_to_server)).getD []
            compS2C := (Ssh.splitNameList (spb source.val k.compression_server_to_client)).getD []
            langC2S := (Ssh.splitNameList (spb source.val k.languages_client_to_server)).getD []
            langS2C := (Ssh.splitNameList (spb source.val k.languages_server_to_client)).getD []
            firstKexFollows := UInt8.ofBitVec k.first_kex_packet_follows.value.bv != 0
            reserved := UInt32.ofNat k.reserved.val
          })
      | .NewKeys => ∀ ctx, Ssh.decodeMsg ctx ((source.val.map (fun b => UInt8.ofBitVec b.bv)).take n.val) = .ok .newkeys
      | .Other num u => num.val ∉ [1, 2, 3, 4, 5, 6, 20, 21] ∧ n.val = source.length ∧
          u.data.start.val = 1 ∧ u.data.end.val = source.length ∧
          ∀ ctx, Ssh.decodeMsg ctx (source.val.map (fun b => UInt8.ofBitVec b.bv)) =
            (Ssh.pBody ctx (UInt8.ofBitVec num.bv)).run' ((source.val.map (fun b => UInt8.ofBitVec b.bv)).drop 1)
  | .Err _ => source.length ≤ 32768 → ∀ ctx,
      (∃ e, Ssh.RecvAllowed ctx (source.val.map (fun b => UInt8.ofBitVec b.bv)) (.reject e)) ∨
      (∃ M, Ssh.RecvAllowed ctx (source.val.map (fun b => UInt8.ofBitVec b.bv)) (.rejectContent M))

/-- `Message::parse` against the RFC spec: a transport message it reads takes the
whole payload, and in every context `RecvAllowed` lets a receiver accept the payload
as that message, which is what `decodeMsg` reads (RFC 4253 sections 7.1, 10, 11; RFC
4251 sections 5 and 6); any other message number is left to the layer whose number
it is, with the payload's meaning `pBody` of that number; and when it refuses a
payload of at most 32768 bytes (RFC 4253 section 6.1), every context reads it as an
error (octets after a transport message among them) or as a message that breaks a
sender rule, both refusals `RecvAllowed` allows. -/
theorem message_parse_rfc (source : Slice U8) :
    ssh.Message.parse source ⦃ r => match r with
      | .Ok (m, n) => n.val = source.length ∧
        match m with
        | .Disconnect d => ∃ c : U32, ssh.DisconnectReason.code d.reason = ok c ∧
            ∀ ctx, Ssh.RecvAllowed ctx (source.val.map (fun b => UInt8.ofBitVec b.bv)) <|
              .accept (.disconnect (UInt32.ofNat c.val) (((source.val.slice d.description.start.val d.description.end.val).map (fun b => UInt8.ofBitVec b.bv)))
                (((source.val.slice d.language.start.val d.language.end.val).map (fun b => UInt8.ofBitVec b.bv))))
        | .Ignore d => ∀ ctx, Ssh.RecvAllowed ctx (source.val.map (fun b => UInt8.ofBitVec b.bv)) <|
            .accept (.ignore (((source.val.slice d.data.start.val d.data.end.val).map (fun b => UInt8.ofBitVec b.bv))))
        | .Unimplemented u => ∃ c : U32, fictionet_pz.byteorder.U32.get u.sequence = ok c ∧
            ∀ ctx, Ssh.RecvAllowed ctx (source.val.map (fun b => UInt8.ofBitVec b.bv)) <|
              .accept (.unimplemented (UInt32.ofNat c.val))
        | .Debug d => ∀ ctx, Ssh.RecvAllowed ctx (source.val.map (fun b => UInt8.ofBitVec b.bv)) <|
            .accept (.debug (UInt8.ofBitVec d.always_display.value.bv != 0) (((source.val.slice d.message.start.val d.message.end.val).map (fun b => UInt8.ofBitVec b.bv)))
              (((source.val.slice d.language.start.val d.language.end.val).map (fun b => UInt8.ofBitVec b.bv))))
        | .ServiceRequest s => ∀ ctx, Ssh.RecvAllowed ctx (source.val.map (fun b => UInt8.ofBitVec b.bv)) <|
            .accept (.serviceRequest (((source.val.slice s.name.start.val s.name.end.val).map (fun b => UInt8.ofBitVec b.bv))))
        | .ServiceAccept s => ∀ ctx, Ssh.RecvAllowed ctx (source.val.map (fun b => UInt8.ofBitVec b.bv)) <|
            .accept (.serviceAccept (((source.val.slice s.name.start.val s.name.end.val).map (fun b => UInt8.ofBitVec b.bv))))
        | .KexInit k => ∀ ctx, Ssh.RecvAllowed ctx (source.val.map (fun b => UInt8.ofBitVec b.bv)) <|
            .accept (.kexinit {
              cookie := k.cookie.val.map (fun b => UInt8.ofBitVec b.bv)
              kexAlgs := (Ssh.splitNameList ((source.val.slice k.kex_algorithms.start.val k.kex_algorithms.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              hostKeyAlgs := (Ssh.splitNameList ((source.val.slice k.server_host_key_algorithms.start.val k.server_host_key_algorithms.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              encC2S := (Ssh.splitNameList ((source.val.slice k.encryption_client_to_server.start.val k.encryption_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              encS2C := (Ssh.splitNameList ((source.val.slice k.encryption_server_to_client.start.val k.encryption_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              macC2S := (Ssh.splitNameList ((source.val.slice k.mac_client_to_server.start.val k.mac_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              macS2C := (Ssh.splitNameList ((source.val.slice k.mac_server_to_client.start.val k.mac_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              compC2S := (Ssh.splitNameList ((source.val.slice k.compression_client_to_server.start.val k.compression_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              compS2C := (Ssh.splitNameList ((source.val.slice k.compression_server_to_client.start.val k.compression_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              langC2S := (Ssh.splitNameList ((source.val.slice k.languages_client_to_server.start.val k.languages_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              langS2C := (Ssh.splitNameList ((source.val.slice k.languages_server_to_client.start.val k.languages_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              firstKexFollows := UInt8.ofBitVec k.first_kex_packet_follows.value.bv != 0
              reserved := UInt32.ofNat k.reserved.val
            })
        | .NewKeys => ∀ ctx, Ssh.RecvAllowed ctx (source.val.map (fun b => UInt8.ofBitVec b.bv)) <| .accept .newkeys
        | .Other num u => num.val ∉ [1, 2, 3, 4, 5, 6, 20, 21] ∧ n.val = source.length ∧
            u.data.start.val = 1 ∧ u.data.end.val = source.length ∧
            ∀ ctx, Ssh.decodeMsg ctx (source.val.map (fun b => UInt8.ofBitVec b.bv)) =
              (Ssh.pBody ctx (UInt8.ofBitVec num.bv)).run' ((source.val.map (fun b => UInt8.ofBitVec b.bv)).drop 1)
      | .Err _ => source.length ≤ 32768 → ∀ ctx,
          (∃ e, Ssh.RecvAllowed ctx (source.val.map (fun b => UInt8.ofBitVec b.bv)) (.reject e)) ∨
          (∃ M, Ssh.RecvAllowed ctx (source.val.map (fun b => UInt8.ofBitVec b.bv)) (.rejectContent M)) ⦄ :=
  message_parse_spec source

/-- The mpint check against RFC 4251 section 5: `check_mpint` accepts exactly
the strings that represent an integer, minimal two's complement with zero as
the empty string, and refuses the rest with `Mpint`. -/
theorem check_mpint_rfc (data : Slice U8) :
    ssh.check_mpint data ⦃ r =>
      (r = .Ok () ↔ ∃ v, Ssh.MpintRep v (data.val.map (fun b => UInt8.ofBitVec b.bv))) ∧
      (r ≠ .Ok () → r = .Err .Mpint) ⦄ := by
  apply WP.spec_mono (check_mpint_spec data)
  intro r hr
  rw [hr]
  change ((if mpintMinimal (octs data.val) = true then core.result.Result.Ok () else .Err ssh.Error.Mpint) = .Ok () ↔
      ∃ v, MpintRep v (octs data.val)) ∧ _
  by_cases hm : mpintMinimal (octs data.val) = true
  · rw [ite_pos' hm]
    exact ⟨Iff.intro (fun _ => ⟨twosVal (octs data.val), hm, rfl⟩) (fun _ => rfl), fun h => absurd rfl h⟩
  · rw [ite_neg' hm]
    refine ⟨Iff.intro (fun h => by cases h) (fun h => ?_), fun _ => rfl⟩
    obtain ⟨v, hv, -⟩ := h
    exact absurd hv hm

end SshRfcMessages
