import SshProofs.Effect.Write.Message

/-! # The transport message writer against the RFC spec

`ssh.Message.write` (the transport messages of RFC 4253,
`crates/protocols/ssh/src/ssh.rs`) against `encodeMsg`, `Msg.SendValid` and
`MaySendIn` of the RFC spec (`rfc/ssh`): when it succeeds it wrote exactly
`encodeMsg` of the message its fields and spans give, a message every
side its role allows may send and that reads back as itself; when it
fails, that message breaks a sender rule, makes more than a payload, or
does not fit in `out`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace SshRfcWrite

open Ssh Ssh.WireProps SshPacket SshCodec SshReaders SshMessages SshWriters SshMessageWriters
open SshKexWriter SshRfcMessages

/-- What `Message::write` gives. -/
def WPost (m : ssh.Message) (input out : Slice U8) (a : Usize)
    (r : core.result.Result Usize ssh.Error) (out' : Slice U8) : Prop :=
  match r with
  | .Ok n => Frame out a n out' ∧
      match m with
      | .Disconnect d => ∃ c : U32, ssh.DisconnectReason.code d.reason = ok c ∧
          ((octs out'.val).drop a.val).take (n.val - a.val) = Ssh.encodeMsg (.disconnect (UInt32.ofNat c.val) (spb input.val d.description) (spb input.val d.language)) ∧
          Ssh.FitsU32 (spb input.val d.description) ∧ Ssh.FitsU32 (spb input.val d.language) ∧ ∀ ctx side, Ssh.MaySendIn ctx side (.disconnect (UInt32.ofNat c.val) (spb input.val d.description) (spb input.val d.language))
      | .Ignore d => ((octs out'.val).drop a.val).take (n.val - a.val) = Ssh.encodeMsg (.ignore (spb input.val d.data)) ∧ Ssh.FitsU32 (spb input.val d.data) ∧
          ∀ ctx side, Ssh.MaySendIn ctx side (.ignore (spb input.val d.data))
      | .Unimplemented u => ∃ c : U32, fictionet_pz.byteorder.U32.get u.sequence = ok c ∧
          ((octs out'.val).drop a.val).take (n.val - a.val) = Ssh.encodeMsg (.unimplemented (UInt32.ofNat c.val)) ∧ ∀ ctx side, Ssh.MaySendIn ctx side (.unimplemented (UInt32.ofNat c.val))
      | .Debug d => ((octs out'.val).drop a.val).take (n.val - a.val) = Ssh.encodeMsg (.debug (UInt8.ofBitVec d.always_display.value.bv != 0) (spb input.val d.message) (spb input.val d.language)) ∧
          Ssh.FitsU32 (spb input.val d.message) ∧ Ssh.FitsU32 (spb input.val d.language) ∧ ∀ ctx side, Ssh.MaySendIn ctx side (.debug (UInt8.ofBitVec d.always_display.value.bv != 0) (spb input.val d.message) (spb input.val d.language))
      | .ServiceRequest s => ((octs out'.val).drop a.val).take (n.val - a.val) = Ssh.encodeMsg (.serviceRequest (spb input.val s.name)) ∧ Ssh.FitsU32 (spb input.val s.name) ∧
          ∀ ctx, Ssh.MaySendIn ctx .client (.serviceRequest (spb input.val s.name))
      | .ServiceAccept s => ((octs out'.val).drop a.val).take (n.val - a.val) = Ssh.encodeMsg (.serviceAccept (spb input.val s.name)) ∧ Ssh.FitsU32 (spb input.val s.name) ∧
          ∀ ctx, Ssh.MaySendIn ctx .server (.serviceAccept (spb input.val s.name))
      | .KexInit k => ((octs out'.val).drop a.val).take (n.val - a.val) = Ssh.encodeMsg (.kexinit (specKex input k)) ∧
          ∀ ctx side, Ssh.MaySendIn ctx side (.kexinit (specKex input k))
      | .NewKeys => ((octs out'.val).drop a.val).take (n.val - a.val) = Ssh.encodeMsg .newkeys ∧ ∀ ctx side, Ssh.MaySendIn ctx side .newkeys
      | .Other num u => Ssh.Msg.SendValid (.unrecognized (UInt8.ofBitVec num.bv) (spb input.val u.data)) ∧ ((octs out'.val).drop a.val).take (n.val - a.val) = Ssh.encodeMsg (.unrecognized (UInt8.ofBitVec num.bv) (spb input.val u.data)) ∧
          ∀ ctx side, (Ssh.senderOf (.unrecognized (UInt8.ofBitVec num.bv) (spb input.val u.data)) = none ∨ Ssh.senderOf (.unrecognized (UInt8.ofBitVec num.bv) (spb input.val u.data)) = some side) → Ssh.WireProps.CtxFits ctx (.unrecognized (UInt8.ofBitVec num.bv) (spb input.val u.data)) → Ssh.MaySendIn ctx side (.unrecognized (UInt8.ofBitVec num.bv) (spb input.val u.data))
  | .Err _ =>
      match m with
      | .Disconnect d => ∀ c : U32, ssh.DisconnectReason.code d.reason = ok c →
          ¬ (SpanIn input d.description ∧ SpanIn input d.language ∧ Ssh.Msg.SendValid (.disconnect (UInt32.ofNat c.val) (spb input.val d.description) (spb input.val d.language)) ∧ (Ssh.encodeMsg (.disconnect (UInt32.ofNat c.val) (spb input.val d.description) (spb input.val d.language))).length ≤ 32768 ∧ a.val + (Ssh.encodeMsg (.disconnect (UInt32.ofNat c.val) (spb input.val d.description) (spb input.val d.language))).length ≤ out.length)
      | .Ignore d => ¬ (SpanIn input d.data ∧ (Ssh.encodeMsg (.ignore (spb input.val d.data))).length ≤ 32768 ∧ a.val + (Ssh.encodeMsg (.ignore (spb input.val d.data))).length ≤ out.length)
      | .Unimplemented u => ∀ c : U32, fictionet_pz.byteorder.U32.get u.sequence = ok c →
          ¬ (a.val + (Ssh.encodeMsg (.unimplemented (UInt32.ofNat c.val))).length ≤ out.length)
      | .Debug d => ¬ (SpanIn input d.message ∧ SpanIn input d.language ∧ Ssh.Msg.SendValid (.debug (UInt8.ofBitVec d.always_display.value.bv != 0) (spb input.val d.message) (spb input.val d.language)) ∧ (Ssh.encodeMsg (.debug (UInt8.ofBitVec d.always_display.value.bv != 0) (spb input.val d.message) (spb input.val d.language))).length ≤ 32768 ∧ a.val + (Ssh.encodeMsg (.debug (UInt8.ofBitVec d.always_display.value.bv != 0) (spb input.val d.message) (spb input.val d.language))).length ≤ out.length)
      | .ServiceRequest s => ¬ (SpanIn input s.name ∧ Ssh.Msg.SendValid (.serviceRequest (spb input.val s.name)) ∧ (Ssh.encodeMsg (.serviceRequest (spb input.val s.name))).length ≤ 32768 ∧ a.val + (Ssh.encodeMsg (.serviceRequest (spb input.val s.name))).length ≤ out.length)
      | .ServiceAccept s => ¬ (SpanIn input s.name ∧ Ssh.Msg.SendValid (.serviceAccept (spb input.val s.name)) ∧ (Ssh.encodeMsg (.serviceAccept (spb input.val s.name))).length ≤ 32768 ∧ a.val + (Ssh.encodeMsg (.serviceAccept (spb input.val s.name))).length ≤ out.length)
      | .KexInit k => ¬ (SpanIn input k.kex_algorithms ∧ SpanIn input k.server_host_key_algorithms ∧ SpanIn input k.encryption_client_to_server ∧ SpanIn input k.encryption_server_to_client ∧ SpanIn input k.mac_client_to_server ∧ SpanIn input k.mac_server_to_client ∧ SpanIn input k.compression_client_to_server ∧ SpanIn input k.compression_server_to_client ∧ SpanIn input k.languages_client_to_server ∧ SpanIn input k.languages_server_to_client ∧
          Ssh.joinWith 44 ((Ssh.splitNameList (spb input.val k.kex_algorithms)).getD []) = (spb input.val k.kex_algorithms) ∧ Ssh.joinWith 44 ((Ssh.splitNameList (spb input.val k.server_host_key_algorithms)).getD []) = (spb input.val k.server_host_key_algorithms) ∧ Ssh.joinWith 44 ((Ssh.splitNameList (spb input.val k.encryption_client_to_server)).getD []) = (spb input.val k.encryption_client_to_server) ∧ Ssh.joinWith 44 ((Ssh.splitNameList (spb input.val k.encryption_server_to_client)).getD []) = (spb input.val k.encryption_server_to_client) ∧ Ssh.joinWith 44 ((Ssh.splitNameList (spb input.val k.mac_client_to_server)).getD []) = (spb input.val k.mac_client_to_server) ∧ Ssh.joinWith 44 ((Ssh.splitNameList (spb input.val k.mac_server_to_client)).getD []) = (spb input.val k.mac_server_to_client) ∧ Ssh.joinWith 44 ((Ssh.splitNameList (spb input.val k.compression_client_to_server)).getD []) = (spb input.val k.compression_client_to_server) ∧ Ssh.joinWith 44 ((Ssh.splitNameList (spb input.val k.compression_server_to_client)).getD []) = (spb input.val k.compression_server_to_client) ∧ Ssh.joinWith 44 ((Ssh.splitNameList (spb input.val k.languages_client_to_server)).getD []) = (spb input.val k.languages_client_to_server) ∧ Ssh.joinWith 44 ((Ssh.splitNameList (spb input.val k.languages_server_to_client)).getD []) = (spb input.val k.languages_server_to_client) ∧
          Ssh.Msg.SendValid (.kexinit (specKex input k)) ∧ (Ssh.encodeMsg (.kexinit (specKex input k))).length ≤ 32768 ∧ a.val + (Ssh.encodeMsg (.kexinit (specKex input k))).length ≤ out.length)
      | .NewKeys => ¬ (a.val + (Ssh.encodeMsg .newkeys).length ≤ out.length)
      | .Other num u => ¬ (Ssh.Msg.SendValid (.unrecognized (UInt8.ofBitVec num.bv) (spb input.val u.data)) ∧ SpanIn input u.data ∧ (Ssh.encodeMsg (.unrecognized (UInt8.ofBitVec num.bv) (spb input.val u.data))).length ≤ 32768 ∧ a.val + (Ssh.encodeMsg (.unrecognized (UInt8.ofBitVec num.bv) (spb input.val u.data))).length ≤ out.length)

/-- The transport message writer against RFC 4253 and RFC 4251 sections 5
and 7: when `Message::write` succeeds, it changed only the bytes from `a` to
`n` of `out`, and those bytes are `encodeMsg` of the message its fields and
the spans of `input` give (a name-list span gives the list it splits into),
a message every side its role allows may send in every context, and that
reads back as itself. An extension message (`Other`) follows the sender
rules (`Msg.SendValid`: not 0, and no number the RFCs fix in every context),
and every side its role allows may send it in every context where its number
has no meaning of the method in progress (`CtxFits`, RFC 4251 section 7: 30
to 49 and 60 to 79 are reused by methods). When it fails, that message breaks
a sender rule, makes more than a payload of 32768 bytes (RFC 4253 section
6.1), does not fit in `out`, or has a span outside `input` or a span that
does not hold its list. -/
theorem message_write_rfc (m : ssh.Message) (input out : Slice U8) (a : Usize) :
    ssh.Message.write m input out a ⦃ r out' =>
      match r with
      | .Ok n => (a.val ≤ n.val ∧ n.val ≤ out.length ∧ out'.length = out.length ∧
        (out'.val.map (fun b => UInt8.ofBitVec b.bv)).take a.val = (out.val.map (fun b => UInt8.ofBitVec b.bv)).take a.val ∧
        (out'.val.map (fun b => UInt8.ofBitVec b.bv)).drop n.val = (out.val.map (fun b => UInt8.ofBitVec b.bv)).drop n.val) ∧
        match m with
        | .Disconnect d => ∃ c : U32, ssh.DisconnectReason.code d.reason = ok c ∧
            (((out'.val).map (fun b => UInt8.ofBitVec b.bv)).drop a.val).take (n.val - a.val) = Ssh.encodeMsg (.disconnect (UInt32.ofNat c.val) ((input.val.slice d.description.start.val d.description.end.val).map (fun b => UInt8.ofBitVec b.bv)) ((input.val.slice d.language.start.val d.language.end.val).map (fun b => UInt8.ofBitVec b.bv))) ∧
            Ssh.FitsU32 ((input.val.slice d.description.start.val d.description.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧ Ssh.FitsU32 ((input.val.slice d.language.start.val d.language.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧ ∀ ctx side, Ssh.MaySendIn ctx side (.disconnect (UInt32.ofNat c.val) ((input.val.slice d.description.start.val d.description.end.val).map (fun b => UInt8.ofBitVec b.bv)) ((input.val.slice d.language.start.val d.language.end.val).map (fun b => UInt8.ofBitVec b.bv)))
        | .Ignore d => (((out'.val).map (fun b => UInt8.ofBitVec b.bv)).drop a.val).take (n.val - a.val) = Ssh.encodeMsg (.ignore ((input.val.slice d.data.start.val d.data.end.val).map (fun b => UInt8.ofBitVec b.bv))) ∧ Ssh.FitsU32 ((input.val.slice d.data.start.val d.data.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧
            ∀ ctx side, Ssh.MaySendIn ctx side (.ignore ((input.val.slice d.data.start.val d.data.end.val).map (fun b => UInt8.ofBitVec b.bv)))
        | .Unimplemented u => ∃ c : U32, fictionet_pz.byteorder.U32.get u.sequence = ok c ∧
            (((out'.val).map (fun b => UInt8.ofBitVec b.bv)).drop a.val).take (n.val - a.val) = Ssh.encodeMsg (.unimplemented (UInt32.ofNat c.val)) ∧ ∀ ctx side, Ssh.MaySendIn ctx side (.unimplemented (UInt32.ofNat c.val))
        | .Debug d => (((out'.val).map (fun b => UInt8.ofBitVec b.bv)).drop a.val).take (n.val - a.val) = Ssh.encodeMsg (.debug (UInt8.ofBitVec d.always_display.value.bv != 0) ((input.val.slice d.message.start.val d.message.end.val).map (fun b => UInt8.ofBitVec b.bv)) ((input.val.slice d.language.start.val d.language.end.val).map (fun b => UInt8.ofBitVec b.bv))) ∧
            Ssh.FitsU32 ((input.val.slice d.message.start.val d.message.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧ Ssh.FitsU32 ((input.val.slice d.language.start.val d.language.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧ ∀ ctx side, Ssh.MaySendIn ctx side (.debug (UInt8.ofBitVec d.always_display.value.bv != 0) ((input.val.slice d.message.start.val d.message.end.val).map (fun b => UInt8.ofBitVec b.bv)) ((input.val.slice d.language.start.val d.language.end.val).map (fun b => UInt8.ofBitVec b.bv)))
        | .ServiceRequest s => (((out'.val).map (fun b => UInt8.ofBitVec b.bv)).drop a.val).take (n.val - a.val) = Ssh.encodeMsg (.serviceRequest ((input.val.slice s.name.start.val s.name.end.val).map (fun b => UInt8.ofBitVec b.bv))) ∧ Ssh.FitsU32 ((input.val.slice s.name.start.val s.name.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧
            ∀ ctx, Ssh.MaySendIn ctx .client (.serviceRequest ((input.val.slice s.name.start.val s.name.end.val).map (fun b => UInt8.ofBitVec b.bv)))
        | .ServiceAccept s => (((out'.val).map (fun b => UInt8.ofBitVec b.bv)).drop a.val).take (n.val - a.val) = Ssh.encodeMsg (.serviceAccept ((input.val.slice s.name.start.val s.name.end.val).map (fun b => UInt8.ofBitVec b.bv))) ∧ Ssh.FitsU32 ((input.val.slice s.name.start.val s.name.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧
            ∀ ctx, Ssh.MaySendIn ctx .server (.serviceAccept ((input.val.slice s.name.start.val s.name.end.val).map (fun b => UInt8.ofBitVec b.bv)))
        | .KexInit k => (((out'.val).map (fun b => UInt8.ofBitVec b.bv)).drop a.val).take (n.val - a.val) = Ssh.encodeMsg (.kexinit {
              cookie := k.cookie.val.map (fun b => UInt8.ofBitVec b.bv)
              kexAlgs := (Ssh.splitNameList ((input.val.slice k.kex_algorithms.start.val k.kex_algorithms.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              hostKeyAlgs := (Ssh.splitNameList ((input.val.slice k.server_host_key_algorithms.start.val k.server_host_key_algorithms.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              encC2S := (Ssh.splitNameList ((input.val.slice k.encryption_client_to_server.start.val k.encryption_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              encS2C := (Ssh.splitNameList ((input.val.slice k.encryption_server_to_client.start.val k.encryption_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              macC2S := (Ssh.splitNameList ((input.val.slice k.mac_client_to_server.start.val k.mac_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              macS2C := (Ssh.splitNameList ((input.val.slice k.mac_server_to_client.start.val k.mac_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              compC2S := (Ssh.splitNameList ((input.val.slice k.compression_client_to_server.start.val k.compression_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              compS2C := (Ssh.splitNameList ((input.val.slice k.compression_server_to_client.start.val k.compression_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              langC2S := (Ssh.splitNameList ((input.val.slice k.languages_client_to_server.start.val k.languages_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              langS2C := (Ssh.splitNameList ((input.val.slice k.languages_server_to_client.start.val k.languages_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              firstKexFollows := UInt8.ofBitVec k.first_kex_packet_follows.value.bv != 0
              reserved := UInt32.ofNat k.reserved.val
            }) ∧ ∀ ctx side, Ssh.MaySendIn ctx side (.kexinit {
              cookie := k.cookie.val.map (fun b => UInt8.ofBitVec b.bv)
              kexAlgs := (Ssh.splitNameList ((input.val.slice k.kex_algorithms.start.val k.kex_algorithms.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              hostKeyAlgs := (Ssh.splitNameList ((input.val.slice k.server_host_key_algorithms.start.val k.server_host_key_algorithms.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              encC2S := (Ssh.splitNameList ((input.val.slice k.encryption_client_to_server.start.val k.encryption_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              encS2C := (Ssh.splitNameList ((input.val.slice k.encryption_server_to_client.start.val k.encryption_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              macC2S := (Ssh.splitNameList ((input.val.slice k.mac_client_to_server.start.val k.mac_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              macS2C := (Ssh.splitNameList ((input.val.slice k.mac_server_to_client.start.val k.mac_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              compC2S := (Ssh.splitNameList ((input.val.slice k.compression_client_to_server.start.val k.compression_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              compS2C := (Ssh.splitNameList ((input.val.slice k.compression_server_to_client.start.val k.compression_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              langC2S := (Ssh.splitNameList ((input.val.slice k.languages_client_to_server.start.val k.languages_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              langS2C := (Ssh.splitNameList ((input.val.slice k.languages_server_to_client.start.val k.languages_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              firstKexFollows := UInt8.ofBitVec k.first_kex_packet_follows.value.bv != 0
              reserved := UInt32.ofNat k.reserved.val
            })
        | .NewKeys => (((out'.val).map (fun b => UInt8.ofBitVec b.bv)).drop a.val).take (n.val - a.val) = Ssh.encodeMsg .newkeys ∧ ∀ ctx side, Ssh.MaySendIn ctx side .newkeys
        | .Other num u => Ssh.Msg.SendValid (.unrecognized (UInt8.ofBitVec num.bv) ((input.val.slice u.data.start.val u.data.end.val).map (fun b => UInt8.ofBitVec b.bv))) ∧ (((out'.val).map (fun b => UInt8.ofBitVec b.bv)).drop a.val).take (n.val - a.val) = Ssh.encodeMsg (.unrecognized (UInt8.ofBitVec num.bv) ((input.val.slice u.data.start.val u.data.end.val).map (fun b => UInt8.ofBitVec b.bv))) ∧
            ∀ ctx side, (Ssh.senderOf (.unrecognized (UInt8.ofBitVec num.bv) ((input.val.slice u.data.start.val u.data.end.val).map (fun b => UInt8.ofBitVec b.bv))) = none ∨ Ssh.senderOf (.unrecognized (UInt8.ofBitVec num.bv) ((input.val.slice u.data.start.val u.data.end.val).map (fun b => UInt8.ofBitVec b.bv))) = some side) → Ssh.WireProps.CtxFits ctx (.unrecognized (UInt8.ofBitVec num.bv) ((input.val.slice u.data.start.val u.data.end.val).map (fun b => UInt8.ofBitVec b.bv))) → Ssh.MaySendIn ctx side (.unrecognized (UInt8.ofBitVec num.bv) ((input.val.slice u.data.start.val u.data.end.val).map (fun b => UInt8.ofBitVec b.bv)))
      | .Err _ =>
        match m with
        | .Disconnect d => ∀ c : U32, ssh.DisconnectReason.code d.reason = ok c →
            ¬ ((d.description.start.val ≤ d.description.end.val ∧ d.description.end.val ≤ input.length) ∧ (d.language.start.val ≤ d.language.end.val ∧ d.language.end.val ≤ input.length) ∧ Ssh.Msg.SendValid (.disconnect (UInt32.ofNat c.val) ((input.val.slice d.description.start.val d.description.end.val).map (fun b => UInt8.ofBitVec b.bv)) ((input.val.slice d.language.start.val d.language.end.val).map (fun b => UInt8.ofBitVec b.bv))) ∧ (Ssh.encodeMsg (.disconnect (UInt32.ofNat c.val) ((input.val.slice d.description.start.val d.description.end.val).map (fun b => UInt8.ofBitVec b.bv)) ((input.val.slice d.language.start.val d.language.end.val).map (fun b => UInt8.ofBitVec b.bv)))).length ≤ 32768 ∧ a.val + (Ssh.encodeMsg (.disconnect (UInt32.ofNat c.val) ((input.val.slice d.description.start.val d.description.end.val).map (fun b => UInt8.ofBitVec b.bv)) ((input.val.slice d.language.start.val d.language.end.val).map (fun b => UInt8.ofBitVec b.bv)))).length ≤ out.length)
        | .Ignore d => ¬ ((d.data.start.val ≤ d.data.end.val ∧ d.data.end.val ≤ input.length) ∧ (Ssh.encodeMsg (.ignore ((input.val.slice d.data.start.val d.data.end.val).map (fun b => UInt8.ofBitVec b.bv)))).length ≤ 32768 ∧ a.val + (Ssh.encodeMsg (.ignore ((input.val.slice d.data.start.val d.data.end.val).map (fun b => UInt8.ofBitVec b.bv)))).length ≤ out.length)
        | .Unimplemented u => ∀ c : U32, fictionet_pz.byteorder.U32.get u.sequence = ok c →
            ¬ (a.val + (Ssh.encodeMsg (.unimplemented (UInt32.ofNat c.val))).length ≤ out.length)
        | .Debug d => ¬ ((d.message.start.val ≤ d.message.end.val ∧ d.message.end.val ≤ input.length) ∧ (d.language.start.val ≤ d.language.end.val ∧ d.language.end.val ≤ input.length) ∧ Ssh.Msg.SendValid (.debug (UInt8.ofBitVec d.always_display.value.bv != 0) ((input.val.slice d.message.start.val d.message.end.val).map (fun b => UInt8.ofBitVec b.bv)) ((input.val.slice d.language.start.val d.language.end.val).map (fun b => UInt8.ofBitVec b.bv))) ∧ (Ssh.encodeMsg (.debug (UInt8.ofBitVec d.always_display.value.bv != 0) ((input.val.slice d.message.start.val d.message.end.val).map (fun b => UInt8.ofBitVec b.bv)) ((input.val.slice d.language.start.val d.language.end.val).map (fun b => UInt8.ofBitVec b.bv)))).length ≤ 32768 ∧ a.val + (Ssh.encodeMsg (.debug (UInt8.ofBitVec d.always_display.value.bv != 0) ((input.val.slice d.message.start.val d.message.end.val).map (fun b => UInt8.ofBitVec b.bv)) ((input.val.slice d.language.start.val d.language.end.val).map (fun b => UInt8.ofBitVec b.bv)))).length ≤ out.length)
        | .ServiceRequest s => ¬ ((s.name.start.val ≤ s.name.end.val ∧ s.name.end.val ≤ input.length) ∧ Ssh.Msg.SendValid (.serviceRequest ((input.val.slice s.name.start.val s.name.end.val).map (fun b => UInt8.ofBitVec b.bv))) ∧ (Ssh.encodeMsg (.serviceRequest ((input.val.slice s.name.start.val s.name.end.val).map (fun b => UInt8.ofBitVec b.bv)))).length ≤ 32768 ∧ a.val + (Ssh.encodeMsg (.serviceRequest ((input.val.slice s.name.start.val s.name.end.val).map (fun b => UInt8.ofBitVec b.bv)))).length ≤ out.length)
        | .ServiceAccept s => ¬ ((s.name.start.val ≤ s.name.end.val ∧ s.name.end.val ≤ input.length) ∧ Ssh.Msg.SendValid (.serviceAccept ((input.val.slice s.name.start.val s.name.end.val).map (fun b => UInt8.ofBitVec b.bv))) ∧ (Ssh.encodeMsg (.serviceAccept ((input.val.slice s.name.start.val s.name.end.val).map (fun b => UInt8.ofBitVec b.bv)))).length ≤ 32768 ∧ a.val + (Ssh.encodeMsg (.serviceAccept ((input.val.slice s.name.start.val s.name.end.val).map (fun b => UInt8.ofBitVec b.bv)))).length ≤ out.length)
        | .KexInit k => ¬ ((k.kex_algorithms.start.val ≤ k.kex_algorithms.end.val ∧ k.kex_algorithms.end.val ≤ input.length) ∧ (k.server_host_key_algorithms.start.val ≤ k.server_host_key_algorithms.end.val ∧ k.server_host_key_algorithms.end.val ≤ input.length) ∧ (k.encryption_client_to_server.start.val ≤ k.encryption_client_to_server.end.val ∧ k.encryption_client_to_server.end.val ≤ input.length) ∧ (k.encryption_server_to_client.start.val ≤ k.encryption_server_to_client.end.val ∧ k.encryption_server_to_client.end.val ≤ input.length) ∧ (k.mac_client_to_server.start.val ≤ k.mac_client_to_server.end.val ∧ k.mac_client_to_server.end.val ≤ input.length) ∧ (k.mac_server_to_client.start.val ≤ k.mac_server_to_client.end.val ∧ k.mac_server_to_client.end.val ≤ input.length) ∧ (k.compression_client_to_server.start.val ≤ k.compression_client_to_server.end.val ∧ k.compression_client_to_server.end.val ≤ input.length) ∧ (k.compression_server_to_client.start.val ≤ k.compression_server_to_client.end.val ∧ k.compression_server_to_client.end.val ≤ input.length) ∧ (k.languages_client_to_server.start.val ≤ k.languages_client_to_server.end.val ∧ k.languages_client_to_server.end.val ≤ input.length) ∧ (k.languages_server_to_client.start.val ≤ k.languages_server_to_client.end.val ∧ k.languages_server_to_client.end.val ≤ input.length) ∧
            Ssh.joinWith 44 ((Ssh.splitNameList ((input.val.slice k.kex_algorithms.start.val k.kex_algorithms.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []) = ((input.val.slice k.kex_algorithms.start.val k.kex_algorithms.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧ Ssh.joinWith 44 ((Ssh.splitNameList ((input.val.slice k.server_host_key_algorithms.start.val k.server_host_key_algorithms.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []) = ((input.val.slice k.server_host_key_algorithms.start.val k.server_host_key_algorithms.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧ Ssh.joinWith 44 ((Ssh.splitNameList ((input.val.slice k.encryption_client_to_server.start.val k.encryption_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []) = ((input.val.slice k.encryption_client_to_server.start.val k.encryption_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧ Ssh.joinWith 44 ((Ssh.splitNameList ((input.val.slice k.encryption_server_to_client.start.val k.encryption_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []) = ((input.val.slice k.encryption_server_to_client.start.val k.encryption_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧ Ssh.joinWith 44 ((Ssh.splitNameList ((input.val.slice k.mac_client_to_server.start.val k.mac_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []) = ((input.val.slice k.mac_client_to_server.start.val k.mac_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧ Ssh.joinWith 44 ((Ssh.splitNameList ((input.val.slice k.mac_server_to_client.start.val k.mac_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []) = ((input.val.slice k.mac_server_to_client.start.val k.mac_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧ Ssh.joinWith 44 ((Ssh.splitNameList ((input.val.slice k.compression_client_to_server.start.val k.compression_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []) = ((input.val.slice k.compression_client_to_server.start.val k.compression_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧ Ssh.joinWith 44 ((Ssh.splitNameList ((input.val.slice k.compression_server_to_client.start.val k.compression_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []) = ((input.val.slice k.compression_server_to_client.start.val k.compression_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧ Ssh.joinWith 44 ((Ssh.splitNameList ((input.val.slice k.languages_client_to_server.start.val k.languages_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []) = ((input.val.slice k.languages_client_to_server.start.val k.languages_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧ Ssh.joinWith 44 ((Ssh.splitNameList ((input.val.slice k.languages_server_to_client.start.val k.languages_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []) = ((input.val.slice k.languages_server_to_client.start.val k.languages_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧
            Ssh.Msg.SendValid (.kexinit {
              cookie := k.cookie.val.map (fun b => UInt8.ofBitVec b.bv)
              kexAlgs := (Ssh.splitNameList ((input.val.slice k.kex_algorithms.start.val k.kex_algorithms.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              hostKeyAlgs := (Ssh.splitNameList ((input.val.slice k.server_host_key_algorithms.start.val k.server_host_key_algorithms.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              encC2S := (Ssh.splitNameList ((input.val.slice k.encryption_client_to_server.start.val k.encryption_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              encS2C := (Ssh.splitNameList ((input.val.slice k.encryption_server_to_client.start.val k.encryption_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              macC2S := (Ssh.splitNameList ((input.val.slice k.mac_client_to_server.start.val k.mac_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              macS2C := (Ssh.splitNameList ((input.val.slice k.mac_server_to_client.start.val k.mac_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              compC2S := (Ssh.splitNameList ((input.val.slice k.compression_client_to_server.start.val k.compression_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              compS2C := (Ssh.splitNameList ((input.val.slice k.compression_server_to_client.start.val k.compression_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              langC2S := (Ssh.splitNameList ((input.val.slice k.languages_client_to_server.start.val k.languages_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              langS2C := (Ssh.splitNameList ((input.val.slice k.languages_server_to_client.start.val k.languages_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              firstKexFollows := UInt8.ofBitVec k.first_kex_packet_follows.value.bv != 0
              reserved := UInt32.ofNat k.reserved.val
            }) ∧ (Ssh.encodeMsg (.kexinit {
              cookie := k.cookie.val.map (fun b => UInt8.ofBitVec b.bv)
              kexAlgs := (Ssh.splitNameList ((input.val.slice k.kex_algorithms.start.val k.kex_algorithms.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              hostKeyAlgs := (Ssh.splitNameList ((input.val.slice k.server_host_key_algorithms.start.val k.server_host_key_algorithms.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              encC2S := (Ssh.splitNameList ((input.val.slice k.encryption_client_to_server.start.val k.encryption_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              encS2C := (Ssh.splitNameList ((input.val.slice k.encryption_server_to_client.start.val k.encryption_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              macC2S := (Ssh.splitNameList ((input.val.slice k.mac_client_to_server.start.val k.mac_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              macS2C := (Ssh.splitNameList ((input.val.slice k.mac_server_to_client.start.val k.mac_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              compC2S := (Ssh.splitNameList ((input.val.slice k.compression_client_to_server.start.val k.compression_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              compS2C := (Ssh.splitNameList ((input.val.slice k.compression_server_to_client.start.val k.compression_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              langC2S := (Ssh.splitNameList ((input.val.slice k.languages_client_to_server.start.val k.languages_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              langS2C := (Ssh.splitNameList ((input.val.slice k.languages_server_to_client.start.val k.languages_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              firstKexFollows := UInt8.ofBitVec k.first_kex_packet_follows.value.bv != 0
              reserved := UInt32.ofNat k.reserved.val
            })).length ≤ 32768 ∧ a.val + (Ssh.encodeMsg (.kexinit {
              cookie := k.cookie.val.map (fun b => UInt8.ofBitVec b.bv)
              kexAlgs := (Ssh.splitNameList ((input.val.slice k.kex_algorithms.start.val k.kex_algorithms.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              hostKeyAlgs := (Ssh.splitNameList ((input.val.slice k.server_host_key_algorithms.start.val k.server_host_key_algorithms.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              encC2S := (Ssh.splitNameList ((input.val.slice k.encryption_client_to_server.start.val k.encryption_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              encS2C := (Ssh.splitNameList ((input.val.slice k.encryption_server_to_client.start.val k.encryption_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              macC2S := (Ssh.splitNameList ((input.val.slice k.mac_client_to_server.start.val k.mac_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              macS2C := (Ssh.splitNameList ((input.val.slice k.mac_server_to_client.start.val k.mac_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              compC2S := (Ssh.splitNameList ((input.val.slice k.compression_client_to_server.start.val k.compression_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              compS2C := (Ssh.splitNameList ((input.val.slice k.compression_server_to_client.start.val k.compression_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              langC2S := (Ssh.splitNameList ((input.val.slice k.languages_client_to_server.start.val k.languages_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              langS2C := (Ssh.splitNameList ((input.val.slice k.languages_server_to_client.start.val k.languages_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              firstKexFollows := UInt8.ofBitVec k.first_kex_packet_follows.value.bv != 0
              reserved := UInt32.ofNat k.reserved.val
            })).length ≤ out.length)
        | .NewKeys => ¬ (a.val + (Ssh.encodeMsg .newkeys).length ≤ out.length)
        | .Other num u => ¬ (Ssh.Msg.SendValid (.unrecognized (UInt8.ofBitVec num.bv) ((input.val.slice u.data.start.val u.data.end.val).map (fun b => UInt8.ofBitVec b.bv))) ∧ (u.data.start.val ≤ u.data.end.val ∧ u.data.end.val ≤ input.length) ∧ (Ssh.encodeMsg (.unrecognized (UInt8.ofBitVec num.bv) ((input.val.slice u.data.start.val u.data.end.val).map (fun b => UInt8.ofBitVec b.bv)))).length ≤ 32768 ∧ a.val + (Ssh.encodeMsg (.unrecognized (UInt8.ofBitVec num.bv) ((input.val.slice u.data.start.val u.data.end.val).map (fun b => UInt8.ofBitVec b.bv)))).length ≤ out.length) ⦄ := by
  apply WP.spec_mono (message_write_spec m input out a)
  rintro ⟨r, out'⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  rcases r with n | e
  · obtain ⟨hf, hrest⟩ := h
    refine ⟨?_, hrest⟩
    refine ⟨hf.ordered, hf.in_bounds, hf.len_eq, ?_⟩
    exact ⟨hf.prefix_eq, hf.suffix_eq⟩
  · cases m with
    | Disconnect d =>
      intro c hc hreq
      apply h c hc
      casesm* _ ∧ _
      exact {
        desc_in := ⟨by assumption, by assumption⟩
        lang_in := ⟨by assumption, by assumption⟩
        send_valid := by assumption
        payload_le := by assumption
        has_room := by assumption
      }
    | Debug d =>
      intro hreq
      apply h
      casesm* _ ∧ _
      exact {
        msg_in := ⟨by assumption, by assumption⟩
        lang_in := ⟨by assumption, by assumption⟩
        send_valid := by assumption
        payload_le := by assumption
        has_room := by assumption
      }
    | KexInit k =>
      intro hreq
      apply h
      casesm* _ ∧ _
      exact {
        in1 := ⟨by assumption, by assumption⟩
        in2 := ⟨by assumption, by assumption⟩
        in3 := ⟨by assumption, by assumption⟩
        in4 := ⟨by assumption, by assumption⟩
        in5 := ⟨by assumption, by assumption⟩
        in6 := ⟨by assumption, by assumption⟩
        in7 := ⟨by assumption, by assumption⟩
        in8 := ⟨by assumption, by assumption⟩
        in9 := ⟨by assumption, by assumption⟩
        in10 := ⟨by assumption, by assumption⟩
        join1 := by assumption
        join2 := by assumption
        join3 := by assumption
        join4 := by assumption
        join5 := by assumption
        join6 := by assumption
        join7 := by assumption
        join8 := by assumption
        join9 := by assumption
        join10 := by assumption
        send_valid := by assumption
        payload_le := by assumption
        has_room := by assumption
      }
    | Ignore _ | Unimplemented _ | ServiceRequest _ | ServiceAccept _ | NewKeys | Other _ _ =>
      exact h

end SshRfcWrite
