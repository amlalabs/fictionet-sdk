module

public import CodecMeaning.Command
public import FictionetProtoTls

@[expose] public section

/-! # The TLS records with rules

`layout_record` proves from each struct's field list in `layout!` (`protocols/tls/src/tls.rs`)
what its parser, `Layout::read` and emitter do: `<name>_reads`, `<name>_read_sound`
and `<name>_emits`, against `<name>Reads`, the record theorem's verdict for the
field list. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_tls CodecInputProofs Wire

namespace Layouts.Tls.RecordHeader

layout_record record_header : tls.RecordHeader else tls.Error (tls.Error.Shape) {
  «content_type»: u8 where { 20 ≤ «content_type».val ∧ «content_type».val ≤ 24, else .Value },
  «legacy_version»: u16 be,
  «length»: u16 be where { 0 ≤ «length».val ∧ «length».val ≤ 18432, else .Length } where { («length» ≠ 0#u16) ∨ («content_type» = 23#u8), else .Length },
}

end Layouts.Tls.RecordHeader

namespace Layouts.Tls.DistinguishedName

layout_record distinguished_name : tls.DistinguishedName else tls.Error (tls.Error.Shape) {
  «name»: bytes(u16 be) where { ¬ («name».«end» ≤ «name».start), else .Length },
}

end Layouts.Tls.DistinguishedName

namespace Layouts.Tls.ServerDhParameters

layout_record server_dh_parameters : tls.ServerDhParameters else tls.Error (tls.Error.Shape) {
  «prime»: bytes(u16 be) where { ¬ («prime».«end» ≤ «prime».start), else .Length },
  «generator»: bytes(u16 be) where { ¬ («generator».«end» ≤ «generator».start), else .Length },
  «public_key»: bytes(u16 be) where { ¬ («public_key».«end» ≤ «public_key».start), else .Length },
}

end Layouts.Tls.ServerDhParameters

namespace Layouts.Tls.ServerEcdhParameters

layout_record server_ecdh_parameters : tls.ServerEcdhParameters else tls.Error (tls.Error.Shape) {
  «curve_type»: u8 where { «curve_type».val = 3, else .Value },
  «named_group»: u16 be,
  «public_key»: bytes(u8) where { ¬ («public_key».«end» ≤ «public_key».start), else .Length },
}

end Layouts.Tls.ServerEcdhParameters

namespace Layouts.Tls.ClientDhKeyExchange

layout_record client_dh_key_exchange : tls.ClientDhKeyExchange else tls.Error (tls.Error.Shape) {
  «public_key»: bytes(u16 be) where { ¬ («public_key».«end» ≤ «public_key».start), else .Length },
}

end Layouts.Tls.ClientDhKeyExchange

namespace Layouts.Tls.ClientEcdhKeyExchange

layout_record client_ecdh_key_exchange : tls.ClientEcdhKeyExchange else tls.Error (tls.Error.Shape) {
  «public_key»: bytes(u8) where { ¬ («public_key».«end» ≤ «public_key».start), else .Length },
}

end Layouts.Tls.ClientEcdhKeyExchange

namespace Layouts.Tls.HostName

layout_record host_name : tls.HostName else tls.Error (tls.Error.Shape) {
  «name»: bytes(u16 be) where { ¬ («name».«end» ≤ «name».start), else .Length },
}

end Layouts.Tls.HostName

namespace Layouts.Tls.ResponderId

layout_record responder_id : tls.ResponderId else tls.Error (tls.Error.Shape) {
  «id»: bytes(u16 be) where { ¬ («id».«end» ≤ «id».start), else .Length },
}

end Layouts.Tls.ResponderId

namespace Layouts.Tls.ProtocolName

layout_record protocol_name : tls.ProtocolName else tls.Error (tls.Error.Shape) {
  «name»: bytes(u8) where { ¬ («name».«end» ≤ «name».start), else .Length },
}

end Layouts.Tls.ProtocolName

namespace Layouts.Tls.Cookie

layout_record cookie : tls.Cookie else tls.Error (tls.Error.Shape) {
  «cookie»: bytes(u16 be) where { ¬ («cookie».«end» ≤ «cookie».start), else .Length },
}

end Layouts.Tls.Cookie

namespace Layouts.Tls.KeyShare

layout_record key_share : tls.KeyShare else tls.Error (tls.Error.Shape) {
  «group»: u16 be,
  «key_exchange»: bytes(u16 be) where { ¬ («key_exchange».«end» ≤ «key_exchange».start), else .Length },
}

end Layouts.Tls.KeyShare

namespace Layouts.Tls.PskIdentity

layout_record psk_identity : tls.PskIdentity else tls.Error (tls.Error.Shape) {
  «identity»: bytes(u16 be) where { ¬ («identity».«end» ≤ «identity».start), else .Length },
  «obfuscated_ticket_age»: u32 be,
}

end Layouts.Tls.PskIdentity

namespace Layouts.Tls.OidFilter

layout_record oid_filter : tls.OidFilter else tls.Error (tls.Error.Shape) {
  «oid»: bytes(u8) where { ¬ («oid».«end» ≤ «oid».start), else .Length },
  «values»: bytes(u16 be),
}

end Layouts.Tls.OidFilter

namespace Layouts.Tls.EncodedTimestamp

layout_record encoded_timestamp : tls.EncodedTimestamp else tls.Error (tls.Error.Shape) {
  «timestamp»: bytes(u16 be) where { ¬ («timestamp».«end» ≤ «timestamp».start), else .Length },
}

end Layouts.Tls.EncodedTimestamp

namespace Layouts.Tls.RecordSizeLimit

layout_record record_size_limit : tls.RecordSizeLimit else tls.Error (tls.Error.Shape) {
  «limit»: u16 be where { 64 ≤ «limit».val ∧ «limit».val ≤ 65535, else .Value },
}

end Layouts.Tls.RecordSizeLimit

namespace Layouts.Tls.ClientDhePskKeyExchange

layout_record client_dhe_psk_key_exchange : tls.ClientDhePskKeyExchange else tls.Error (tls.Error.Shape) {
  «identity»: bytes(u16 be),
  «public_key»: bytes(u16 be) where { ¬ («public_key».«end» ≤ «public_key».start), else .Length },
}

end Layouts.Tls.ClientDhePskKeyExchange

namespace Layouts.Tls.ClientEcdhePskKeyExchange

layout_record client_ecdhe_psk_key_exchange : tls.ClientEcdhePskKeyExchange else tls.Error (tls.Error.Shape) {
  «identity»: bytes(u16 be),
  «public_key»: bytes(u8) where { ¬ («public_key».«end» ≤ «public_key».start), else .Length },
}

end Layouts.Tls.ClientEcdhePskKeyExchange

namespace Layouts.Tls.UrlAndHash

layout_record url_and_hash : tls.UrlAndHash else tls.Error (tls.Error.Shape) {
  «url»: bytes(u16 be) where { ¬ («url».«end» ≤ «url».start), else .Length },
  «padding»: u8 where { «padding».val = 1, else .Value },
  «sha1_hash»: [u8; 20],
}

end Layouts.Tls.UrlAndHash

namespace Layouts.Tls.EchOuter

layout_record ech_outer : tls.EchOuter else tls.Error (tls.Error.Shape) {
  «kdf_id»: u16 be,
  «aead_id»: u16 be,
  «config_id»: u8,
  «encapsulated_key»: bytes(u16 be),
  «payload»: bytes(u16 be) where { ¬ («payload».«end» ≤ «payload».start), else .Length },
}

end Layouts.Tls.EchOuter
