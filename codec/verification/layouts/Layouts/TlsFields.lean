module

public import CodecMeaning.Command
public import FictionetProtoTls

@[expose] public section

/-! # The TLS records of numbers and spans

`layout_record` proves from each struct's field list in `layout!` (`protocols/tls/src/tls.rs`)
what its parser, `Layout::read` and emitter do: `<name>_reads`, `<name>_read_sound`
and `<name>_emits`, against `<name>Reads`, the record theorem's verdict for the
field list. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_tls CodecInputProofs Wire

namespace Layouts.Tls.Extension

layout_record extension : tls.Extension {
  «kind»: u16 be,
  «data»: bytes(u16 be),
}

end Layouts.Tls.Extension

namespace Layouts.Tls.HelloRequest

layout_record hello_request : tls.HelloRequest {
  «empty»: [u8; 0],
}

end Layouts.Tls.HelloRequest

namespace Layouts.Tls.ServerHelloDone

layout_record server_hello_done : tls.ServerHelloDone {
  «empty»: [u8; 0],
}

end Layouts.Tls.ServerHelloDone

namespace Layouts.Tls.EndOfEarlyData

layout_record end_of_early_data : tls.EndOfEarlyData {
  «empty»: [u8; 0],
}

end Layouts.Tls.EndOfEarlyData

namespace Layouts.Tls.CertificateVerify

layout_record certificate_verify : tls.CertificateVerify {
  «algorithm»: u16 be,
  «signature»: bytes(u16 be),
}

end Layouts.Tls.CertificateVerify

namespace Layouts.Tls.ClientRsaKeyExchange

layout_record client_rsa_key_exchange : tls.ClientRsaKeyExchange {
  «encrypted_premaster_secret»: bytes(u16 be),
}

end Layouts.Tls.ClientRsaKeyExchange

namespace Layouts.Tls.ClientImplicitKeyExchange

layout_record client_implicit_key_exchange : tls.ClientImplicitKeyExchange {
  «empty»: [u8; 0],
}

end Layouts.Tls.ClientImplicitKeyExchange

namespace Layouts.Tls.Finished

layout_record finished : tls.Finished {
  «verify_data»: bytes,
}

end Layouts.Tls.Finished

namespace Layouts.Tls.MessageHash

layout_record message_hash : tls.MessageHash {
  «hash»: bytes,
}

end Layouts.Tls.MessageHash

namespace Layouts.Tls.NewSessionTicket12

layout_record new_session_ticket12 : tls.NewSessionTicket12 {
  «lifetime_hint»: u32 be,
  «ticket»: bytes(u16 be),
}

end Layouts.Tls.NewSessionTicket12

namespace Layouts.Tls.EmptyExtension

layout_record empty_extension : tls.EmptyExtension {
  «empty»: [u8; 0],
}

end Layouts.Tls.EmptyExtension

namespace Layouts.Tls.SelectedCertificateType

layout_record selected_certificate_type : tls.SelectedCertificateType {
  «certificate_type»: u8,
}

end Layouts.Tls.SelectedCertificateType

namespace Layouts.Tls.SessionTicket

layout_record session_ticket : tls.SessionTicket {
  «ticket»: bytes,
}

end Layouts.Tls.SessionTicket

namespace Layouts.Tls.RetryKeyShare

layout_record retry_key_share : tls.RetryKeyShare {
  «selected_group»: u16 be,
}

end Layouts.Tls.RetryKeyShare

namespace Layouts.Tls.SelectedPsk

layout_record selected_psk : tls.SelectedPsk {
  «identity»: u16 be,
}

end Layouts.Tls.SelectedPsk

namespace Layouts.Tls.EarlyDataLimit

layout_record early_data_limit : tls.EarlyDataLimit {
  «max_early_data_size»: u32 be,
}

end Layouts.Tls.EarlyDataLimit

namespace Layouts.Tls.RenegotiationInfo

layout_record renegotiation_info : tls.RenegotiationInfo {
  «renegotiated_connection»: bytes(u8),
}

end Layouts.Tls.RenegotiationInfo

namespace Layouts.Tls.ServerPskKeyExchange

layout_record server_psk_key_exchange : tls.ServerPskKeyExchange {
  «identity_hint»: bytes(u16 be),
}

end Layouts.Tls.ServerPskKeyExchange

namespace Layouts.Tls.ClientPskKeyExchange

layout_record client_psk_key_exchange : tls.ClientPskKeyExchange {
  «identity»: bytes(u16 be),
}

end Layouts.Tls.ClientPskKeyExchange

namespace Layouts.Tls.ClientRsaPskKeyExchange

layout_record client_rsa_psk_key_exchange : tls.ClientRsaPskKeyExchange {
  «identity»: bytes(u16 be),
  «encrypted_premaster_secret»: bytes(u16 be),
}

end Layouts.Tls.ClientRsaPskKeyExchange

namespace Layouts.Tls.StatusRequestItem

layout_record status_request_item : tls.StatusRequestItem {
  «status_type»: u8,
  «request»: bytes(u16 be),
}

end Layouts.Tls.StatusRequestItem

namespace Layouts.Tls.EchConfirmation

layout_record ech_confirmation : tls.EchConfirmation {
  «confirmation»: [u8; 8],
}

end Layouts.Tls.EchConfirmation

namespace Layouts.Tls.EchConfig

layout_record ech_config : tls.EchConfig {
  «version»: u16 be,
  «contents»: bytes(u16 be),
}

end Layouts.Tls.EchConfig

namespace Layouts.Tls.SupplementalDataEntry

layout_record supplemental_data_entry : tls.SupplementalDataEntry else tls.Error (tls.Error.Shape) {
  «data_type»: u16 be,
  «data»: bytes(u16 be),
}

end Layouts.Tls.SupplementalDataEntry
