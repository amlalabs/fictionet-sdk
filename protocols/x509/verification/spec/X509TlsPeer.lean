import X509PathSpec

/-!
The role and reference identity a TLS 1.3 endpoint validates a peer
certificate for. Kept apart from `X509TlsCertificate` so that the TLS
engine specification can name the certificate service's input without
importing the domain-name matching library.
-/

namespace X509Spec.Path.TlsCertificate

inductive Peer where
  | serverDns (reference : Bytes)
  | serverIp (reference : Bytes)
  | client
  deriving Repr

def Peer.purpose : Peer → Oid
  | .serverDns .. | .serverIp .. => oidKpServerAuth
  | .client => oidKpClientAuth

structure TrustStore where
  anchors : List TrustAnchor
  /-- Optional locally available intermediate certificate bytes. -/
  intermediates : List Bytes := []

end X509Spec.Path.TlsCertificate
