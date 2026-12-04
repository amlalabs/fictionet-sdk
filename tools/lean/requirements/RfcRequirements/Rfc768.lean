import RfcRequirements.Command
import Ip.Facts.Transport
import Sockets.Spec.Core
import TcpProtoSpec
import TcpProtoSpec.Endpoint
import Udp.Facts.HostSpec
import Udp.Facts.ProtoSpec

/-! # RFC 768

UDP: every sentence with must, shall or should (the RFC predates BCP 14).

Each row: the requirement's ID and its text, as `#rfc_document` finds them
in `rfc/texts/rfc768.txt`, then the rfc/ rules that state it, `missing`, or
`not_applicable` with the RFC's reason (see `RfcRequirements/Command.lean`).
-/

#rfc_document "RFC 768" "rfc768.txt" "lower"

#rfc_requirement "RFC 768" "s8"
  "Applications requiring ordered reliable delivery of streams of data should use the Transmission Control Protocol (TCP) [2]." => not_applicable "RFC 768 Introduction: \"Applications requiring ordered reliable delivery of streams of data should use the Transmission Control Protocol\" is advice to applications choosing a protocol, not a requirement on the UDP implementation"

#rfc_requirement "RFC 768" "s12"
  "Source Port is an optional field, when meaningful, it indicates the port of the sending process, and may be assumed to be the port to which a reply should be addressed in the absence of any other information." => stated Udp.AcceptAllowed Udp.Host.SendAllowed

#rfc_requirement "RFC 768" "s26"
  "A user interface should allow the creation of new receive ports, receive operations on the receive ports that return the data octets and an indication of source port and source address, and an operation that allows a datagram to be sent, specifying the data, source and destination ports and addresses to be sent." => stated Udp.Host.Step Udp.Host.BindAllowed Udp.Host.ReceiveAllowed Udp.Host.SendAllowed

#rfc_requirement "RFC 768" "s28"
  "The UDP module must be able to determine the source and destination internet addresses and the protocol field from the internet header." => stated FictionetSpec.Ip.Host.Recv4 FictionetSpec.Ip.Host.Recv6 Udp.Host.ArrivalAllowedIn

#rfc_requirements "RFC 768"
