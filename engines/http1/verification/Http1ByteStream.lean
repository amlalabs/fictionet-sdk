import ByteStream.Service
import Http1ProtoSpec

/-!
HTTP uses the shared owned byte-stream service. There is no HTTP-specific
provider, grant protocol or lease namespace. Its decoder consumes ordered
octets, independently of the range boundaries (RFC 9112 2.2 and 6.3).
Normal EOF and truncation remain distinct at the decoder boundary; neither
a write completion nor disposal is a clean receive end.
-/

namespace HttpSpec.ByteStream

abbrev Command := _root_.ByteStream.Service.Command
abbrev Event := _root_.ByteStream.Service.Event
abbrev Range := _root_.ByteStream.Service.Range
abbrev ReceiveEnd := _root_.ByteStream.Service.ReceiveEnd

def connectionEnd : ReceiveEnd → Http1Spec.ConnEnd
  | .normal => .closed
  | .truncated => .closedWithError

end HttpSpec.ByteStream
