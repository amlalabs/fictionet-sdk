import StatementPin
import UdpLayer.Top.Connected.Arrives
import UdpLayer.Top.Connected.Tells
import UdpLayer.Top.Connected.Wraps

/-! The pins of the five theorems about `ConnectedUdp`, a UDP port bound to one remote endpoint: what it receives, what it does
with a datagram and with an ICMP error from IP, what it sends, and the octets it puts in front of a datagram. For each file that
has a part of a statement: the hash of the definitions it rests on there, outside the translation of the Rust. A change to one of
them fails this file, and the new pin goes in with the commit that changes the text. -/

/--
info: RfcFormUdpReading 7661163397361409012
StackBoundary 16289154249694795970
Udp.Spec.HostSpec 2488107930000382524
Udp.Spec.ProtoSpec 9723383108547579617
Udp.Spec.TunnelExt 17070188785321459417
UdpLayer.Top.Connected.Made 3846568110495007368
UdpLayer.Top.Connected.Receives 9335460183674157594
UdpLayer.Top.HostAddress 12678284127571105842
WirePrelude 18155608018880453873
-/
#guard_msgs in
#statement_pin UdpLayerRfc.connected_receive_rfc

/--
info: RfcFormUdpReading 7661163397361409012
StackBoundary 7903875675504821744
Udp.Spec.HostSpec 2488107930000382524
Udp.Spec.ProtoSpec 9723383108547579617
Udp.Spec.TunnelExt 17070188785321459417
UdpLayer.Top.Connected.Arrives 11580514790337092490
UdpLayer.Top.Connected.Made 3846568110495007368
UdpLayer.Top.Connected.Receives 15783099907972557805
UdpLayer.Top.HostAddress 12678284127571105842
WirePrelude 18155608018880453873
-/
#guard_msgs in
#statement_pin UdpLayerRfc.connected_arrive_rfc

/--
info: DatagramsInterface.Effect.ErroredIpv6 11009799229331861783
RfcFormIpReading 7417044089533903182
RfcFormUdpReading 11850615337686219653
StackBoundary 10465804001240914501
Udp.Spec.HostSpec 7375471888398143809
Udp.Spec.ProtoSpec 3125887135964435707
Udp.Spec.TunnelExt 17070188785321459417
UdpLayer.Top.Connected.Carried 5116918808589081022
UdpLayer.Top.Connected.Made 3846568110495007368
UdpLayer.Top.Connected.Tells 5717402999916026934
UdpLayer.Top.HostAddress 2484448897780178333
WirePrelude 7917758524314585276
-/
#guard_msgs in
#statement_pin UdpLayerRfc.connected_icmp_rfc

/--
info: Udp.Spec.ProtoSpec 14186179689846844083
Udp.Spec.TunnelExt 17512423768250747231
UdpLayer.Top.Connected.Forwards 13971318576604637430
UdpLayer.Top.Connected.Made 10219585996642785960
UdpLayer.Top.Connected.Sends 13050731174649485331
UdpLayer.Top.HostAddress 15257203920938093596
WirePrelude 9000412577617542486
-/
#guard_msgs in
#statement_pin UdpLayerRfc.connected_send_rfc

/--
info: Udp.Spec.ProtoSpec 14186179689846844083
Udp.Spec.TunnelExt 17512423768250747231
UdpLayer.Top.Connected.Forwards 5855663996714340201
UdpLayer.Top.Connected.Made 10219585996642785960
UdpLayer.Top.Connected.Wraps 6671266106808663910
UdpLayer.Top.HostAddress 15257203920938093596
WirePrelude 9000412577617542486
-/
#guard_msgs in
#statement_pin UdpLayerRfc.connected_wrap_rfc
