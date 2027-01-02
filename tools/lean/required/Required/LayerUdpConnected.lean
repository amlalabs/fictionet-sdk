import StatementPin
import UdpLayer.Top.Connected.Arrives
import UdpLayer.Top.Connected.Tells
import UdpLayer.Top.Connected.Wraps

/-! The pins of the five theorems about `ConnectedUdp`, a UDP port bound to one remote endpoint: what it receives, what it does
with a datagram and with an ICMP error from IP, what it sends, and the octets it puts in front of a datagram. For each file that
has a part of a statement: the hash of the definitions it rests on there, outside the translation of the Rust. A change to one of
them fails this file, and the new pin goes in with the commit that changes the text. -/

/--
info: RfcFormUdpReading 2222739368437463417
StackBoundary 7903875675504821744
Udp.Spec.Host.Address 7185824715462932039
Udp.Spec.Host.Arrival 16641327661299978666
Udp.Spec.Host.ReceivePort 16366197117839884828
Udp.Spec.ProtoSpec 9723383108547579617
Udp.Spec.TunnelExt 17070188785321459417
UdpLayer.Top.Connected.Made 3846568110495007368
UdpLayer.Top.Connected.Receives 7313910022327472841
UdpLayer.Top.HostAddress 12678284127571105842
WirePrelude 18155608018880453873
-/
#guard_msgs in
#statement_pin UdpLayerRfc.connected_receive_rfc

/--
info: RfcFormUdpReading 2222739368437463417
StackBoundary 7903875675504821744
Udp.Spec.Host.Address 7185824715462932039
Udp.Spec.Host.Arrival 16641327661299978666
Udp.Spec.Host.ReceivePort 16366197117839884828
Udp.Spec.ProtoSpec 9723383108547579617
Udp.Spec.TunnelExt 17070188785321459417
UdpLayer.Top.Connected.Arrives 5216923685565589337
UdpLayer.Top.Connected.Made 3846568110495007368
UdpLayer.Top.Connected.Receives 891117794751179579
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
Udp.Spec.Host.Address 8599560831090439235
Udp.Spec.Host.Icmp 9383192677030622083
Udp.Spec.Host.ReceivePort 13264285880512570977
Udp.Spec.ProtoSpec 3125887135964435707
Udp.Spec.TunnelExt 17070188785321459417
UdpLayer.Top.Connected.Carried 5116918808589081022
UdpLayer.Top.Connected.Made 3846568110495007368
UdpLayer.Top.Connected.Tells 8801886555141161145
UdpLayer.Top.HostAddress 2484448897780178333
WirePrelude 7917758524314585276
-/
#guard_msgs in
#statement_pin UdpLayerRfc.connected_icmp_rfc

/--
info: Ip.Spec.WireSpec 2996829959150394220
Udp.Spec.ProtoSpec 18282249166773016651
Udp.Spec.TunnelExt 17512423768250747231
UdpLayer.Top.Connected.Forwards 5154869611497144241
UdpLayer.Top.Connected.Made 10219585996642785960
UdpLayer.Top.Connected.Sends 5935767561138662751
UdpLayer.Top.HostAddress 15257203920938093596
WirePrelude 9000412577617542486
-/
#guard_msgs in
#statement_pin UdpLayerRfc.connected_send_rfc

/--
info: Ip.Spec.WireSpec 2996829959150394220
Udp.Spec.ProtoSpec 18282249166773016651
Udp.Spec.TunnelExt 17512423768250747231
UdpLayer.Top.Connected.Forwards 2558392834980413698
UdpLayer.Top.Connected.Made 10219585996642785960
UdpLayer.Top.Connected.Wraps 16907088744172914743
UdpLayer.Top.HostAddress 15257203920938093596
WirePrelude 9000412577617542486
-/
#guard_msgs in
#statement_pin UdpLayerRfc.connected_wrap_rfc
