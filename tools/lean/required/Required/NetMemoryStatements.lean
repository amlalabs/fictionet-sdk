import NetProofs.Acceptance.Heap
import NetProofs.Lemmas.Calls.GrowTcp
import NetProofs.Lemmas.Calls.GrowUdp
import StatementPin

/-! The statements about the memory of the sockets: the laws that the owned and
the lent memory keep. -/

/--
info: BlockModels.Room 8429917742599781140
CoreProofs.Lemmas.RowsAgree 12440214161589046405
CoreProofs.Lemmas.RowsGrown 14043726350616982231
NetProofs.Acceptance.Heap 2920793964238458056
NetProofs.Lemmas.Calls.GrowTcp 15275590525701428806
NetProofs.Lemmas.Calls.OwnedMemory 13392426693160728081
RfcFormTcpRowPlaces 2094031828883917464
StackProofs.Acceptance.TcpTableMemory 2220178012710262498
-/
#guard_msgs in
#statement_pin NetCalls.owned_tcp_memory

/--
info: BlockModels.Room 8429917742599781140
CoreProofs.Lemmas.RowsAgree 12440214161589046405
CoreProofs.Lemmas.RowsGrown 14043726350616982231
NetProofs.Acceptance.Heap 2920793964238458056
NetProofs.Lemmas.Calls.GrowUdp 1749044341822276738
NetProofs.Lemmas.Calls.OwnedMemory 318329240741231629
StackProofs.Acceptance.UdpTableMemory 4130913823298796071
UdpLayer.Effect.QueueClear 14801564396232962753
UdpLayer.Effect.SocketClose 7739048547200408638
UdpLayer.Top.QueuesFit 1784975381235893600
UdpLayer.Top.UnboundRow 11211703112567688991
-/
#guard_msgs in
#statement_pin NetCalls.owned_udp_memory

/--
info: BlockModels.Room 8429917742599781140
NetProofs.Acceptance.Heap 1670919218647690797
-/
#guard_msgs in
#statement_pin NetAccept.noHeap_grows

/--
info: NetProofs.Acceptance.Heap 1632077466276232150
-/
#guard_msgs in
#statement_pin NetAccept.noHeap_later
