import NetProofs.Top.Network.Lists
import NetProofs.Top.Network.Neighbour
import NetProofs.Top.Network.Polls
import NetProofs.Top.Network.Reads
import NetProofs.Top.Network.Settings
import StatementPin

/-! The statement pins of the five parts of `NetAccept.NetworkCallsMeet` that are proved for the calls that run: for each
statement, and for each file that has a part of its text, the hash of the definitions it rests on there, outside the
translation of the Rust. A change to one of them fails this file, and the new pin goes in with the commit that changes the
text. -/

/--
info: NetProofs.Acceptance.NetworkCalls 5234996269788563148
NetProofs.Lemmas.Calls.Base 7523268086171722381
NetProofs.Top.Network.Polls 17802097923629099430
RfcFormIpCalls.Memory 17463716786569270726
RfcFormLinkCalls.Memory 15924725978413161108
StackProofs.Acceptance.PublicProfile 11222527093072857872
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Effect.QueueClear 14801564396232962753
UdpLayer.Effect.SocketClose 7739048547200408638
UdpLayer.Top.AddressList 16667402201526275333
UdpLayer.Top.QueuesFit 4254697381034557465
UdpLayer.Top.RowsGrown 7328117802245379085
UdpLayer.Top.UnboundRow 6615629708180424332
-/
#guard_msgs in
#statement_pin NetAccept.polls_meet

/--
info: IpLayer.Top.Form.Groups 9901156842022879865
NetProofs.Acceptance.NetworkCalls 3673048092398527846
NetProofs.Acceptance.OpenCalls 9532791145606177493
NetProofs.Acceptance.RoutesPut 2134919566853542963
NetProofs.Lemmas.Calls.Base 15489351911921443602
NetProofs.Lemmas.Calls.GivenList 18415059541785708095
NetProofs.Lemmas.Calls.ShownList 15460975827623448812
NetProofs.Top.Network.Lists 7362195821713102049
RfcFormIpCalls.Memory 2163122802196651065
RfcFormLinkCalls.Memory 8784612730153465676
RfcFormLinkReading 603344019658529579
StackProofs.Acceptance.ProgramCall 3485926724783216369
StackProofs.Acceptance.PublicCall 2576366842078178982
StackProofs.Acceptance.PublicNetStart 9709367001373574445
StackProofs.Acceptance.PublicProfile 8918165243460653284
StackProofs.Acceptance.Wire 11769802194253384197
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StackProofs.Top.Glue.PollReturnsSyncSockets 106279342037775984
StorageLaws 3095842273577075836
TcpLayer.Lemmas.Start.KeyedStart 2046341432426154876
TcpLayer.Top.CookieTags 10362953974727193032
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Effect.QueueClear 14801564396232962753
UdpLayer.Effect.SocketClose 7739048547200408638
UdpLayer.Lemmas.QueueChecked 11492030744355981076
UdpLayer.Lemmas.QueueEntries 12213298872090662736
UdpLayer.Lemmas.Ring 1445248724190481302
UdpLayer.Top.AddressList 16667402201526275333
UdpLayer.Top.QueuesFit 4254697381034557465
UdpLayer.Top.RowsGrown 7328117802245379085
UdpLayer.Top.UnboundRow 6615629708180424332
-/
#guard_msgs in
#statement_pin NetAccept.lists_meet

/--
info: NetProofs.Acceptance.NetworkCalls 5198725514183197068
NetProofs.Lemmas.Calls.Base 7523268086171722381
NetProofs.Top.Network.Settings 15582749459617117446
RfcFormIpCalls.Memory 17463716786569270726
RfcFormLinkCalls.Memory 15924725978413161108
StackProofs.Acceptance.PublicProfile 11222527093072857872
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Effect.QueueClear 14801564396232962753
UdpLayer.Effect.SocketClose 7739048547200408638
UdpLayer.Top.AddressList 16667402201526275333
UdpLayer.Top.QueuesFit 4254697381034557465
UdpLayer.Top.RowsGrown 7328117802245379085
UdpLayer.Top.UnboundRow 6615629708180424332
-/
#guard_msgs in
#statement_pin NetAccept.settings_meet

/--
info: NetProofs.Acceptance.NetworkCalls 17051668491316778228
NetProofs.Lemmas.Calls.Base 7523268086171722381
NetProofs.Top.Network.Reads 121257630367176737
RfcFormIpCalls.Memory 17463716786569270726
RfcFormLinkCalls.Memory 15924725978413161108
StackProofs.Acceptance.PublicProfile 6455371146328238256
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Effect.QueueClear 14801564396232962753
UdpLayer.Effect.SocketClose 7739048547200408638
UdpLayer.Top.AddressList 16667402201526275333
UdpLayer.Top.QueuesFit 4254697381034557465
UdpLayer.Top.RowsGrown 7328117802245379085
UdpLayer.Top.UnboundRow 6615629708180424332
-/
#guard_msgs in
#statement_pin NetAccept.interface_reads_meet

/--
info: LinkLayer.Lemmas.Places 7739930019840351896
NetProofs.Acceptance.NetworkCalls 5135566895730168682
NetProofs.Acceptance.OpenCalls 9532791145606177493
NetProofs.Lemmas.Calls.Base 15489351911921443602
NetProofs.Top.Network.Neighbour 13775504507186387562
RfcFormIpCalls.Memory 2163122802196651065
RfcFormLinkCalls.Memory 8784612730153465676
RfcFormLinkReading 603344019658529579
StackProofs.Acceptance.PublicCall 11063458684991085011
StackProofs.Acceptance.PublicNetStart 9709367001373574445
StackProofs.Acceptance.PublicProfile 8918165243460653284
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Lemmas.Start.KeyedStart 2046341432426154876
TcpLayer.Top.CookieTags 10362953974727193032
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Effect.QueueClear 14801564396232962753
UdpLayer.Effect.SocketClose 7739048547200408638
UdpLayer.Top.AddressList 16667402201526275333
UdpLayer.Top.QueuesFit 4254697381034557465
UdpLayer.Top.RowsGrown 7328117802245379085
UdpLayer.Top.UnboundRow 6615629708180424332
-/
#guard_msgs in
#statement_pin NetAccept.neighbour_meets_its_use
