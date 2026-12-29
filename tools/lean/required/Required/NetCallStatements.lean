import NetProofs.Top.Calls.Accept
import NetProofs.Top.Calls.BindUdp
import NetProofs.Top.Calls.Broadcast
import NetProofs.Top.Calls.Close
import NetProofs.Top.Calls.Connect
import NetProofs.Top.Calls.Listen
import NetProofs.Top.Calls.OpenNames
import NetProofs.Top.Calls.TcpRead
import NetProofs.Top.Calls.TcpWrite
import NetProofs.Top.Calls.UdpRead
import NetProofs.Top.Calls.UdpWrite
import StatementPin

/-! The statement pins of the calls of a network: for each statement, and for each file that has a part of its text, the hash of the
definitions it rests on there, outside the translation of the Rust. A change to one of them fails this file, and the new
pin goes in with the commit that changes the text. -/

/--
info: NetProofs.Acceptance.SocketCalls 11233424607317018664
NetProofs.Lemmas.Calls.Base 2172886670158014082
NetProofs.Top.Calls.Accept 499613116916073935
RfcFormIpCalls.Memory 17463716786569270726
RfcFormLinkCalls.Memory 15924725978413161108
StackProofs.Acceptance.PublicCall 11063458684991085011
StackProofs.Acceptance.PublicProfile 8918165243460653284
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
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
#statement_pin NetCalls.accept

/--
info: NetProofs.Lemmas.Calls.Base 7523268086171722381
NetProofs.Top.Calls.Accept 6608756812769127276
RfcFormIpCalls.Memory 17463716786569270726
RfcFormLinkCalls.Memory 15924725978413161108
StackProofs.Acceptance.PublicProfile 14016913177422065206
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
#statement_pin NetCalls.accept_listener

/--
info: NetProofs.Lemmas.Calls.Base 7523268086171722381
NetProofs.Top.Calls.Accept 1674863842557665507
RfcFormIpCalls.Memory 17463716786569270726
RfcFormLinkCalls.Memory 15924725978413161108
StackProofs.Acceptance.PublicProfile 14016913177422065206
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
#statement_pin NetCalls.accept_stream

/--
info: NetProofs.Acceptance.OpenCalls 10308898495796378383
NetProofs.Acceptance.SocketCalls 4605253988572776734
NetProofs.Lemmas.Calls.Base 11563767401130154810
NetProofs.Top.Calls.BindUdp 16152904383342874049
RfcFormIpCalls.Memory 17463716786569270726
RfcFormLinkCalls.Memory 15924725978413161108
StackProofs.Acceptance.PublicCall 11063458684991085011
StackProofs.Acceptance.PublicProfile 8918165243460653284
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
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
#statement_pin NetCalls.bind_udp_with

/--
info: NetProofs.Lemmas.Calls.Base 2172886670158014082
NetProofs.Top.Calls.Broadcast 14744091591581482969
RfcFormIpCalls.Memory 17463716786569270726
RfcFormLinkCalls.Memory 15924725978413161108
StackProofs.Acceptance.PublicCall 11063458684991085011
StackProofs.Acceptance.PublicProfile 8918165243460653284
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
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
#statement_pin NetCalls.send_broadcast

/--
info: NetProofs.Acceptance.SocketCalls 10941157057246052361
NetProofs.Lemmas.Calls.Base 2172886670158014082
NetProofs.Top.Calls.Close 1405645504016518243
RfcFormIpCalls.Memory 17463716786569270726
RfcFormLinkCalls.Memory 15924725978413161108
StackProofs.Acceptance.PublicCall 11063458684991085011
StackProofs.Acceptance.PublicProfile 8918165243460653284
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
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
#statement_pin NetCalls.close_bootstrap

/--
info: NetProofs.Lemmas.Calls.Base 1102722142411093178
NetProofs.Top.Calls.Close 8265151099451111582
RfcFormIpCalls.Memory 17463716786569270726
RfcFormLinkCalls.Memory 15924725978413161108
StackProofs.Acceptance.PublicCall 11063458684991085011
StackProofs.Acceptance.PublicProfile 8918165243460653284
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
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
#statement_pin NetCalls.close_listener_none

/--
info: NetProofs.Acceptance.SocketCalls 10941157057246052361
NetProofs.Lemmas.Calls.Base 2172886670158014082
NetProofs.Top.Calls.Close 18310345232362799186
RfcFormIpCalls.Memory 17463716786569270726
RfcFormLinkCalls.Memory 15924725978413161108
StackProofs.Acceptance.PublicCall 11063458684991085011
StackProofs.Acceptance.PublicProfile 8918165243460653284
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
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
#statement_pin NetCalls.close_listener_some

/--
info: NetProofs.Acceptance.SocketCalls 10941157057246052361
NetProofs.Lemmas.Calls.Base 2172886670158014082
NetProofs.Top.Calls.Close 1213754585549585599
RfcFormIpCalls.Memory 17463716786569270726
RfcFormLinkCalls.Memory 15924725978413161108
StackProofs.Acceptance.PublicCall 11063458684991085011
StackProofs.Acceptance.PublicProfile 8918165243460653284
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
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
#statement_pin NetCalls.close_stream

/--
info: NetProofs.Acceptance.SocketCalls 10941157057246052361
NetProofs.Lemmas.Calls.Base 2172886670158014082
NetProofs.Top.Calls.Close 13992322251232038370
RfcFormIpCalls.Memory 17463716786569270726
RfcFormLinkCalls.Memory 15924725978413161108
StackProofs.Acceptance.PublicCall 11063458684991085011
StackProofs.Acceptance.PublicProfile 8918165243460653284
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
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
#statement_pin NetCalls.close_udp

/--
info: NetProofs.Acceptance.OpenCalls 5172477616884570103
NetProofs.Acceptance.SocketCalls 17707865737602705828
NetProofs.Lemmas.Calls.Base 11563767401130154810
NetProofs.Top.Calls.Connect 5558507989294167160
RfcFormIpCalls.Memory 17463716786569270726
RfcFormLinkCalls.Memory 15924725978413161108
StackProofs.Acceptance.PublicCall 11063458684991085011
StackProofs.Acceptance.PublicProfile 8918165243460653284
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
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
#statement_pin NetCalls.connect_with

/--
info: NetProofs.Acceptance.OpenCalls 10224598874696530564
NetProofs.Acceptance.SocketCalls 163702697248179026
NetProofs.Lemmas.Calls.Base 11563767401130154810
NetProofs.Top.Calls.Listen 4375484070043169897
RfcFormIpCalls.Memory 17463716786569270726
RfcFormLinkCalls.Memory 15924725978413161108
StackProofs.Acceptance.PublicCall 11063458684991085011
StackProofs.Acceptance.PublicProfile 8918165243460653284
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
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
#statement_pin NetCalls.listen_with

/--
info: NetProofs.Acceptance.OpenCalls 8866278559829522452
NetProofs.Lemmas.Calls.Base 7523268086171722381
NetProofs.Lemmas.Calls.TcpNames 3706918751957672845
NetProofs.Top.Calls.OpenNames 10346134838801376259
RfcFormIpCalls.Memory 17463716786569270726
RfcFormLinkCalls.Memory 15924725978413161108
StackProofs.Acceptance.PublicProfile 8265968485099722076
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
#statement_pin NetCalls.connect_with_names

/--
info: NetProofs.Acceptance.OpenCalls 14556065405602107292
NetProofs.Lemmas.Calls.Base 7523268086171722381
NetProofs.Lemmas.Calls.TcpNames 3706918751957672845
NetProofs.Top.Calls.OpenNames 13143651359336097155
RfcFormIpCalls.Memory 17463716786569270726
RfcFormLinkCalls.Memory 15924725978413161108
StackProofs.Acceptance.PublicProfile 8265968485099722076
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
#statement_pin NetCalls.listen_with_names

/--
info: NetProofs.Lemmas.Calls.Base 2172886670158014082
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.Calls.TcpRead 12476589390758082718
RfcFormIpCalls.Memory 17463716786569270726
RfcFormLinkCalls.Memory 15924725978413161108
StackProofs.Acceptance.PublicCall 11063458684991085011
StackProofs.Acceptance.PublicProfile 8918165243460653284
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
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
#statement_pin NetCalls.tcp_consume

/--
info: NetProofs.Lemmas.Calls.Base 2172886670158014082
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.Calls.TcpRead 1344883105197440790
RfcFormIpCalls.Memory 17463716786569270726
RfcFormLinkCalls.Memory 15924725978413161108
StackProofs.Acceptance.PublicCall 11063458684991085011
StackProofs.Acceptance.PublicProfile 8918165243460653284
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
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
#statement_pin NetCalls.tcp_recv

/--
info: NetProofs.Lemmas.Calls.Base 2172886670158014082
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.Calls.TcpRead 603462168417044291
RfcFormIpCalls.Memory 17463716786569270726
RfcFormLinkCalls.Memory 15924725978413161108
StackProofs.Acceptance.PublicCall 11063458684991085011
StackProofs.Acceptance.PublicProfile 8918165243460653284
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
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
#statement_pin NetCalls.tcp_recv_with

/--
info: NetProofs.Lemmas.Calls.Base 2172886670158014082
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.Calls.TcpWrite 7814260519957158475
RfcFormIpCalls.Memory 17463716786569270726
RfcFormLinkCalls.Memory 15924725978413161108
StackProofs.Acceptance.PublicCall 11063458684991085011
StackProofs.Acceptance.PublicProfile 8918165243460653284
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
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
#statement_pin NetCalls.tcp_commit

/--
info: NetProofs.Lemmas.Calls.Base 2172886670158014082
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.Calls.TcpWrite 3112399307184509054
RfcFormIpCalls.Memory 17463716786569270726
RfcFormLinkCalls.Memory 15924725978413161108
StackProofs.Acceptance.PublicCall 11063458684991085011
StackProofs.Acceptance.PublicProfile 8918165243460653284
StackProofs.Effect.SocketViewCalls 7377460835303236838
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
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
#statement_pin NetCalls.tcp_reserve

/--
info: NetProofs.Lemmas.Calls.Base 2172886670158014082
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.Calls.TcpWrite 2040604104292502262
RfcFormIpCalls.Memory 17463716786569270726
RfcFormLinkCalls.Memory 15924725978413161108
StackProofs.Acceptance.PublicCall 11063458684991085011
StackProofs.Acceptance.PublicProfile 8918165243460653284
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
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
#statement_pin NetCalls.tcp_send

/--
info: NetProofs.Lemmas.Calls.Base 2172886670158014082
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.Calls.UdpRead 14535719872895107608
RfcFormIpCalls.Memory 17463716786569270726
RfcFormLinkCalls.Memory 15924725978413161108
StackProofs.Acceptance.PublicCall 11063458684991085011
StackProofs.Acceptance.PublicProfile 8918165243460653284
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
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
#statement_pin NetCalls.udp_recv_from

/--
info: NetProofs.Lemmas.Calls.Base 2172886670158014082
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.Calls.UdpRead 66078675993863297
RfcFormIpCalls.Memory 17463716786569270726
RfcFormLinkCalls.Memory 15924725978413161108
StackProofs.Acceptance.PublicCall 11063458684991085011
StackProofs.Acceptance.PublicProfile 8918165243460653284
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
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
#statement_pin NetCalls.udp_recv_from_with

/--
info: NetProofs.Lemmas.Calls.Base 2172886670158014082
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.Calls.UdpWrite 12013915488028238886
RfcFormIpCalls.Memory 17463716786569270726
RfcFormLinkCalls.Memory 15924725978413161108
StackProofs.Acceptance.PublicCall 11063458684991085011
StackProofs.Acceptance.PublicProfile 8918165243460653284
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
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
#statement_pin NetCalls.udp_commit

/--
info: NetProofs.Lemmas.Calls.Base 2172886670158014082
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.Calls.UdpWrite 16743088296563854010
RfcFormIpCalls.Memory 17463716786569270726
RfcFormLinkCalls.Memory 15924725978413161108
StackProofs.Acceptance.PublicCall 11063458684991085011
StackProofs.Acceptance.PublicProfile 8918165243460653284
StackProofs.Effect.SocketViewCalls 986021930879252750
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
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
#statement_pin NetCalls.udp_reserve

/--
info: NetProofs.Lemmas.Calls.Base 2172886670158014082
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.Calls.UdpWrite 12952859953021254059
RfcFormIpCalls.Memory 17463716786569270726
RfcFormLinkCalls.Memory 15924725978413161108
StackProofs.Acceptance.PublicCall 11063458684991085011
StackProofs.Acceptance.PublicProfile 8918165243460653284
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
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
#statement_pin NetCalls.udp_send_to
