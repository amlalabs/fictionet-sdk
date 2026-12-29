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
info: NetProofs.Lemmas.Calls.Base 1480232071177741104
NetProofs.Top.Calls.Accept 3734454875679387092
StackProofs.Acceptance.PublicCall 2309930758918579793
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetCalls.accept

/--
info: NetProofs.Lemmas.Calls.Base 5922103452320944284
NetProofs.Top.Calls.Accept 17922309068364149168
StackProofs.Acceptance.PublicProfile 12252419869700276688
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetCalls.accept_listener

/--
info: NetProofs.Lemmas.Calls.Base 5922103452320944284
NetProofs.Top.Calls.Accept 5527911251446189882
StackProofs.Acceptance.PublicProfile 12252419869700276688
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetCalls.accept_stream

/--
info: NetProofs.Lemmas.Calls.Base 3460701301856684840
NetProofs.Lemmas.Calls.SettingsError 13147840593125410899
NetProofs.Top.Calls.BindUdp 18253625206986002379
StackProofs.Acceptance.PublicCall 2309930758918579793
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetCalls.bind_udp_with

/--
info: NetProofs.Lemmas.Calls.Base 1480232071177741104
NetProofs.Lemmas.Calls.DataAnswers 13014260437788541808
NetProofs.Top.Calls.Broadcast 14829111494259389411
StackProofs.Acceptance.PublicCall 2309930758918579793
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetCalls.send_broadcast

/--
info: NetProofs.Lemmas.Calls.Base 1480232071177741104
NetProofs.Top.Calls.Close 17260042441235918767
StackProofs.Acceptance.PublicCall 2309930758918579793
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetCalls.close_bootstrap

/--
info: NetProofs.Lemmas.Calls.Base 15201650440610798752
NetProofs.Top.Calls.Close 4557651662703756230
StackProofs.Acceptance.PublicCall 2309930758918579793
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetCalls.close_listener_none

/--
info: NetProofs.Lemmas.Calls.Base 1480232071177741104
NetProofs.Top.Calls.Close 8817303806279942294
StackProofs.Acceptance.PublicCall 2309930758918579793
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetCalls.close_listener_some

/--
info: NetProofs.Lemmas.Calls.Base 1480232071177741104
NetProofs.Top.Calls.Close 1025660994114307836
StackProofs.Acceptance.PublicCall 2309930758918579793
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetCalls.close_stream

/--
info: NetProofs.Lemmas.Calls.Base 1480232071177741104
NetProofs.Top.Calls.Close 5725052938719320349
StackProofs.Acceptance.PublicCall 2309930758918579793
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetCalls.close_udp

/--
info: NetProofs.Lemmas.Calls.Base 3460701301856684840
NetProofs.Lemmas.Calls.SettingsError 7596407938105952115
NetProofs.Top.Calls.Connect 120154318490684288
StackProofs.Acceptance.PublicCall 2309930758918579793
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetCalls.connect_with

/--
info: NetProofs.Lemmas.Calls.Base 3460701301856684840
NetProofs.Lemmas.Calls.SettingsError 7596407938105952115
NetProofs.Top.Calls.Listen 12610601209471678658
StackProofs.Acceptance.PublicCall 2309930758918579793
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetCalls.listen_with

/--
info: NetProofs.Lemmas.Calls.Base 5922103452320944284
NetProofs.Lemmas.Calls.TcpNames 3706918751957672845
NetProofs.Top.Calls.OpenNames 1304576942055688028
StackProofs.Acceptance.PublicProfile 15850534880229915102
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetCalls.connect_with_names

/--
info: NetProofs.Lemmas.Calls.Base 5922103452320944284
NetProofs.Lemmas.Calls.TcpNames 3706918751957672845
NetProofs.Top.Calls.OpenNames 12881015078287222009
StackProofs.Acceptance.PublicProfile 15850534880229915102
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetCalls.listen_with_names

/--
info: NetProofs.Lemmas.Calls.Base 1480232071177741104
NetProofs.Lemmas.Calls.DataAnswers 815483766544030298
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.Calls.TcpRead 11917142738253448802
StackProofs.Acceptance.PublicCall 2309930758918579793
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetCalls.tcp_consume

/--
info: NetProofs.Lemmas.Calls.Base 1480232071177741104
NetProofs.Lemmas.Calls.DataAnswers 815483766544030298
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.Calls.TcpRead 9998432148694677951
StackProofs.Acceptance.PublicCall 2309930758918579793
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetCalls.tcp_recv

/--
info: NetProofs.Lemmas.Calls.Base 1480232071177741104
NetProofs.Lemmas.Calls.DataAnswers 11927071956445493371
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.Calls.TcpRead 17838891841150170321
StackProofs.Acceptance.PublicCall 2309930758918579793
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetCalls.tcp_recv_with

/--
info: NetProofs.Lemmas.Calls.Base 1480232071177741104
NetProofs.Lemmas.Calls.DataAnswers 8195358994066337632
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.Calls.TcpWrite 9956053005471397186
StackProofs.Acceptance.PublicCall 2309930758918579793
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetCalls.tcp_commit

/--
info: NetProofs.Lemmas.Calls.Base 1480232071177741104
NetProofs.Lemmas.Calls.DataAnswers 8195358994066337632
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.Calls.TcpWrite 9713455487768282137
StackProofs.Acceptance.PublicCall 2309930758918579793
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Effect.SocketViewCalls 7377460835303236838
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetCalls.tcp_reserve

/--
info: NetProofs.Lemmas.Calls.Base 1480232071177741104
NetProofs.Lemmas.Calls.DataAnswers 8195358994066337632
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.Calls.TcpWrite 3282281481653834026
StackProofs.Acceptance.PublicCall 2309930758918579793
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetCalls.tcp_send

/--
info: NetProofs.Lemmas.Calls.Base 1480232071177741104
NetProofs.Lemmas.Calls.DataAnswers 6883511023633225205
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.Calls.UdpRead 7900861740680533012
StackProofs.Acceptance.PublicCall 2309930758918579793
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetCalls.udp_recv_from

/--
info: NetProofs.Lemmas.Calls.Base 1480232071177741104
NetProofs.Lemmas.Calls.DataAnswers 6905717801594237408
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.Calls.UdpRead 9051275829488464986
StackProofs.Acceptance.PublicCall 2309930758918579793
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetCalls.udp_recv_from_with

/--
info: NetProofs.Lemmas.Calls.Base 1480232071177741104
NetProofs.Lemmas.Calls.DataAnswers 13014260437788541808
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.Calls.UdpWrite 17557535038652078322
StackProofs.Acceptance.PublicCall 2309930758918579793
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetCalls.udp_commit

/--
info: NetProofs.Lemmas.Calls.Base 1480232071177741104
NetProofs.Lemmas.Calls.DataAnswers 13014260437788541808
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.Calls.UdpWrite 1111526573648935970
StackProofs.Acceptance.PublicCall 2309930758918579793
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Effect.SocketViewCalls 10191342843428969905
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetCalls.udp_reserve

/--
info: NetProofs.Lemmas.Calls.Base 1480232071177741104
NetProofs.Lemmas.Calls.DataAnswers 13014260437788541808
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.Calls.UdpWrite 17849834966372605686
StackProofs.Acceptance.PublicCall 2309930758918579793
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetCalls.udp_send_to
