import NetProofs.Acceptance.RowsRead
import NetProofs.Top.DataCalls
import NetProofs.Top.ListenAnswers
import NetProofs.Top.NewNetwork
import NetProofs.Top.OpenAnswers
import NetProofs.Top.OpenCalls
import NetProofs.Top.OpenFull
import NetProofs.Top.OpenOptions
import NetProofs.Top.OpenRefusals
import NetProofs.Top.OpensMeet
import NetProofs.Top.Options
import NetProofs.Top.ReadsThrough
import NetProofs.Top.SocketCalls
import NetProofs.Top.SocketSteps
import StatementPin

/-! The statement pins of what a network answers: for each statement, and for each file that has a part of its text, the hash of the
definitions it rests on there, outside the translation of the Rust. A change to one of them fails this file, and the new
pin goes in with the commit that changes the text. -/

/--
info: NetProofs.Acceptance.Builder 5851761314496451464
NetProofs.Acceptance.Heap 17030667858895201213
NetProofs.Acceptance.NewMemory 4512374052693646593
NetProofs.Acceptance.RowsRead 16708928950665388894
StackProofs.Acceptance.PublicNetStart 14887024854524333276
StackProofs.Acceptance.PublicProfile 12740375059526885723
StackProofs.Lemmas.StackStorageSliceVec 1897624312680869462
StackProofs.Top.Glue.PollNetTraceConcreteProfile 2340328415624722251
StorageLaws 3095842273577075836
TcpLayer.Lemmas.Start.KeyedStart 2046341432426154876
TcpLayer.Top.CookieTags 10362953974727193032
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.rows_shown

/--
info: NetProofs.Acceptance.DataCalls 12160040038485567892
NetProofs.Acceptance.SocketCalls 6376565578463883924
NetProofs.Lemmas.Calls.Base 5922103452320944284
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.DataCalls 11918783009202988366
StackProofs.Acceptance.PublicProfile 17254641943619683377
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.data_calls_are_the_stacks

/--
info: NetProofs.Acceptance.OpenCalls 15020500721543610703
NetProofs.Acceptance.Options 17794283469858854461
NetProofs.Acceptance.SocketCalls 8169342091406257207
NetProofs.Lemmas.Calls.Base 12361108033313643960
NetProofs.Top.ListenAnswers 8123957960390696586
StackProofs.Acceptance.PublicCall 11989867493588362095
StackProofs.Acceptance.PublicNetStart 10850091264762660243
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Lemmas.Start.KeyedStart 2046341432426154876
TcpLayer.Top.CookieTags 10362953974727193032
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.listen_with_listens

/--
info: BlockModels.Room 8429917742599781140
NetProofs.Acceptance.Builder 9725061195805482020
NetProofs.Acceptance.Heap 16588419886383305399
NetProofs.Acceptance.LentMemory 13330827015985889286
NetProofs.Acceptance.NewMemory 2032959860034629144
NetProofs.Acceptance.NewNetwork 12970545339576379893
NetProofs.Top.NewNetwork 9235179224611108504
StackProofs.Acceptance.PublicNetStart 16846199822280830466
StackProofs.Acceptance.PublicProfile 12740375059526885723
StackProofs.Lemmas.StackStorageSliceVec 1897624312680869462
StackProofs.Top.Glue.PollNetTraceConcreteProfile 2340328415624722251
StorageLaws 3095842273577075836
TcpLayer.Lemmas.Start.KeyedStart 2046341432426154876
TcpLayer.Top.CookieTags 10362953974727193032
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.new_network_is_as_asked

/--
info: NetProofs.Acceptance.OpenCalls 3391536762410911754
NetProofs.Acceptance.Options 17794283469858854461
NetProofs.Acceptance.SocketCalls 11417457676650835281
NetProofs.Lemmas.Calls.Base 12361108033313643960
NetProofs.Top.OpenAnswers 12104060862428659967
StackProofs.Acceptance.PublicCall 11989867493588362095
StackProofs.Acceptance.PublicNetStart 10850091264762660243
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Lemmas.Start.KeyedStart 2046341432426154876
TcpLayer.Top.CookieTags 10362953974727193032
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.bind_udp_with_binds

/--
info: NetProofs.Acceptance.OpenCalls 2796695868590648935
NetProofs.Acceptance.Options 17794283469858854461
NetProofs.Acceptance.SocketCalls 11417457676650835281
NetProofs.Lemmas.Calls.Base 12361108033313643960
NetProofs.Top.OpenAnswers 17954895130522693648
StackProofs.Acceptance.PublicCall 11989867493588362095
StackProofs.Acceptance.PublicNetStart 10850091264762660243
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StackProofs.Top.Glue.PollReturnsSyncSockets 106279342037775984
StorageLaws 3095842273577075836
TcpLayer.Lemmas.Start.KeyedStart 2046341432426154876
TcpLayer.Top.CookieTags 10362953974727193032
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.bind_udp_with_returns

/--
info: NetProofs.Acceptance.OpenCalls 369488663208385076
NetProofs.Acceptance.Options 17794283469858854461
NetProofs.Acceptance.SocketCalls 11417457676650835281
NetProofs.Lemmas.Calls.Base 12361108033313643960
NetProofs.Top.OpenAnswers 14655439195966894652
StackProofs.Acceptance.PublicCall 8670292941912030199
StackProofs.Acceptance.PublicNetStart 10850091264762660243
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTracePortDraws 2663642059302638265
StackProofs.Top.Glue.PollNetTraceReplay 6007906954164661194
StackProofs.Top.Glue.PollReturnsSyncSockets 106279342037775984
StorageLaws 3095842273577075836
TcpLayer.Lemmas.Start.KeyedStart 2046341432426154876
TcpLayer.Top.CookieTags 10362953974727193032
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.connect_with_draws_returns

/--
info: NetProofs.Acceptance.OpenCalls 177819907541522503
NetProofs.Acceptance.Options 17794283469858854461
NetProofs.Acceptance.SocketCalls 11417457676650835281
NetProofs.Lemmas.Calls.Base 12361108033313643960
NetProofs.Top.OpenAnswers 2212344057790918396
StackProofs.Acceptance.PublicCall 11989867493588362095
StackProofs.Acceptance.PublicNetStart 10850091264762660243
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StackProofs.Top.Glue.PollReturnsSyncSockets 106279342037775984
StorageLaws 3095842273577075836
TcpLayer.Lemmas.Start.KeyedStart 2046341432426154876
TcpLayer.Top.CookieTags 10362953974727193032
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.connect_with_returns

/--
info: NetProofs.Acceptance.OpenCalls 1956058469504387888
NetProofs.Acceptance.Options 17794283469858854461
NetProofs.Acceptance.SocketCalls 11417457676650835281
NetProofs.Lemmas.Calls.Base 12361108033313643960
NetProofs.Top.OpenAnswers 9713970000168535101
StackProofs.Acceptance.PublicCall 11989867493588362095
StackProofs.Acceptance.PublicNetStart 10850091264762660243
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Lemmas.Start.KeyedStart 2046341432426154876
TcpLayer.Top.CookieTags 10362953974727193032
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.listen_with_returns

/--
info: NetProofs.Acceptance.OpenCalls 8992631104944855289
NetProofs.Acceptance.Options 15853970259380204447
NetProofs.Acceptance.SocketCalls 10842181086932904834
NetProofs.Lemmas.Calls.Base 5922103452320944284
NetProofs.Top.OpenCalls 17121671070700040111
StackProofs.Acceptance.PublicProfile 16560840399343532909
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.native_runs_meet

/--
info: NetProofs.Acceptance.OpenCalls 12576172041483352850
NetProofs.Acceptance.Options 17794283469858854461
NetProofs.Acceptance.RefusedConnect 18445098292435913342
NetProofs.Acceptance.SocketCalls 8169342091406257207
NetProofs.Lemmas.Calls.Base 12361108033313643960
NetProofs.Top.OpensMeet 2173881139203708766
StackProofs.Acceptance.PublicCall 8670292941912030199
StackProofs.Acceptance.PublicNetStart 10850091264762660243
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTracePortDraws 2663642059302638265
StackProofs.Top.Glue.PollNetTraceReplay 6007906954164661194
StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsState 17561172027864603507
StackProofs.Top.Glue.PollReturnsSyncSockets 106279342037775984
StorageLaws 3095842273577075836
TcpLayer.Lemmas.Start.KeyedStart 2046341432426154876
TcpLayer.Top.CookieTags 10362953974727193032
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Lemmas.QueueChecked 11492030744355981076
UdpLayer.Lemmas.QueueEntries 12213298872090662736
UdpLayer.Lemmas.Ring 1445248724190481302
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.native_opens_meet

/--
info: NetProofs.Acceptance.OpenCalls 6697270991958565134
NetProofs.Acceptance.Options 17794283469858854461
NetProofs.Acceptance.SocketCalls 11417457676650835281
NetProofs.Lemmas.Calls.Base 12361108033313643960
NetProofs.Top.OpenFull 10315335729519237415
StackProofs.Acceptance.PublicCall 11989867493588362095
StackProofs.Acceptance.PublicNetStart 10850091264762660243
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Lemmas.Start.KeyedStart 2046341432426154876
TcpLayer.Top.CookieTags 10362953974727193032
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.connect_with_full

/--
info: NetProofs.Acceptance.OpenCalls 1235744098006633351
NetProofs.Acceptance.Options 17794283469858854461
NetProofs.Acceptance.SocketCalls 11417457676650835281
NetProofs.Lemmas.Calls.Base 12361108033313643960
NetProofs.Top.OpenFull 883140708850695211
StackProofs.Acceptance.PublicCall 11989867493588362095
StackProofs.Acceptance.PublicNetStart 10850091264762660243
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Lemmas.Start.KeyedStart 2046341432426154876
TcpLayer.Top.CookieTags 10362953974727193032
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.listen_with_full

/--
info: NetProofs.Acceptance.OpenCalls 2796695868590648935
NetProofs.Acceptance.Options 17794283469858854461
NetProofs.Acceptance.SocketCalls 11417457676650835281
NetProofs.Lemmas.Calls.Base 12361108033313643960
NetProofs.Top.OpenOptions 16175599364592289244
StackProofs.Acceptance.PublicCall 11989867493588362095
StackProofs.Acceptance.PublicNetStart 10850091264762660243
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Lemmas.Start.KeyedStart 2046341432426154876
TcpLayer.Top.CookieTags 10362953974727193032
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.bind_udp_with_refuses_option

/--
info: NetProofs.Acceptance.OpenCalls 177819907541522503
NetProofs.Acceptance.Options 17794283469858854461
NetProofs.Acceptance.SocketCalls 8169342091406257207
NetProofs.Lemmas.Calls.Base 12361108033313643960
NetProofs.Top.OpenOptions 12428841991907935854
StackProofs.Acceptance.PublicCall 11989867493588362095
StackProofs.Acceptance.PublicNetStart 10850091264762660243
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Lemmas.Start.KeyedStart 2046341432426154876
TcpLayer.Top.CookieTags 10362953974727193032
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.connect_with_refuses

/--
info: NetProofs.Acceptance.OpenCalls 16474348251973663201
NetProofs.Acceptance.Options 17794283469858854461
NetProofs.Acceptance.SocketCalls 11417457676650835281
NetProofs.Lemmas.Calls.Base 12361108033313643960
NetProofs.Top.OpenRefusals 10243091777494652436
StackProofs.Acceptance.PublicCall 11989867493588362095
StackProofs.Acceptance.PublicNetStart 10850091264762660243
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Lemmas.Start.KeyedStart 2046341432426154876
TcpLayer.Top.CookieTags 10362953974727193032
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.bind_udp_with_refuses

/--
info: NetProofs.Acceptance.Options 13498362505864914763
NetProofs.Top.Options 404424728605545742
-/
#guard_msgs in
#statement_pin NetAccept.native_options_meet

/--
info: NetProofs.Acceptance.ReadsThrough 14522248632157766282
NetProofs.Acceptance.SocketCalls 5676427059051373212
NetProofs.Lemmas.Calls.Base 5922103452320944284
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.ReadsThrough 11845573581706053724
StackProofs.Acceptance.PublicProfile 17254641943619683377
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.reads_through_are_the_same

/--
info: NetProofs.Acceptance.SocketCalls 6207088527495011498
NetProofs.Lemmas.Calls.Base 5922103452320944284
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.SocketCalls 10986771278359221989
StackProofs.Acceptance.PublicProfile 17254641943619683377
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.socket_calls_are_the_stacks

/--
info: NetProofs.Acceptance.SocketCalls 4087308293131962903
NetProofs.Lemmas.Calls.Base 1480232071177741104
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.SocketSteps 625240901686381328
StackProofs.Acceptance.PublicCall 11989867493588362095
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.abort_listener

/--
info: NetProofs.Acceptance.SocketCalls 18422806752720890051
NetProofs.Lemmas.Calls.Base 5922103452320944284
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.SocketSteps 12478859637562133492
StackProofs.Acceptance.PublicProfile 12252419869700276688
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.abort_listener_waiting

/--
info: NetProofs.Acceptance.SocketCalls 15484949897884152776
NetProofs.Lemmas.Calls.Base 1480232071177741104
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.SocketSteps 15565910666804377410
StackProofs.Acceptance.PublicCall 11989867493588362095
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.abort_stream

/--
info: NetProofs.Acceptance.SocketCalls 3780053498700667310
NetProofs.Lemmas.Calls.Base 1480232071177741104
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.SocketSteps 2400240964189057380
StackProofs.Acceptance.PublicCall 11989867493588362095
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.end_bootstrap

/--
info: NetProofs.Acceptance.SocketCalls 17369400907927695433
NetProofs.Lemmas.Calls.Base 1480232071177741104
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.SocketSteps 709648566719087627
StackProofs.Acceptance.PublicCall 11989867493588362095
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.listener_set_options

/--
info: NetProofs.Acceptance.SocketCalls 17369400907927695433
NetProofs.Lemmas.Calls.Base 5922103452320944284
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.SocketSteps 14992352141315372527
StackProofs.Acceptance.PublicProfile 12252419869700276688
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.listener_set_options_waiting

/--
info: NetProofs.Lemmas.Calls.Base 15201650440610798752
NetProofs.Top.SocketSteps 4148432101398369542
StackProofs.Acceptance.PublicCall 11989867493588362095
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.reached_after

/--
info: NetProofs.Acceptance.SocketCalls 17080100723182417791
NetProofs.Lemmas.Calls.Base 1480232071177741104
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.SocketSteps 11364859374200818649
StackProofs.Acceptance.PublicCall 11989867493588362095
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.start_bootstrap

/--
info: NetProofs.Acceptance.SocketCalls 5836881676415253342
NetProofs.Lemmas.Calls.Base 1480232071177741104
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.SocketSteps 5045382114326824525
StackProofs.Acceptance.PublicCall 11989867493588362095
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.tcp_set_options

/--
info: NetProofs.Acceptance.SocketCalls 8715432660654833861
NetProofs.Lemmas.Calls.Base 1480232071177741104
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.SocketSteps 9184262620359961193
StackProofs.Acceptance.PublicCall 11989867493588362095
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.tcp_shutdown

/--
info: NetProofs.Acceptance.SocketCalls 15640695737975868676
NetProofs.Lemmas.Calls.Base 1480232071177741104
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.SocketSteps 7091602696987780407
StackProofs.Acceptance.PublicCall 11989867493588362095
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.tcp_take_abandoned

/--
info: NetProofs.Acceptance.SocketCalls 264908066820048787
NetProofs.Lemmas.Calls.Base 1480232071177741104
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.SocketSteps 2420157992361140347
StackProofs.Acceptance.PublicCall 11989867493588362095
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.tcp_take_error

/--
info: NetProofs.Acceptance.SocketCalls 8069385694256297594
NetProofs.Lemmas.Calls.Base 1480232071177741104
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.SocketSteps 2654844779366446600
StackProofs.Acceptance.PublicCall 11989867493588362095
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.udp_set_options

/--
info: NetProofs.Acceptance.SocketCalls 14869717356635552809
NetProofs.Lemmas.Calls.Base 1480232071177741104
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.SocketSteps 9165046107275111653
StackProofs.Acceptance.PublicCall 11989867493588362095
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.udp_take_error
