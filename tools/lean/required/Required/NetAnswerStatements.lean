import NetProofs.Acceptance.RowsRead
import NetProofs.Top.DataCalls
import NetProofs.Top.ListenAnswers
import NetProofs.Top.NewNetwork
import NetProofs.Top.OpenAnswers
import NetProofs.Top.OpenCalls
import NetProofs.Top.OpenFull
import NetProofs.Top.OpenOptions
import NetProofs.Top.OpenRefusals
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
NetProofs.Acceptance.NewMemory 15489367139025765779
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
info: NetProofs.Acceptance.DataCalls 16936050434862531218
NetProofs.Acceptance.SocketCalls 12826462542172168656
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
info: NetProofs.Acceptance.OpenCalls 18176314850323184847
NetProofs.Acceptance.Options 17794283469858854461
NetProofs.Acceptance.SocketCalls 12842729023539645891
NetProofs.Lemmas.Calls.Base 12361108033313643960
NetProofs.Top.ListenAnswers 10219671133922476161
StackProofs.Acceptance.PublicCall 2309930758918579793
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
info: NetModels.TryReserveExact 5929767978509775658
NetProofs.Acceptance.Builder 10754252806875057641
NetProofs.Acceptance.NewMemory 6542107589782768454
NetProofs.Acceptance.NewNetwork 14290782581195206892
NetProofs.Top.NewNetwork 1910716086229414777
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
info: NetProofs.Acceptance.OpenCalls 11419593113310350535
NetProofs.Acceptance.Options 17794283469858854461
NetProofs.Acceptance.SocketCalls 14584105473961350861
NetProofs.Lemmas.Calls.Base 12361108033313643960
NetProofs.Top.OpenAnswers 15017578679700592477
StackProofs.Acceptance.PublicCall 2309930758918579793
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
info: NetProofs.Acceptance.OpenCalls 15840387185579231962
NetProofs.Acceptance.Options 17794283469858854461
NetProofs.Acceptance.SocketCalls 14584105473961350861
NetProofs.Lemmas.Calls.Base 12361108033313643960
NetProofs.Top.OpenAnswers 13318317665076815665
StackProofs.Acceptance.PublicCall 2309930758918579793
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
info: NetProofs.Acceptance.OpenCalls 11998183923823205301
NetProofs.Acceptance.Options 17794283469858854461
NetProofs.Acceptance.SocketCalls 14584105473961350861
NetProofs.Lemmas.Calls.Base 12361108033313643960
NetProofs.Top.OpenAnswers 15178237312205004241
StackProofs.Acceptance.PublicCall 12493227456519365735
StackProofs.Acceptance.PublicNetStart 10850091264762660243
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTracePortDraws 8486623904247977645
StackProofs.Top.Glue.PollNetTraceReplay 6007906954164661194
StorageLaws 3095842273577075836
TcpLayer.Lemmas.Start.KeyedStart 2046341432426154876
TcpLayer.Top.CookieTags 10362953974727193032
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.connect_with_draws_returns

/--
info: NetProofs.Acceptance.OpenCalls 14393188107884028502
NetProofs.Acceptance.Options 17794283469858854461
NetProofs.Acceptance.SocketCalls 14584105473961350861
NetProofs.Lemmas.Calls.Base 12361108033313643960
NetProofs.Top.OpenAnswers 4408383882077838303
StackProofs.Acceptance.PublicCall 2309930758918579793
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
#statement_pin NetAccept.connect_with_returns

/--
info: NetProofs.Acceptance.OpenCalls 16507531795971876040
NetProofs.Acceptance.Options 17794283469858854461
NetProofs.Acceptance.SocketCalls 14584105473961350861
NetProofs.Lemmas.Calls.Base 12361108033313643960
NetProofs.Top.OpenAnswers 10267703005085870617
StackProofs.Acceptance.PublicCall 2309930758918579793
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
info: NetProofs.Acceptance.OpenCalls 16714316288088470095
NetProofs.Acceptance.Options 15853970259380204447
NetProofs.Acceptance.SocketCalls 5526729195327977294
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
info: NetProofs.Acceptance.OpenCalls 2952659372028339577
NetProofs.Acceptance.Options 17794283469858854461
NetProofs.Acceptance.SocketCalls 14584105473961350861
NetProofs.Lemmas.Calls.Base 12361108033313643960
NetProofs.Top.OpenFull 1472662899599341432
StackProofs.Acceptance.PublicCall 2309930758918579793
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
info: NetProofs.Acceptance.OpenCalls 1281333734940363847
NetProofs.Acceptance.Options 17794283469858854461
NetProofs.Acceptance.SocketCalls 14584105473961350861
NetProofs.Lemmas.Calls.Base 12361108033313643960
NetProofs.Top.OpenFull 10070407059691588573
StackProofs.Acceptance.PublicCall 2309930758918579793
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
info: NetProofs.Acceptance.OpenCalls 15840387185579231962
NetProofs.Acceptance.Options 17794283469858854461
NetProofs.Acceptance.SocketCalls 14584105473961350861
NetProofs.Lemmas.Calls.Base 12361108033313643960
NetProofs.Top.OpenOptions 11962357729462022155
StackProofs.Acceptance.PublicCall 2309930758918579793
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
info: NetProofs.Acceptance.OpenCalls 14393188107884028502
NetProofs.Acceptance.Options 17794283469858854461
NetProofs.Acceptance.SocketCalls 12842729023539645891
NetProofs.Lemmas.Calls.Base 12361108033313643960
NetProofs.Top.OpenOptions 9916473213837850321
StackProofs.Acceptance.PublicCall 2309930758918579793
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
info: NetProofs.Acceptance.OpenCalls 18355859898772452664
NetProofs.Acceptance.Options 17794283469858854461
NetProofs.Acceptance.SocketCalls 14584105473961350861
NetProofs.Lemmas.Calls.Base 12361108033313643960
NetProofs.Top.OpenRefusals 17363601572299676261
StackProofs.Acceptance.PublicCall 2309930758918579793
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
info: NetProofs.Acceptance.DataCalls 15918235420207911528
NetProofs.Acceptance.ReadsThrough 2455212748306721734
NetProofs.Acceptance.SocketCalls 15020155946334162992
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
info: NetProofs.Acceptance.SocketCalls 9946468237581892506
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
info: NetProofs.Acceptance.SocketCalls 14453294590421920518
NetProofs.Lemmas.Calls.Base 1480232071177741104
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.SocketSteps 174980094668476278
StackProofs.Acceptance.PublicCall 2309930758918579793
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.abort_listener

/--
info: NetProofs.Acceptance.SocketCalls 7852806675475461117
NetProofs.Lemmas.Calls.Base 5922103452320944284
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.SocketSteps 1244806577556259175
StackProofs.Acceptance.PublicProfile 12252419869700276688
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.abort_listener_waiting

/--
info: NetProofs.Acceptance.SocketCalls 15372207143771953179
NetProofs.Lemmas.Calls.Base 1480232071177741104
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.SocketSteps 7252281818719234576
StackProofs.Acceptance.PublicCall 2309930758918579793
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.abort_stream

/--
info: NetProofs.Acceptance.SocketCalls 14638790877607888005
NetProofs.Lemmas.Calls.Base 1480232071177741104
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.SocketSteps 7588743019004014514
StackProofs.Acceptance.PublicCall 2309930758918579793
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.end_bootstrap

/--
info: NetProofs.Acceptance.SocketCalls 713015209258747069
NetProofs.Lemmas.Calls.Base 1480232071177741104
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.SocketSteps 486450566778644437
StackProofs.Acceptance.PublicCall 2309930758918579793
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.listener_set_options

/--
info: NetProofs.Acceptance.SocketCalls 12263128371731897760
NetProofs.Lemmas.Calls.Base 5922103452320944284
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.SocketSteps 3534186339049543589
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
StackProofs.Acceptance.PublicCall 2309930758918579793
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.reached_after

/--
info: NetProofs.Acceptance.SocketCalls 9453525909929696506
NetProofs.Lemmas.Calls.Base 1480232071177741104
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.SocketSteps 14474855035994259171
StackProofs.Acceptance.PublicCall 2309930758918579793
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.start_bootstrap

/--
info: NetProofs.Acceptance.SocketCalls 8195109882577833480
NetProofs.Lemmas.Calls.Base 1480232071177741104
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.SocketSteps 5734142219130083086
StackProofs.Acceptance.PublicCall 2309930758918579793
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.tcp_set_options

/--
info: NetProofs.Acceptance.SocketCalls 16134371495902407502
NetProofs.Lemmas.Calls.Base 1480232071177741104
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.SocketSteps 12004001874587392243
StackProofs.Acceptance.PublicCall 2309930758918579793
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.tcp_shutdown

/--
info: NetProofs.Acceptance.SocketCalls 7877975340074013975
NetProofs.Lemmas.Calls.Base 1480232071177741104
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.SocketSteps 15969132205815177045
StackProofs.Acceptance.PublicCall 2309930758918579793
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.tcp_take_abandoned

/--
info: NetProofs.Acceptance.SocketCalls 722214109078556568
NetProofs.Lemmas.Calls.Base 1480232071177741104
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.SocketSteps 17571900141230417039
StackProofs.Acceptance.PublicCall 2309930758918579793
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.tcp_take_error

/--
info: NetProofs.Acceptance.SocketCalls 11825846116460328831
NetProofs.Lemmas.Calls.Base 1480232071177741104
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.SocketSteps 13675752883896175952
StackProofs.Acceptance.PublicCall 2309930758918579793
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.udp_set_options

/--
info: NetProofs.Acceptance.SocketCalls 13539178744874627103
NetProofs.Lemmas.Calls.Base 1480232071177741104
NetProofs.Lemmas.Calls.References 9232471315806640125
NetProofs.Top.SocketSteps 7058439867015004119
StackProofs.Acceptance.PublicCall 2309930758918579793
StackProofs.Acceptance.PublicProfile 6906229543919053089
StackProofs.Top.Glue.PollNetTraceReplay 11698320223207581877
StorageLaws 3095842273577075836
TcpLayer.Top.StorageLaws 17267563014620136784
UdpLayer.Top.AddressList 16667402201526275333
-/
#guard_msgs in
#statement_pin NetAccept.udp_take_error
