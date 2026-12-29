import LayerUdpAcceptance
import LayerUdpAcceptance.Net
import UdpLayer.Top.BindAnswers
import UdpLayer.Top.New
import UdpLayer.Top.ReceiveOldest
import UdpLayer.Top.ReceiveStays
import UdpLayer.Top.SentSource
import UdpLayer.Top.SentUnit
import StatementPin

/-! The statement pins of the UDP layer: for each statement, and for each file that has a part of its text, the hash of the
definitions it rests on there, outside the translation of the Rust. A change to one of them fails this file, and the new
pin goes in with the commit that changes the text. -/

/--
info: LayerRfc.Form 8369752706388573354
LayerRfc.Items 3708261943963899779
LayerUdpAcceptance 4808973313449549456
LayerUdpAcceptance.Base 14556576151312731097
LayerUdpAcceptance.Net 13883932658016011223
RfcFormIpReading 7417044089533903182
RfcFormUdp 1657028078716938396
RfcFormUdp.ResolutionFailure 18378110857088931876
RfcFormUdp.ResolutionForm 9281362986494282405
RfcFormUdp.ResolutionReading 18334658584099487046
RfcFormUdpReading 11665568173435582425
RfcRefines 9823237689947494023
StackBoundary 15953874298446818798
Udp.Spec.EphemeralSpec 480486145691871910
Udp.Spec.HostSpec 10128850090065479799
Udp.Spec.ProtoSpec 16425365195320850368
Udp.Spec.TunnelExt 17512423768250747231
UdpLayer.Record.Build.Addresses 10362856308035966442
UdpLayer.Record.Build.Arenas 5219838393508483420
UdpLayer.Record.Build.BootstrapMode 2913001194162294789
UdpLayer.Record.Build.Config 6542865415704535489
UdpLayer.Record.Build.HostConfig 1846487608813226921
UdpLayer.Record.Build.Memory 3662567372392132092
UdpLayer.Record.Build.Queue 13860843865013817242
UdpLayer.Record.Build.Socket 494430570229109462
UdpLayer.Record.Build.Udp 4937773870704808884
UdpLayer.Top.AddressList 2542106825189675832
WirePrelude 18155608018880453873
-/
#guard_msgs in
#statement_pin UdpLayerAcceptance.net_default_8192_meets_rfc

/--
info: LayerRfc.Form 8369752706388573354
LayerRfc.Items 3708261943963899779
LayerUdpAcceptance 15071614002165132241
RfcFormIpReading 7417044089533903182
RfcFormUdp 1657028078716938396
RfcFormUdp.ResolutionFailure 18378110857088931876
RfcFormUdp.ResolutionForm 9281362986494282405
RfcFormUdp.ResolutionReading 18334658584099487046
RfcFormUdpReading 11665568173435582425
RfcRefines 9823237689947494023
StackBoundary 15953874298446818798
StorageLaws 3095842273577075836
Udp.Spec.EphemeralSpec 480486145691871910
Udp.Spec.HostSpec 10128850090065479799
Udp.Spec.ProtoSpec 16425365195320850368
Udp.Spec.TunnelExt 17512423768250747231
UdpLayer.Record.Build.Config 6542865415704535489
WirePrelude 18155608018880453873
-/
#guard_msgs in
#statement_pin UdpLayerAcceptance.udp_fixed_config

/--
info: LayerUdpAcceptance.Base 14556576151312731097
LayerUdpAcceptance.Net 11823357264848896981
UdpLayer.Record.Build.Addresses 10362856308035966442
UdpLayer.Record.Build.Arenas 5219838393508483420
UdpLayer.Record.Build.Config 6542865415704535489
UdpLayer.Record.Build.HostConfig 1846487608813226921
UdpLayer.Record.Build.Memory 3662567372392132092
UdpLayer.Record.Build.Queue 13860843865013817242
UdpLayer.Record.Build.Socket 494430570229109462
UdpLayer.Top.AddressList 2542106825189675832
-/
#guard_msgs in
#statement_pin UdpLayerAcceptance.udp_starts_net_default

/--
info: LayerRfc.Form 210907870681832293
LayerRfc.Items 9445108127637550196
RfcFormUdp 1657028078716938396
RfcFormUdp.ResolutionFailure 18378110857088931876
RfcFormUdp.ResolutionForm 9281362986494282405
RfcFormUdp.ResolutionReading 18334658584099487046
RfcFormUdpReading 1548077908919464846
RfcRefines 4779384985919205037
StackBoundary 15953874298446818798
Udp.Spec.EphemeralSpec 17915731207061923573
Udp.Spec.HostSpec 10128850090065479799
Udp.Spec.ProtoSpec 16425365195320850368
Udp.Spec.TunnelExt 17512423768250747231
UdpLayer.Effect.Group4 5308621608192190507
UdpLayer.Effect.Group6 14427375064328577323
UdpLayer.Inv.CallRel 2958383859827332885
UdpLayer.Inv.EveryUnicast 16902393256338719425
UdpLayer.Inv.Sim 15700694470642254823
UdpLayer.Inv.SocketWaits 1208262393947088154
UdpLayer.Lemmas.Queue 14258124077726311367
UdpLayer.Lemmas.QueueEntries 16823760143894941676
UdpLayer.Lemmas.Rfc.Find 7898786189001799628
UdpLayer.Lemmas.Rfc.Octets 16837424796831656150
UdpLayer.Lemmas.Rfc.OtherAddr 11629856976724149875
UdpLayer.Lemmas.Rfc.SendQueue 10965318329475037050
UdpLayer.Lemmas.Ring 1445248724190481302
UdpLayer.Lemmas.Sim.Bind 15762251707247933903
UdpLayer.Top.AddressList 16667402201526275333
UdpLayer.Top.BindAnswers 8445281626462504020
UdpLayer.Top.BootstrapSend 16992234186042257154
UdpLayer.Top.DatagramWaits 8875788674481909720
UdpLayer.Top.HostAddress 2484448897780178333
UdpLayer.Top.Items 13553759618197034760
UdpLayer.Top.PendingAtRow 3465382183539853625
UdpLayer.Top.Settings 9487946188430212981
WirePrelude 18155608018880453873
-/
#guard_msgs in
#statement_pin UdpLayerTop.udp_bind_answers

/--
info: UdpLayer.Effect.AnyGroup 11282089266552443438
UdpLayer.Effect.Group4 5308621608192190507
UdpLayer.Effect.Group6 14427375064328577323
UdpLayer.Inv.Sim 10771133593067902749
UdpLayer.Lemmas.Rfc.SendQueue 10965318329475037050
UdpLayer.Top.AddressList 16667402201526275333
UdpLayer.Top.New 13090222367104051374
UdpLayer.Top.QueuesFit 4254697381034557465
-/
#guard_msgs in
#statement_pin UdpLayerSim.udp_new_answers

/--
info: LayerRfc.Items 10077461755632495661
RfcFormUdp 12594203332997666347
RfcFormUdpReading 2832687956129579563
StackBoundary 6464924097657108810
Udp.Spec.HostSpec 15299587587550112132
Udp.Spec.ProtoSpec 12457471038886272311
Udp.Spec.TunnelExt 17070188785321459417
UdpLayer.Effect.Group4 5308621608192190507
UdpLayer.Effect.Group6 14427375064328577323
UdpLayer.Inv.EveryUnicast 16902393256338719425
UdpLayer.Inv.Sim 10387289402961276587
UdpLayer.Lemmas.Queue 14258124077726311367
UdpLayer.Lemmas.QueueEntries 16823760143894941676
UdpLayer.Lemmas.Rfc.Find 7898786189001799628
UdpLayer.Lemmas.Rfc.Octets 16837424796831656150
UdpLayer.Lemmas.Rfc.OtherAddr 11629856976724149875
UdpLayer.Lemmas.Ring 1445248724190481302
UdpLayer.Top.AddressList 16667402201526275333
UdpLayer.Top.BootstrapSend 16992234186042257154
UdpLayer.Top.HostAddress 2484448897780178333
UdpLayer.Top.Items 8213930601981043989
UdpLayer.Top.ReceiveOldest 17474311255598674602
UdpLayer.Top.Settings 9487946188430212981
-/
#guard_msgs in
#statement_pin UdpLayerTop.port_queues_of_sim

/--
info: LayerRfc.Items 12363937447846096801
RfcFormUdp 13273572962483295150
RfcFormUdpReading 9251474138910404044
RfcRefines 12502197480732097536
StackBoundary 4681293476743976748
Udp.Spec.HostSpec 17783748539196214205
Udp.Spec.ProtoSpec 17196463258803203976
UdpLayer.Inv.Sim 3133827819846020529
UdpLayer.Lemmas.QueueEntries 16823760143894941676
UdpLayer.Lemmas.Rfc.Find 7898786189001799628
UdpLayer.Lemmas.Rfc.Octets 16837424796831656150
UdpLayer.Lemmas.Rfc.SendQueue 10965318329475037050
UdpLayer.Lemmas.Ring 1445248724190481302
UdpLayer.Top.AddressList 2542106825189675832
UdpLayer.Top.HostAddress 2484448897780178333
UdpLayer.Top.ReceiveOldest 15574432598268297369
UdpLayer.Top.Settings 3581670599563571256
-/
#guard_msgs in
#statement_pin UdpLayerTop.receive_gives_oldest

/--
info: LayerRfc.Items 12363937447846096801
RfcFormUdp 11329883852327479780
RfcFormUdp.ResolutionFailure 18378110857088931876
RfcFormUdp.ResolutionForm 9045293590897593591
RfcFormUdpReading 9251474138910404044
RfcRefines 12502197480732097536
StackBoundary 14273101623589229228
Udp.Spec.EphemeralSpec 17915731207061923573
Udp.Spec.HostSpec 4332618452222522309
Udp.Spec.ProtoSpec 16425365195320850368
Udp.Spec.TunnelExt 17512423768250747231
UdpLayer.Effect.Group4 5308621608192190507
UdpLayer.Effect.Group6 14427375064328577323
UdpLayer.Inv.EveryUnicast 16902393256338719425
UdpLayer.Inv.Sim 3133827819846020529
UdpLayer.Lemmas.QueueEntries 16823760143894941676
UdpLayer.Lemmas.Rfc.Find 7898786189001799628
UdpLayer.Lemmas.Rfc.Octets 16837424796831656150
UdpLayer.Lemmas.Rfc.SendQueue 10965318329475037050
UdpLayer.Lemmas.Ring 1445248724190481302
UdpLayer.Lemmas.Sim.HeldRefusal 15233709005708908076
UdpLayer.Top.AddressList 2542106825189675832
UdpLayer.Top.Form.CommittedSource 10811679220294665182
UdpLayer.Top.Form.Configured 10123551622043311804
UdpLayer.Top.Form.LiveSettings 3417975001704103722
UdpLayer.Top.Form.Retained 14721337094154301188
UdpLayer.Top.HostAddress 2484448897780178333
UdpLayer.Top.Items 13778070000858121558
UdpLayer.Top.Join.ReportPullForm 14072641246775792227
UdpLayer.Top.ReceiveOldest 13140813160455259546
UdpLayer.Top.Settings 935359755743349329
WirePrelude 18155608018880453873
-/
#guard_msgs in
#statement_pin UdpLayerTop.receive_takes_oldest

/--
info: RfcFormUdp 11910383866759622032
RfcFormUdp.ResolutionFailure 18378110857088931876
RfcFormUdp.ResolutionForm 9281362986494282405
RfcRefines 6777693625888782628
StackBoundary 789871626480795914
Udp.Spec.EphemeralSpec 17915731207061923573
Udp.Spec.HostSpec 10128850090065479799
Udp.Spec.ProtoSpec 16425365195320850368
Udp.Spec.TunnelExt 17512423768250747231
UdpLayer.Effect.Group4 5308621608192190507
UdpLayer.Effect.Group6 14427375064328577323
UdpLayer.Inv.EveryUnicast 16902393256338719425
UdpLayer.Lemmas.Sim.HeldRefusal 15233709005708908076
UdpLayer.Top.AddressList 2542106825189675832
UdpLayer.Top.Form.CommittedSource 10811679220294665182
UdpLayer.Top.Form.Configured 3559555329616819718
UdpLayer.Top.Form.LiveSettings 3417975001704103722
UdpLayer.Top.Form.Retained 1488823423832051684
UdpLayer.Top.HostAddress 2484448897780178333
UdpLayer.Top.Items 13778070000858121558
UdpLayer.Top.Join.ReportPullForm 16637911362783375649
UdpLayer.Top.ReceiveStays 16712470254339089230
UdpLayer.Top.Settings 935359755743349329
WirePrelude 18155608018880453873
-/
#guard_msgs in
#statement_pin UdpLayerTop.receive_stays

/--
info: LayerRfc.Form 210907870681832293
LayerRfc.Items 9445108127637550196
RfcFormUdp 1657028078716938396
RfcFormUdp.ResolutionFailure 18378110857088931876
RfcFormUdp.ResolutionForm 9281362986494282405
RfcFormUdp.ResolutionReading 18334658584099487046
RfcFormUdpReading 9251474138910404044
RfcRefines 4522998074412949917
StackBoundary 15953874298446818798
Udp.Spec.EphemeralSpec 17915731207061923573
Udp.Spec.HostSpec 10128850090065479799
Udp.Spec.ProtoSpec 16425365195320850368
Udp.Spec.TunnelExt 17512423768250747231
UdpLayer.Effect.Check 10591510378424963340
UdpLayer.Effect.Group4 5308621608192190507
UdpLayer.Effect.Group6 14427375064328577323
UdpLayer.Effect.Held4 17973235233975038662
UdpLayer.Effect.Held6 3788222458352400181
UdpLayer.Effect.Holds 13904223035102575381
UdpLayer.Inv.EveryUnicast 16902393256338719425
UdpLayer.Lemmas.Sim.HeldRefusal 15233709005708908076
UdpLayer.Top.AddressList 2542106825189675832
UdpLayer.Top.Form.CommittedSource 10811679220294665182
UdpLayer.Top.Form.Configured 2846613794510057731
UdpLayer.Top.Form.LiveSettings 3417975001704103722
UdpLayer.Top.Form.Retained 7224897269884565400
UdpLayer.Top.HostAddress 2484448897780178333
UdpLayer.Top.Items 13553759618197034760
UdpLayer.Top.Join.ReportPullForm 17725830335549555849
UdpLayer.Top.Join.ReportPullReadback 10850938260999440732
UdpLayer.Top.SentSource 2259417082866579606
UdpLayer.Top.SentUnit 8537953649948438043
UdpLayer.Top.Settings 935359755743349329
WirePrelude 18155608018880453873
-/
#guard_msgs in
#statement_pin UdpLayerTop.sent_units_source_held

/--
info: LayerRfc.Form 210907870681832293
LayerRfc.Items 9445108127637550196
RfcFormUdp 1657028078716938396
RfcFormUdp.ResolutionFailure 18378110857088931876
RfcFormUdp.ResolutionForm 9281362986494282405
RfcFormUdp.ResolutionReading 18334658584099487046
RfcFormUdpReading 9251474138910404044
RfcRefines 4522998074412949917
StackBoundary 15953874298446818798
Udp.Spec.EphemeralSpec 17915731207061923573
Udp.Spec.HostSpec 10128850090065479799
Udp.Spec.ProtoSpec 16425365195320850368
Udp.Spec.TunnelExt 17512423768250747231
UdpLayer.Effect.Group4 5308621608192190507
UdpLayer.Effect.Group6 14427375064328577323
UdpLayer.Inv.EveryUnicast 16902393256338719425
UdpLayer.Lemmas.Sim.HeldRefusal 15233709005708908076
UdpLayer.Top.AddressList 2542106825189675832
UdpLayer.Top.Form.CommittedSource 10811679220294665182
UdpLayer.Top.Form.Configured 2846613794510057731
UdpLayer.Top.Form.LiveSettings 3417975001704103722
UdpLayer.Top.Form.Retained 7224897269884565400
UdpLayer.Top.HostAddress 2484448897780178333
UdpLayer.Top.Items 13553759618197034760
UdpLayer.Top.Join.ReportPullForm 17725830335549555849
UdpLayer.Top.Join.ReportPullReadback 10850938260999440732
UdpLayer.Top.SentUnit 2605869336168823375
UdpLayer.Top.Settings 935359755743349329
WirePrelude 18155608018880453873
-/
#guard_msgs in
#statement_pin UdpLayerTop.sent_units_as_asked
