import LayerLinkAcceptance.InUseShipped
import LayerLinkAcceptance.InstallShipped
import LayerLinkAcceptance.LearnShipped
import StatementPin

/-! The statement pins of the Link layer: for each statement, and for each file that has a part of its text, the hash of the
definitions it rests on there, outside the translation of the Rust. A change to one of them fails this file, and the new
pin goes in with the commit that changes the text. -/

/--
info: CallTime 11396238558034782148
LayerLinkAcceptance.Calls 2178879319145858319
LayerLinkAcceptance.InUse 14026244117003272826
LayerLinkAcceptance.InUseShipped 13310611126485842633
LayerRfc.Form 8369752706388573354
LayerRfc.Items 14464241584339073237
Link.Spec.ArpStation 15592879743822271548
Link.Spec.ArpTable 3025662461657327260
Link.Spec.Core 13955663919962830554
Link.Spec.HostRules 2360755232337622660
Link.Spec.Interface 1525966146685707481
Link.Spec.NdHost 190848382570042879
Link.Spec.Wire 11749062046679367933
Link.Spec.Wire.NoVlan 1111731513047887366
LinkLayer.Effect.ForgetFailure 10764166190912018683
LinkLayer.Inv.State.NewTick.Step 7861548834148295639
LinkLayer.Lemmas.Driven.Broadcasts 1223479944648940980
LinkLayer.Lemmas.Octets 12421297389511129655
LinkLayer.Top.ArpReads 15820787305088550781
LinkLayer.Top.Deps.Crossed 4235331773081552231
LinkLayer.Top.Form.Broadcasts 10154608601501972898
LinkLayer.Top.Form.Requests 16997828014148756153
LinkLayer.Top.Form.Rule 1960922545294956403
LinkLayer.Top.Form.Station 13744217429413494395
LinkLayer.Top.Learned 3019048774410871798
LinkLayer.Top.Places 16701306428954004759
LinkLayer.Top.StationAddress 2644779382484273909
RfcFormLinkCalls.Events 9571352552517960939
RfcFormLinkCalls.Memory 1779766958197460865
RfcFormLinkCalls.State 8588783304261020679
RfcFormLinkCalls.Step 6999597065388930331
RfcFormLinkCalls.Taught 12499091906877009631
RfcFormLinkReading 16005459002560546761
RfcFormLinkStation 10896361743096609821
RfcRefines 9823237689947494023
StackBoundary 5990384164226214221
StorageLaws 2801115541096138724
WirePrelude 8682289981323848320
-/
#guard_msgs in
#statement_pin LinkInUse.meets_shipped

/--
info: CallTime 11396238558034782148
LayerLinkAcceptance.Calls 12733287671642508826
LayerLinkAcceptance.Install 17460748322764713149
LayerLinkAcceptance.InstallShipped 7962555296523135079
RfcFormLinkCalls.Memory 1194448997830135860
StorageLaws 2801115541096138724
-/
#guard_msgs in
#statement_pin LinkInstall.installRule_shipped

/--
info: CallTime 11396238558034782148
LayerLinkAcceptance.Calls 12733287671642508826
LayerLinkAcceptance.Learn 7555940710048250315
LayerLinkAcceptance.LearnShipped 10405695108073331421
LinkLayer.Effect.ForgetFailure 10764166190912018683
LinkLayer.Top.Learned 3019048774410871798
RfcFormLinkCalls.Memory 1779766958197460865
RfcFormLinkReading 603344019658529579
StorageLaws 2801115541096138724
-/
#guard_msgs in
#statement_pin LinkLearn.learnRule_shipped
