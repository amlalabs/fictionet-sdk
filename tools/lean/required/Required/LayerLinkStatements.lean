import LayerLinkAcceptance.InUseShipped
import LayerLinkAcceptance.InstallShipped
import LayerLinkAcceptance.LearnShipped
import StatementPin

/-! The statement pins of the Link layer: for each statement, and for each file that has a part of its text, the hash of the
definitions it rests on there, outside the translation of the Rust. A change to one of them fails this file, and the new
pin goes in with the commit that changes the text. -/

/--
info: CallTime 11396238558034782148
LayerLinkAcceptance.Calls 17503234827510363194
LayerLinkAcceptance.InUse 11134287385426972740
LayerLinkAcceptance.InUseShipped 13310611126485842633
LayerRfc.Form 8369752706388573354
LayerRfc.Items 14464241584339073237
Link.Spec.Core 13955663919962830554
Link.Spec.HostRules 1587427539624311652
Link.Spec.Interface 1525966146685707481
Link.Spec.NdHost 190848382570042879
Link.Spec.Wire 11749062046679367933
Link.Spec.Wire.NoVlan 1111731513047887366
LinkLayer.Effect.ForgetFailure 14150567860293802423
LinkLayer.Lemmas.Driven.Broadcasts 1223479944648940980
LinkLayer.Lemmas.Octets 12421297389511129655
LinkLayer.Top.Deps.Crossed 4235331773081552231
LinkLayer.Top.Form.Broadcasts 10154608601501972898
LinkLayer.Top.Form.Requests 16997828014148756153
LinkLayer.Top.Form.Rule 1960922545294956403
LinkLayer.Top.Form.Station 7223902292782521839
LinkLayer.Top.Learned 3738253438134194642
LinkLayer.Top.StationAddress 2644779382484273909
RfcFormLinkCalls.Events 14467921045347726295
RfcFormLinkCalls.Memory 1779766958197460865
RfcFormLinkCalls.State 8485240364358717237
RfcFormLinkCalls.Step 15210452048801579434
RfcFormLinkReading 9472727260940435080
RfcFormLinkStation 16470787428265433295
RfcRefines 9823237689947494023
StackBoundary 5990384164226214221
StorageLaws 2801115541096138724
WirePrelude 8682289981323848320
-/
#guard_msgs in
#statement_pin LinkInUse.meets_shipped

/--
info: CallTime 11396238558034782148
LayerLinkAcceptance.Calls 14720281526951769114
LayerLinkAcceptance.Install 17460748322764713149
LayerLinkAcceptance.InstallShipped 7962555296523135079
RfcFormLinkCalls.Memory 1194448997830135860
StorageLaws 2801115541096138724
-/
#guard_msgs in
#statement_pin LinkInstall.installRule_shipped

/--
info: CallTime 11396238558034782148
LayerLinkAcceptance.Calls 14720281526951769114
LayerLinkAcceptance.Learn 12313367179356525665
LayerLinkAcceptance.LearnShipped 10405695108073331421
LinkLayer.Effect.ForgetFailure 14150567860293802423
LinkLayer.Top.Learned 3738253438134194642
RfcFormLinkCalls.Memory 1779766958197460865
RfcFormLinkReading 603344019658529579
StorageLaws 2801115541096138724
-/
#guard_msgs in
#statement_pin LinkLearn.learnRule_shipped
