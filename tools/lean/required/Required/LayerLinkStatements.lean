import LayerLinkAcceptance.InUseShipped
import LayerLinkAcceptance.InstallShipped
import LayerLinkAcceptance.LearnShipped
import StatementPin

/-! The statement pins of the Link layer: for each statement, and for each file that has a part of its text, the hash of the
definitions it rests on there, outside the translation of the Rust. A change to one of them fails this file, and the new
pin goes in with the commit that changes the text. -/

/--
info: CallTime 11396238558034782148
LayerLinkAcceptance.Calls 315129884915745081
LayerLinkAcceptance.InUse 7222909219776849060
LayerLinkAcceptance.InUseShipped 16648524702294130689
LayerRfc.Form 8369752706388573354
LayerRfc.Items 14464241584339073237
Link.Spec.Core 13955663919962830554
Link.Spec.HostRules 1587427539624311652
Link.Spec.Interface 1525966146685707481
Link.Spec.NdHost 190848382570042879
Link.Spec.Wire 11749062046679367933
Link.Spec.Wire.NoVlan 1111731513047887366
LinkLayer.Effect.ForgetFailure 14150567860293802423
LinkLayer.Inv.State.Memory 12002160019594967246
LinkLayer.Inv.State.Ring 11714128227475128776
LinkLayer.Lemmas.Driven.Broadcasts 1223479944648940980
LinkLayer.Top.Deps.Crossed 4235331773081552231
LinkLayer.Top.Form.Address 8579743631941802221
LinkLayer.Top.Form.Broadcasts 10154608601501972898
LinkLayer.Top.Form.Rule 2372132719863765822
LinkLayer.Top.Form.Station 7223902292782521839
LinkLayer.Top.Learned 1698186478741338737
LinkLayer.Top.StationAddress 2644779382484273909
RfcFormLinkCalls.Events 14467921045347726295
RfcFormLinkCalls.State 8485240364358717237
RfcFormLinkCalls.Step 15210452048801579434
RfcFormLinkReading 76539168861484980
RfcFormLinkStation 16470787428265433295
RfcRefines 9823237689947494023
StackBoundary 5990384164226214221
WirePrelude 8682289981323848320
-/
#guard_msgs in
#statement_pin LinkInUse.meets_shipped

/--
info: CallTime 11396238558034782148
LayerLinkAcceptance.Calls 2232841555398279913
LayerLinkAcceptance.Install 14293484407929443524
LayerLinkAcceptance.InstallShipped 15228713466346695348
LinkLayer.Inv.State.Memory 15424889828637563997
-/
#guard_msgs in
#statement_pin LinkInstall.installRule_shipped

/--
info: CallTime 11396238558034782148
LayerLinkAcceptance.Calls 2232841555398279913
LayerLinkAcceptance.Learn 6470981299002157911
LayerLinkAcceptance.LearnShipped 2312458251082027253
LinkLayer.Effect.ForgetFailure 14150567860293802423
LinkLayer.Inv.State.Memory 15424889828637563997
LinkLayer.Top.Learned 1698186478741338737
-/
#guard_msgs in
#statement_pin LinkLearn.learnRule_shipped
