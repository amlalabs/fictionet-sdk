import IpLayer.Top.Rfc.Reasm6Delivers
import IpLayer.Top.Runs.SentTwice
import StatementPin

/-! The statement pins of the IP layer: for each statement, and for each file that has a part of its text, the hash of the
definitions it rests on there, outside the translation of the Rust. A change to one of them fails this file, and the new
pin goes in with the commit that changes the text. -/

/--
info: Endpoints 3208451612632724505
Endpoints.Ipv4Id 9517740564829084043
Ip.Spec.HostPaths 10231906113242329438
Ip.Spec.HostRules 17373921817552637713
Ip.Spec.IcmpErrorKinds 10484369190087321067
Ip.Spec.Identification4 924229892881319525
Ip.Spec.Identification6 8695737929923216703
Ip.Spec.ProtoSpec 5397807828938676286
Ip.Spec.SendPolicy 3410596832060143434
Ip.Spec.Transport 7432046349816754886
Ip.Spec.WireSpec 13100414490644036641
IpLayer.Top.Rfc.IpMeetsRfcAux 1538562994606899254
IpLayer.Top.Rfc.Reasm6Delivers 5791019373736389249
LayerRfc.Form 8369752706388573354
LayerRfc.Items 15767755387944455379
RfcFormIpHost 3658914595201253536
RfcFormIpHost.Pmtu4 5740387523884133257
RfcFormIpHost.State 10541060812472236746
RfcFormIpHostAnyIds4 6589161656846951900
RfcFormIpHostDraws4 4236180344412673740
RfcFormIpReading 17236194333065345659
RfcRefines 9823237689947494023
StackBoundary 11261765725936151779
StorageLaws 2801115541096138724
WirePrelude 13251195220214442266
-/
#guard_msgs in
#statement_pin IpLayerTop.ip_meets_rfc

/--
info: Endpoints 3208451612632724505
Endpoints.Ipv4Id 9517740564829084043
Ip.Spec.HostPaths 10231906113242329438
Ip.Spec.HostRules 17373921817552637713
Ip.Spec.IcmpErrorKinds 10484369190087321067
Ip.Spec.Identification4 924229892881319525
Ip.Spec.Identification6 8695737929923216703
Ip.Spec.Multicast 18380745608623266065
Ip.Spec.Multicast.Part1 7802647556210251311
Ip.Spec.ProtoSpec 5397807828938676286
Ip.Spec.Routing 15897703745782564164
Ip.Spec.SendPolicy 3410596832060143434
Ip.Spec.Transport 7432046349816754886
Ip.Spec.WireSpec 13100414490644036641
IpLayer.Lemmas.Host.BroadcastHop4 56285942432001733
IpLayer.Lemmas.Host.IsDirect4 10057201686469707106
IpLayer.Lemmas.Host.IsDirect4Loop 11243790650615045134
IpLayer.Lemmas.Host.StaticHop4 12252036746196164555
IpLayer.Lemmas.Host.TakenSource4 2214759181726192003
IpLayer.Lemmas.Wire 17994482037886438931
IpLayer.Top.Form.AdmissionView 16344631594823363953
IpLayer.Top.Form.Broadcast4 13464610470656325989
IpLayer.Top.Form.Commit 3850001197168642034
IpLayer.Top.Form.Defaults 744082767442442589
IpLayer.Top.Form.Draws4 12795544191406086259
IpLayer.Top.Form.EndOwes4 7326651377652058694
IpLayer.Top.Form.EvolvedStep 682161835350637527
IpLayer.Top.Form.FirstHop 12186252822034026728
IpLayer.Top.Form.Groups 7656045789192769889
IpLayer.Top.Form.InHost 12208871975647237641
IpLayer.Top.Form.Redirect4 12181734331741760932
IpLayer.Top.Form.Reported 15544455555274470552
IpLayer.Top.Form.Rfc 14307952170798522401
IpLayer.Top.Form.SelectRoute 14910414315826387052
IpLayer.Top.Form.Settings 3139777204853326410
IpLayer.Top.Form.State 4701896553099750701
IpLayer.Top.Form.Taken 14748389069444561040
IpLayer.Top.HostReading 6760268256921385620
IpLayer.Top.HostSettings 3629349984268080391
IpLayer.Top.Runs.SentTwice 6502678950990282316
RfcFormIpHost 3658914595201253536
RfcFormIpHost.Pmtu4 5740387523884133257
RfcFormIpHost.State 9129924080631442007
RfcFormIpHostDraws4 17332948889462167169
RfcFormIpReading 380361769705200512
RfcRefines 5039385282887494230
StackBoundary 12282304837124141206
WirePrelude 13251195220214442266
-/
#guard_msgs in
#statement_pin IpLayerTop.SentTwice.countedIds4_refuses_twice
