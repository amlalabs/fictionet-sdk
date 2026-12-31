import DnsEngine.Top.Loaded.Answer
import DnsEngine.Top.Loaded.Errors
import DnsEngine.Top.Loaded.Given
import DnsEngine.Top.Loaded.Loads
import DnsEngine.Top.Loaded.OutOfRoom
import DnsEngine.Top.Loaded.Refused
import DnsEngine.Top.Loaded.Refuses
import DnsEngine.Top.Loaded.Replies
import DnsEngine.Top.Loaded.Returns
import DnsEngine.Top.Loaded.ServesAnswers
import DnsEngine.Top.Loaded.Stream
import DnsEngine.Top.Loaded.Truncated
import DnsEngine.Top.Loaded.TruncatedLength
import DnsName.Top.FromText
import StatementPin

/-! The pins of the statements about a DNS server that a program has loaded, and of the server that one of them is proved for: for each
file that has a part of their text, the hash of the definitions they rest on there, outside the translation of the Rust. A change to one of
them fails this file, and the new pin goes in with the commit that changes the text. -/

/--
info: Dns.Spec.Encode 1407680822421274666
Dns.Spec.ProtoSpec 112870267271399024
Dns.Spec.Satisfiable 17306409395897077189
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Inv.Responder.Run 11476553919079921320
DnsEngine.Top.Loaded.Answer 7125664920662098290
DnsEngine.Top.Loaded.Calls 14902367875677119322
-/
#guard_msgs in
#statement_pin DnsLoaded.AnswersWhatWasLoaded

/--
info: Dns.Spec.Encode 1407680822421274666
Dns.Spec.LastName 15093828076305363885
Dns.Spec.ProtoSpec 17172402653293737531
Dns.Spec.Referral 15345991262179494564
Dns.Spec.ResponderData 9082540859877097434
Dns.Spec.Run 15605390033911518284
Dns.Spec.Satisfiable 6446909106094969995
Dns.Spec.Wire 9617705930995756153
Dns.Spec.ZoneCutData 2863494973006813264
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Effect.Responder.Store.WriteData 12575606977834642237
DnsEngine.Inv.Responder.Allowed 484904042929685159
DnsEngine.Inv.Responder.RecordRR 16276318781648085412
DnsEngine.Inv.Responder.Run 9489336238960617290
DnsEngine.Top.Loaded.Calls 3100631081704999159
DnsEngine.Top.Loaded.Given 6623858636718377671
-/
#guard_msgs in
#statement_pin DnsLoaded.AnswersFromWhatWasLoaded

/--
info: Dns.Spec.Encode 1407680822421274666
Dns.Spec.LastName 15093828076305363885
Dns.Spec.ProtoSpec 17172402653293737531
Dns.Spec.Referral 15345991262179494564
Dns.Spec.ResponderData 9082540859877097434
Dns.Spec.Run 15605390033911518284
Dns.Spec.Satisfiable 6446909106094969995
Dns.Spec.Wire 9617705930995756153
Dns.Spec.ZoneCutData 2863494973006813264
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Effect.Responder.Store.WriteData 12575606977834642237
DnsEngine.Inv.Responder.Allowed 484904042929685159
DnsEngine.Inv.Responder.RecordRR 16276318781648085412
DnsEngine.Inv.Responder.Run 9489336238960617290
DnsEngine.Top.Loaded.Calls 3100631081704999159
DnsEngine.Top.Loaded.Errors 13293901272343952413
DnsEngine.Top.Loaded.Given 4613086683596388199
DnsEngine.Top.Loaded.Loop 2029847733509001957
-/
#guard_msgs in
#statement_pin DnsLoaded.ErrsForAReason

/--
info: Dns.Spec.Encode 1407680822421274666
Dns.Spec.LastName 15093828076305363885
Dns.Spec.ProtoSpec 17172402653293737531
Dns.Spec.Referral 15345991262179494564
Dns.Spec.ResponderData 9082540859877097434
Dns.Spec.Run 15605390033911518284
Dns.Spec.Satisfiable 6446909106094969995
Dns.Spec.Wire 9617705930995756153
Dns.Spec.ZoneCutData 2863494973006813264
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Effect.Responder.Store.WriteData 12575606977834642237
DnsEngine.Inv.Responder.Allowed 484904042929685159
DnsEngine.Inv.Responder.RecordRR 16276318781648085412
DnsEngine.Inv.Responder.Run 9489336238960617290
DnsEngine.Top.Loaded.Calls 3100631081704999159
DnsEngine.Top.Loaded.Errors 15403529562665140725
DnsEngine.Top.Loaded.Given 4613086683596388199
DnsEngine.Top.Loaded.Loop 2029847733509001957
DnsEngine.Top.Loaded.OutOfRoom 8407289504098632394
-/
#guard_msgs in
#statement_pin DnsLoaded.ErrsForLoopOrRoom

/--
info: Dns.Spec.ProtoSpec 7949162724659412165
Dns.Spec.ResponderData 9082540859877097434
Dns.Spec.Run 16677797097911267393
Dns.Spec.Satisfiable 6446909106094969995
Dns.Spec.Wire 9617705930995756153
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Effect.Responder.Store.WriteData 12575606977834642237
DnsEngine.Inv.Responder.Allowed 3520963274496034358
DnsEngine.Inv.Responder.RecordRR 16276318781648085412
DnsEngine.Inv.Responder.Run 9489336238960617290
DnsEngine.Top.Loaded.Calls 3100631081704999159
DnsEngine.Top.Loaded.Given 7930569157496128534
DnsEngine.Top.Loaded.Loop 13513755914903842498
DnsEngine.Top.Loaded.Stream 2025602055511622568
-/
#guard_msgs in
#statement_pin DnsLoaded.KeepsEveryQuery

/--
info: Dns.Spec.ProtoSpec 1439770830860714501
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Inv.Responder.Run 17355645823649211344
DnsEngine.Top.Loaded.Calls 16965347309441231302
DnsEngine.Top.Loaded.Returns 2644445489572251339
-/
#guard_msgs in
#statement_pin DnsLoaded.ReturnsFromEveryQuery

/--
info: Dns.Spec.ProtoSpec 1439770830860714501
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Inv.Responder.Run 17355645823649211344
DnsEngine.Top.Loaded.Calls 1405036381582917279
DnsEngine.Top.Loaded.Loads 12183475013507200066
DnsEngine.Top.Loaded.Returns 3220806622221257395
-/
#guard_msgs in
#statement_pin DnsLoaded.ReturnsFromEveryLoad

/--
info: Dns.Spec.Encode 1407680822421274666
Dns.Spec.LastName 15093828076305363885
Dns.Spec.ProtoSpec 12535128364861534539
Dns.Spec.Referral 15345991262179494564
Dns.Spec.ResponderData 9082540859877097434
Dns.Spec.Run 15605390033911518284
Dns.Spec.Satisfiable 6446909106094969995
Dns.Spec.Wire 9617705930995756153
Dns.Spec.ZoneCutData 2863494973006813264
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Effect.Responder.Store.WriteData 12575606977834642237
DnsEngine.Inv.Responder.Allowed 484904042929685159
DnsEngine.Inv.Responder.RecordRR 16276318781648085412
DnsEngine.Inv.Responder.Run 9489336238960617290
DnsEngine.Top.Loaded.Calls 3100631081704999159
DnsEngine.Top.Loaded.Given 4613086683596388199
DnsEngine.Top.Loaded.ServesAnswers 8256514660183626982
-/
#guard_msgs in
#statement_pin DnsLoaded.ServesWhatItAnswers

/--
info: Dns.Spec.Encode 1407680822421274666
Dns.Spec.ProtoSpec 8915966092132931755
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Inv.Responder.Run 17355645823649211344
DnsEngine.Top.Loaded.Calls 16965347309441231302
DnsEngine.Top.Loaded.Returns 3220806622221257395
DnsEngine.Top.Loaded.Truncated 9856214821329156350
-/
#guard_msgs in
#statement_pin DnsLoaded.TruncatesWhatItAnswers

/--
info: Dns.Spec.ProtoSpec 1439770830860714501
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Inv.Responder.Run 17355645823649211344
DnsEngine.Top.Loaded.Calls 16965347309441231302
DnsEngine.Top.Loaded.Returns 3220806622221257395
DnsEngine.Top.Loaded.TruncatedLength 6231869053845582135
-/
#guard_msgs in
#statement_pin DnsLoaded.TruncatesWithinTheQuery

/--
info: Dns.Spec.ProtoSpec 3076502293515511484
Dns.Spec.ResponderData 9082540859877097434
Dns.Spec.Satisfiable 6446909106094969995
Dns.Spec.Wire 9617705930995756153
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Effect.Responder.Store.WriteData 12575606977834642237
DnsEngine.Inv.Responder.RecordRR 16276318781648085412
DnsEngine.Inv.Responder.Run 9489336238960617290
DnsEngine.Top.Loaded.Calls 3289333303147540914
DnsEngine.Top.Loaded.Given 587276014594320187
DnsEngine.Top.Loaded.Refused 11284034057860421364
-/
#guard_msgs in
#statement_pin DnsLoaded.RefusedForAReason

/--
info: Dns.Spec.Encode 1407680822421274666
Dns.Spec.LastName 15093828076305363885
Dns.Spec.ProtoSpec 17172402653293737531
Dns.Spec.Referral 15345991262179494564
Dns.Spec.ResponderData 9082540859877097434
Dns.Spec.Run 15605390033911518284
Dns.Spec.Satisfiable 6446909106094969995
Dns.Spec.Wire 9617705930995756153
Dns.Spec.ZoneCutData 2863494973006813264
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Effect.Responder.Store.WriteData 12575606977834642237
DnsEngine.Inv.Responder.Allowed 484904042929685159
DnsEngine.Inv.Responder.RecordRR 16276318781648085412
DnsEngine.Inv.Responder.Run 9489336238960617290
DnsEngine.Top.Loaded.Calls 3100631081704999159
DnsEngine.Top.Loaded.Errors 4425475962608144835
DnsEngine.Top.Loaded.Given 4613086683596388199
DnsEngine.Top.Loaded.Refuses 16824207736553364250
-/
#guard_msgs in
#statement_pin DnsLoaded.RefusesWhatItDoesNotGive

/--
info: Dns.Spec.ProtoSpec 15824472854934379051
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Inv.Responder.Run 17355645823649211344
DnsEngine.Top.Loaded.Calls 16965347309441231302
DnsEngine.Top.Loaded.Replies 5627993351535497065
DnsEngine.Top.Loaded.Returns 3220806622221257395
DnsEngine.Top.Loaded.Stream 17540618826458733533
-/
#guard_msgs in
#statement_pin DnsLoaded.RepliesToEveryQuery

/--
info: DnsEngine.Top.Loaded.Calls 12569852778265477851
DnsEngine.Top.Loaded.Loads 7260674982882041389
-/
#guard_msgs in
#statement_pin DnsLoaded.engineInRust

/-! The statement about `Name::from_text`. -/

/--
info: Dns.Spec.NameText 142844304093522266
Dns.Spec.ProtoSpec 1439770830860714501
DnsName.Top.FromText 8314336103035143491
-/
#guard_msgs in
#statement_pin DnsName.Text.FromText
