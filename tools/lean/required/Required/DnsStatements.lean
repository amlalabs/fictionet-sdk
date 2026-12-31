import DnsEngine.Lemmas.Responder.Lookup.Start
import DnsEngine.Record.Responder.Given
import DnsEngine.Top.Loaded.Answer
import DnsEngine.Top.Loaded.Broken
import DnsEngine.Top.Loaded.BuildReturns
import DnsEngine.Top.Loaded.EngineBroken
import DnsEngine.Top.Loaded.EngineCounts
import DnsEngine.Top.Loaded.EngineErrors
import DnsEngine.Top.Loaded.EngineHandles
import DnsEngine.Top.Loaded.EngineRefuses
import DnsEngine.Top.Loaded.EngineReplies
import DnsEngine.Top.Loaded.EngineReturns
import DnsEngine.Top.Loaded.EngineServes
import DnsEngine.Top.Loaded.Errors
import DnsEngine.Top.Loaded.Explains
import DnsEngine.Top.Loaded.FromLoads
import DnsEngine.Top.Loaded.Given
import DnsEngine.Top.Loaded.Handles
import DnsEngine.Top.Loaded.Keeps
import DnsEngine.Top.Loaded.Loads
import DnsEngine.Top.Loaded.LoadsReturn
import DnsEngine.Top.Loaded.Missing
import DnsEngine.Top.Loaded.NothingOwed
import DnsEngine.Top.Loaded.OutOfRoom
import DnsEngine.Top.Loaded.Refused
import DnsEngine.Top.Loaded.Refuses
import DnsEngine.Top.Loaded.Replies
import DnsEngine.Top.Loaded.Reports
import DnsEngine.Top.Loaded.Returns
import DnsEngine.Top.Loaded.ServesAnswers
import DnsEngine.Top.Loaded.Stops
import DnsEngine.Top.Loaded.Stream
import DnsEngine.Top.Loaded.Truncated
import DnsEngine.Top.Loaded.TruncatedLength
import DnsEngine.Top.Loaded.Truncates
import DnsEngine.Top.Loaded.Witness
import DnsEngine.Top.Rate.Limits
import DnsEngine.Top.Rate.Meets
import DnsName.Top.FromText
import DnsName.Top.ReadsText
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
Dns.Spec.Run 9473506040294979732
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
info: Dns.Spec.ProtoSpec 1439770830860714501
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Inv.Responder.Run 17355645823649211344
DnsEngine.Top.Loaded.Calls 16965347309441231302
DnsEngine.Top.Loaded.Counts 12876627464953432265
DnsEngine.Top.Loaded.Given 2282812990608819948
-/
#guard_msgs in
#statement_pin DnsLoaded.CountsWhatIsThere

/--
info: Dns.Spec.Encode 1407680822421274666
Dns.Spec.LastName 15093828076305363885
Dns.Spec.ProtoSpec 17172402653293737531
Dns.Spec.Referral 15345991262179494564
Dns.Spec.ResponderData 9082540859877097434
Dns.Spec.Run 9473506040294979732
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
Dns.Spec.Run 9473506040294979732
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
Dns.Spec.Run 9473506040294979732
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
Dns.Spec.Run 9473506040294979732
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
DnsEngine.Top.Loaded.Replies 17329273375483309393
DnsEngine.Top.Loaded.Returns 3220806622221257395
DnsEngine.Top.Loaded.Stream 17540618826458733533
-/
#guard_msgs in
#statement_pin DnsLoaded.RepliesToEveryQuery

/--
info: Dns.Spec.ProtoSpec 5865602726146273429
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
DnsEngine.Top.Loaded.Reports 14114582798828147578
DnsEngine.Top.Loaded.Stream 8051135524835805446
-/
#guard_msgs in
#statement_pin DnsLoaded.ReportsWhatIsMissing

/--
info: Dns.Spec.ProtoSpec 1439770830860714501
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Inv.Responder.Run 17355645823649211344
DnsEngine.Top.Loaded.Calls 1405036381582917279
DnsEngine.Top.Loaded.Given 2282812990608819948
DnsEngine.Top.Loaded.Handles 17113340120330914928
-/
#guard_msgs in
#statement_pin DnsLoaded.TellsZonesApart

/--
info: Dns.Spec.ProtoSpec 11833602556951869105
Dns.Spec.ResponderData 9082540859877097434
Dns.Spec.Run 9057753950036523412
Dns.Spec.Satisfiable 6446909106094969995
Dns.Spec.Wire 9617705930995756153
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Effect.Responder.Store.WriteData 12575606977834642237
DnsEngine.Inv.Responder.RecordRR 16276318781648085412
DnsEngine.Inv.Responder.Run 9489336238960617290
DnsEngine.Top.Loaded.Broken 4812139749122039053
DnsEngine.Top.Loaded.Calls 3100631081704999159
DnsEngine.Top.Loaded.Given 7930569157496128534
-/
#guard_msgs in
#statement_pin DnsLoaded.SaysWhatIsWrong

/--
info: Dns.Spec.Encode 1407680822421274666
Dns.Spec.LastName 15093828076305363885
Dns.Spec.ProtoSpec 7536236479126930528
Dns.Spec.Referral 15345991262179494564
Dns.Spec.ResponderData 9082540859877097434
Dns.Spec.Run 9473506040294979732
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
DnsEngine.Top.Loaded.ServesAnswers 1475654226327902858
DnsEngine.Top.Loaded.Stops 203674857638083354
-/
#guard_msgs in
#statement_pin DnsLoaded.AsksForWhatItNeeds

/--
info: DnsEngine.Top.Loaded.Calls 12361372641404360991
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

/--
info: DnsEngine.Top.Rate.Limits 12671889760983528929
-/
#guard_msgs in
#statement_pin DnsRate.LimitsReplies

/-! The theorems themselves, each with what it asks: a premise that is added or changed fails its pin here. -/

/--
info: Dns.Spec.Encode 1407680822421274666
Dns.Spec.ProtoSpec 112870267271399024
Dns.Spec.Satisfiable 17306409395897077189
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Inv.Responder.Run 11476553919079921320
DnsEngine.Record.Responder.Arena 11832262712919782746
DnsEngine.Top.Loaded.Answer 7125664920662098290
DnsEngine.Top.Loaded.Calls 9817712340289621550
DnsEngine.Top.Loaded.Reply 6270598261932500857
-/
#guard_msgs in
#statement_pin DnsLoaded.engine_answers

/--
info: Dns.Spec.Encode 1407680822421274666
Dns.Spec.LastName 15093828076305363885
Dns.Spec.ProtoSpec 17172402653293737531
Dns.Spec.Referral 15345991262179494564
Dns.Spec.ResponderData 9082540859877097434
Dns.Spec.Run 9473506040294979732
Dns.Spec.Satisfiable 6446909106094969995
Dns.Spec.Wire 9617705930995756153
Dns.Spec.ZoneCutData 2863494973006813264
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Effect.Responder.Store.WriteData 12575606977834642237
DnsEngine.Inv.Responder.Allowed 484904042929685159
DnsEngine.Inv.Responder.RecordRR 16276318781648085412
DnsEngine.Inv.Responder.Run 9489336238960617290
DnsEngine.Record.Responder.Arena 11832262712919782746
DnsEngine.Top.Loaded.Calls 13432926123700852699
DnsEngine.Top.Loaded.FromLoads 2793978564604003879
DnsEngine.Top.Loaded.Given 6623858636718377671
-/
#guard_msgs in
#statement_pin DnsLoaded.engine_answers_from_loaded

/--
info: Dns.Spec.ProtoSpec 1439770830860714501
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Inv.Responder.Run 17355645823649211344
DnsEngine.Top.Loaded.Calls 6982329028509659146
DnsEngine.Top.Loaded.Counts 12876627464953432265
DnsEngine.Top.Loaded.EngineCounts 795311804581085453
DnsEngine.Top.Loaded.Given 2282812990608819948
-/
#guard_msgs in
#statement_pin DnsLoaded.engine_counts

/--
info: Dns.Spec.Encode 1407680822421274666
Dns.Spec.LastName 15093828076305363885
Dns.Spec.ProtoSpec 17172402653293737531
Dns.Spec.Referral 15345991262179494564
Dns.Spec.ResponderData 9082540859877097434
Dns.Spec.Run 9473506040294979732
Dns.Spec.Satisfiable 6446909106094969995
Dns.Spec.Wire 9617705930995756153
Dns.Spec.ZoneCutData 2863494973006813264
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Effect.Responder.Store.WriteData 12575606977834642237
DnsEngine.Inv.Responder.Allowed 484904042929685159
DnsEngine.Inv.Responder.RecordRR 16276318781648085412
DnsEngine.Inv.Responder.Run 9489336238960617290
DnsEngine.Record.Responder.Arena 11832262712919782746
DnsEngine.Top.Loaded.Calls 13432926123700852699
DnsEngine.Top.Loaded.EngineErrors 14266683734114355281
DnsEngine.Top.Loaded.Errors 13293901272343952413
DnsEngine.Top.Loaded.Given 4613086683596388199
DnsEngine.Top.Loaded.Loop 2029847733509001957
-/
#guard_msgs in
#statement_pin DnsLoaded.engine_errs

/--
info: Dns.Spec.Encode 1407680822421274666
Dns.Spec.LastName 15093828076305363885
Dns.Spec.ProtoSpec 17172402653293737531
Dns.Spec.Referral 15345991262179494564
Dns.Spec.ResponderData 9082540859877097434
Dns.Spec.Run 9473506040294979732
Dns.Spec.Satisfiable 6446909106094969995
Dns.Spec.Wire 9617705930995756153
Dns.Spec.ZoneCutData 2863494973006813264
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Effect.Responder.Store.WriteData 12575606977834642237
DnsEngine.Inv.Responder.Allowed 484904042929685159
DnsEngine.Inv.Responder.RecordRR 16276318781648085412
DnsEngine.Inv.Responder.Run 9489336238960617290
DnsEngine.Record.Responder.Arena 11832262712919782746
DnsEngine.Top.Loaded.Calls 13432926123700852699
DnsEngine.Top.Loaded.EngineErrors 8317318706145331177
DnsEngine.Top.Loaded.Errors 15403529562665140725
DnsEngine.Top.Loaded.Given 4613086683596388199
DnsEngine.Top.Loaded.Loop 2029847733509001957
DnsEngine.Top.Loaded.OutOfRoom 8407289504098632394
-/
#guard_msgs in
#statement_pin DnsLoaded.engine_errs_for_loop_or_room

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
DnsEngine.Record.Responder.Arena 11832262712919782746
DnsEngine.Top.Loaded.Calls 13432926123700852699
DnsEngine.Top.Loaded.Given 7930569157496128534
DnsEngine.Top.Loaded.Keeps 18144322904938950024
DnsEngine.Top.Loaded.Loop 13513755914903842498
DnsEngine.Top.Loaded.Stream 2025602055511622568
-/
#guard_msgs in
#statement_pin DnsLoaded.engine_keeps

/--
info: Dns.Spec.ProtoSpec 3076502293515511484
Dns.Spec.ResponderData 9082540859877097434
Dns.Spec.Satisfiable 6446909106094969995
Dns.Spec.Wire 9617705930995756153
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Effect.Responder.Store.WriteData 12575606977834642237
DnsEngine.Inv.Responder.RecordRR 16276318781648085412
DnsEngine.Inv.Responder.Run 9489336238960617290
DnsEngine.Record.Responder.Arena 11832262712919782746
DnsEngine.Top.Loaded.Calls 8709763772769374002
DnsEngine.Top.Loaded.Explains 4149002115187624944
DnsEngine.Top.Loaded.Given 587276014594320187
DnsEngine.Top.Loaded.Refused 11284034057860421364
-/
#guard_msgs in
#statement_pin DnsLoaded.engine_refuses_for_a_reason

/--
info: Dns.Spec.Encode 1407680822421274666
Dns.Spec.LastName 15093828076305363885
Dns.Spec.ProtoSpec 17172402653293737531
Dns.Spec.Referral 15345991262179494564
Dns.Spec.ResponderData 9082540859877097434
Dns.Spec.Run 9473506040294979732
Dns.Spec.Satisfiable 6446909106094969995
Dns.Spec.Wire 9617705930995756153
Dns.Spec.ZoneCutData 2863494973006813264
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Effect.Responder.Store.WriteData 12575606977834642237
DnsEngine.Inv.Responder.Allowed 484904042929685159
DnsEngine.Inv.Responder.RecordRR 16276318781648085412
DnsEngine.Inv.Responder.Run 9489336238960617290
DnsEngine.Record.Responder.Arena 11832262712919782746
DnsEngine.Top.Loaded.Calls 13432926123700852699
DnsEngine.Top.Loaded.EngineRefuses 5481216952088901790
DnsEngine.Top.Loaded.Errors 4425475962608144835
DnsEngine.Top.Loaded.Given 4613086683596388199
DnsEngine.Top.Loaded.Refuses 16824207736553364250
-/
#guard_msgs in
#statement_pin DnsLoaded.engine_refuses_what_it_does_not_give

/--
info: Dns.Spec.ProtoSpec 15824472854934379051
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Inv.Responder.Run 17355645823649211344
DnsEngine.Record.Responder.Arena 11832262712919782746
DnsEngine.Top.Loaded.Calls 6982329028509659146
DnsEngine.Top.Loaded.EngineReplies 17609991254363211736
DnsEngine.Top.Loaded.Replies 17329273375483309393
DnsEngine.Top.Loaded.Returns 3220806622221257395
DnsEngine.Top.Loaded.Stream 17540618826458733533
-/
#guard_msgs in
#statement_pin DnsLoaded.engine_replies

/--
info: Dns.Spec.ProtoSpec 5865602726146273429
Dns.Spec.ResponderData 9082540859877097434
Dns.Spec.Run 16677797097911267393
Dns.Spec.Satisfiable 6446909106094969995
Dns.Spec.Wire 9617705930995756153
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Effect.Responder.Store.WriteData 12575606977834642237
DnsEngine.Inv.Responder.Allowed 3520963274496034358
DnsEngine.Inv.Responder.RecordRR 16276318781648085412
DnsEngine.Inv.Responder.Run 9489336238960617290
DnsEngine.Record.Responder.Arena 11832262712919782746
DnsEngine.Top.Loaded.Calls 13432926123700852699
DnsEngine.Top.Loaded.Given 7930569157496128534
DnsEngine.Top.Loaded.Loop 13513755914903842498
DnsEngine.Top.Loaded.Missing 12288543626159867082
DnsEngine.Top.Loaded.Reports 14114582798828147578
DnsEngine.Top.Loaded.Stream 8051135524835805446
-/
#guard_msgs in
#statement_pin DnsLoaded.engine_reports_what_is_missing

/--
info: Dns.Spec.ProtoSpec 1439770830860714501
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Inv.Responder.Run 17355645823649211344
DnsEngine.Record.Responder.Arena 11832262712919782746
DnsEngine.Top.Loaded.Calls 12361372641404360991
DnsEngine.Top.Loaded.EngineHandles 3159505277098051695
DnsEngine.Top.Loaded.Given 2282812990608819948
DnsEngine.Top.Loaded.Handles 17113340120330914928
-/
#guard_msgs in
#statement_pin DnsLoaded.engine_tells_zones_apart

/--
info: Dns.Spec.ProtoSpec 11833602556951869105
Dns.Spec.ResponderData 9082540859877097434
Dns.Spec.Run 9057753950036523412
Dns.Spec.Satisfiable 6446909106094969995
Dns.Spec.Wire 9617705930995756153
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Effect.Responder.Store.WriteData 12575606977834642237
DnsEngine.Inv.Responder.RecordRR 16276318781648085412
DnsEngine.Inv.Responder.Run 9489336238960617290
DnsEngine.Record.Responder.Arena 11832262712919782746
DnsEngine.Top.Loaded.Broken 4812139749122039053
DnsEngine.Top.Loaded.Calls 13432926123700852699
DnsEngine.Top.Loaded.EngineBroken 2166140448092765260
DnsEngine.Top.Loaded.Given 7930569157496128534
-/
#guard_msgs in
#statement_pin DnsLoaded.engine_says_what_is_wrong

/--
info: Dns.Spec.Encode 1407680822421274666
Dns.Spec.LastName 15093828076305363885
Dns.Spec.ProtoSpec 7536236479126930528
Dns.Spec.Referral 15345991262179494564
Dns.Spec.ResponderData 9082540859877097434
Dns.Spec.Run 9473506040294979732
Dns.Spec.Satisfiable 6446909106094969995
Dns.Spec.Wire 9617705930995756153
Dns.Spec.ZoneCutData 2863494973006813264
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Effect.Responder.Store.WriteData 12575606977834642237
DnsEngine.Inv.Responder.Allowed 484904042929685159
DnsEngine.Inv.Responder.RecordRR 16276318781648085412
DnsEngine.Inv.Responder.Run 9489336238960617290
DnsEngine.Record.Responder.Arena 11832262712919782746
DnsEngine.Top.Loaded.Calls 13432926123700852699
DnsEngine.Top.Loaded.EngineServes 12614292944153472444
DnsEngine.Top.Loaded.Given 4613086683596388199
DnsEngine.Top.Loaded.ServesAnswers 1475654226327902858
DnsEngine.Top.Loaded.Stops 203674857638083354
-/
#guard_msgs in
#statement_pin DnsLoaded.engine_asks_for_what_it_needs

/--
info: Dns.Spec.ProtoSpec 1439770830860714501
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Inv.Responder.Run 17355645823649211344
DnsEngine.Record.Responder.Arena 11832262712919782746
DnsEngine.Top.Loaded.Calls 6982329028509659146
DnsEngine.Top.Loaded.EngineReturns 7971893062537813771
DnsEngine.Top.Loaded.Returns 2644445489572251339
-/
#guard_msgs in
#statement_pin DnsLoaded.engine_returns

/--
info: Dns.Spec.Encode 1407680822421274666
Dns.Spec.LastName 15093828076305363885
Dns.Spec.ProtoSpec 12535128364861534539
Dns.Spec.Referral 15345991262179494564
Dns.Spec.ResponderData 9082540859877097434
Dns.Spec.Run 9473506040294979732
Dns.Spec.Satisfiable 6446909106094969995
Dns.Spec.Wire 9617705930995756153
Dns.Spec.ZoneCutData 2863494973006813264
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Effect.Responder.Store.WriteData 12575606977834642237
DnsEngine.Inv.Responder.Allowed 484904042929685159
DnsEngine.Inv.Responder.RecordRR 16276318781648085412
DnsEngine.Inv.Responder.Run 9489336238960617290
DnsEngine.Record.Responder.Arena 11832262712919782746
DnsEngine.Top.Loaded.Calls 13432926123700852699
DnsEngine.Top.Loaded.EngineServes 8765861049034775832
DnsEngine.Top.Loaded.Given 4613086683596388199
DnsEngine.Top.Loaded.ServesAnswers 8256514660183626982
-/
#guard_msgs in
#statement_pin DnsLoaded.engine_serves_what_it_answers

/--
info: Dns.Spec.ProtoSpec 1439770830860714501
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Inv.Responder.Run 17355645823649211344
DnsEngine.Record.Responder.Arena 11832262712919782746
DnsEngine.Top.Loaded.Calls 12361372641404360991
DnsEngine.Top.Loaded.Loads 2045366613676681336
DnsEngine.Top.Loaded.LoadsReturn 10136691403230187632
DnsEngine.Top.Loaded.Returns 3220806622221257395
-/
#guard_msgs in
#statement_pin DnsLoaded.engine_loads

/--
info: Dns.Spec.Encode 1407680822421274666
Dns.Spec.ProtoSpec 8915966092132931755
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Inv.Responder.Run 17355645823649211344
DnsEngine.Record.Responder.Arena 11832262712919782746
DnsEngine.Top.Loaded.Calls 6982329028509659146
DnsEngine.Top.Loaded.Returns 3220806622221257395
DnsEngine.Top.Loaded.Truncated 9856214821329156350
DnsEngine.Top.Loaded.Truncates 9827635163116199415
-/
#guard_msgs in
#statement_pin DnsLoaded.engine_truncates

/--
info: Dns.Spec.ProtoSpec 1439770830860714501
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Inv.Responder.Run 17355645823649211344
DnsEngine.Top.Loaded.Calls 6982329028509659146
DnsEngine.Top.Loaded.Returns 3220806622221257395
DnsEngine.Top.Loaded.TruncatedLength 6231869053845582135
DnsEngine.Top.Loaded.Truncates 10760723634819236620
-/
#guard_msgs in
#statement_pin DnsLoaded.engine_truncates_within

/--
info: DnsEngine.Record.Responder.Arena 11832262712919782746
DnsEngine.Top.Loaded.BuildReturns 4177344300141926254
-/
#guard_msgs in
#statement_pin DnsLoaded.build_in_returns

/--
info: Dns.Spec.LastName 15093828076305363885
Dns.Spec.ProtoSpec 13912551818070163548
Dns.Spec.Referral 15345991262179494564
Dns.Spec.Run 7725406129135473142
Dns.Spec.ZoneCutData 2863494973006813264
DnsEngine.Inv.Responder.Allowed 9429082884403608095
DnsEngine.Lemmas.Responder.Lookup.Chain.OneAlias 12676344128643005074
DnsEngine.Lemmas.Responder.Store.Inv 18256585874251299584
DnsEngine.Top.Loaded.Errors 15759809357267766746
DnsEngine.Top.Loaded.Loop 2029847733509001957
DnsEngine.Top.Loaded.NothingOwed 11953027744052004367
-/
#guard_msgs in
#statement_pin DnsLoaded.nothing_owed

/--
info: Dns.Spec.ProtoSpec 17408316387472136405
Dns.Spec.ResponderData 9019441585503788216
Dns.Spec.Satisfiable 6446909106094969995
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Inv.Responder.Allowed 6830222327893522217
DnsEngine.Inv.Responder.Run 9606865476835524342
DnsEngine.Lemmas.Responder.Lookup.Chain.OneAlias 12676344128643005074
DnsEngine.Lemmas.Responder.Store.Inv 18256585874251299584
DnsEngine.Record.Responder.Arena 11832262712919782746
DnsEngine.Top.Loaded.Calls 12361372641404360991
DnsEngine.Top.Loaded.Given 2282812990608819948
DnsEngine.Top.Loaded.NothingOwed 15897997069705547650
-/
#guard_msgs in
#statement_pin DnsLoaded.well_kept

/--
info: Dns.Spec.Encode 1407680822421274666
Dns.Spec.ProtoSpec 17700514188937330688
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Inv.Responder.Run 11476553919079921320
DnsEngine.Record.Build 13058576148176930246
DnsEngine.Top.Loaded.Answer 9031554241940013580
DnsEngine.Top.Loaded.Calls 9817712340289621550
DnsEngine.Top.Loaded.Example 1124157933569657860
DnsEngine.Top.Loaded.Witness 11237315716869053405
-/
#guard_msgs in
#statement_pin DnsLoaded.Witness.answered

/--
info: Dns.Spec.ProtoSpec 5026722180742908235
Dns.Spec.ResponderData 12877726576252864429
Dns.Spec.Satisfiable 6446909106094969995
Dns.Spec.Wire 11326707888650338720
DnsEngine.Effect.Responder.Resolve.Lookup 185465149908024849
DnsEngine.Effect.Responder.Store.DataClass 17692270562700577192
DnsEngine.Inv.Responder.Run 3167756224576867600
DnsEngine.Lemmas.Responder.Echoed 12200425607836978137
DnsEngine.Lemmas.Responder.Lookup 5926273733471723987
DnsEngine.Lemmas.Responder.Lookup.Frame.Stage 1278549585359026772
DnsEngine.Lemmas.Responder.Lookup.Start 15301214195220547740
DnsEngine.Lemmas.Responder.Store.Inv 11340224520276128464
DnsEngine.Lemmas.Responder.Store.ZoneShare 2003159105675565682
DnsEngine.Record.Build 12020511566234948432
DnsEngine.Record.Responder.Arena 11832262712919782746
-/
#guard_msgs in
#statement_pin DnsResponderLookupDone.QuestionTaken.any_tries_every_type

/--
info: Dns.Spec.NameText 142844304093522266
Dns.Spec.ProtoSpec 1439770830860714501
DnsName.Top.FromText 8314336103035143491
DnsName.Top.ReadsText 5796539207317331219
-/
#guard_msgs in
#statement_pin DnsName.Text.from_text

/--
info: DnsEngine.Record.Responder.Arena 5291432709762058162
DnsEngine.Top.Rate.Limits 14418921480805260088
DnsEngine.Top.Rate.Meets 8106858174573441452
-/
#guard_msgs in
#statement_pin DnsRate.engine_limitsReplies

/--
info: DnsEngine.Record.Responder.Arena 5291432709762058162
DnsEngine.Record.Responder.Given 5028810120946824658
-/
#guard_msgs in
#statement_pin DnsResponderArena.array_lawful

/--
info: DnsEngine.Record.Responder.Arena 5291432709762058162
DnsEngine.Record.Responder.Given 12285798077142275654
-/
#guard_msgs in
#statement_pin DnsResponderArena.vec_lawful

/--
info: DnsEngine.Record.Responder.Arena 5291432709762058162
DnsEngine.Record.Responder.Given 10718961248466299627
-/
#guard_msgs in
#statement_pin DnsResponderArena.mutSlice_lawful
