import DnsEngine.Top.Loaded.Answer
import DnsEngine.Top.Loaded.Given
import DnsEngine.Top.Loaded.Loads
import DnsEngine.Top.Loaded.Returns
import DnsEngine.Top.Loaded.Stream
import DnsEngine.Top.Loaded.Truncated
import StatementPin

/-! The pins of the six statements about a DNS server that a program has loaded, and of the server that one of them is proved for: for each
file that has a part of their text, the hash of the definitions they rest on there, outside the translation of the Rust. A change to one of
them fails this file, and the new pin goes in with the commit that changes the text. -/

/--
info: Dns.Spec.Encode 1407680822421274666
Dns.Spec.ProtoSpec 112870267271399024
Dns.Spec.Satisfiable 17306409395897077189
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Inv.Responder.Run 11476553919079921320
DnsEngine.Top.Loaded.Answer 7125664920662098290
DnsEngine.Top.Loaded.Calls 512548182439534083
-/
#guard_msgs in
#statement_pin DnsLoaded.AnswersWhatWasLoaded

/--
info: Dns.Spec.Encode 1407680822421274666
Dns.Spec.ProtoSpec 6940998310443461752
Dns.Spec.ResponderData 13403724975640120912
Dns.Spec.Run 17545941001205584073
Dns.Spec.Satisfiable 6446909106094969995
Dns.Spec.Wire 9617705930995756153
Dns.Spec.ZoneCutData 2863494973006813264
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Effect.Responder.Store.WriteData 12575606977834642237
DnsEngine.Inv.Responder.Allowed 484904042929685159
DnsEngine.Inv.Responder.RecordRR 16276318781648085412
DnsEngine.Inv.Responder.Run 9489336238960617290
DnsEngine.Top.Loaded.Calls 5749039560316197705
DnsEngine.Top.Loaded.Given 6640758711170453145
-/
#guard_msgs in
#statement_pin DnsLoaded.AnswersFromWhatWasLoaded

/--
info: Dns.Spec.ProtoSpec 11361387064437136307
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Inv.Responder.Run 7218642837714860177
DnsEngine.Top.Loaded.Calls 512548182439534083
DnsEngine.Top.Loaded.Stream 15109026585718511723
-/
#guard_msgs in
#statement_pin DnsLoaded.KeepsEveryQuery

/--
info: Dns.Spec.ProtoSpec 1439770830860714501
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Inv.Responder.Run 17355645823649211344
DnsEngine.Top.Loaded.Calls 3021734487279216972
DnsEngine.Top.Loaded.Returns 18153714352683421463
-/
#guard_msgs in
#statement_pin DnsLoaded.ReturnsFromEveryQuery

/--
info: Dns.Spec.ProtoSpec 1439770830860714501
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Inv.Responder.Run 17355645823649211344
DnsEngine.Top.Loaded.Calls 5479784118295953465
DnsEngine.Top.Loaded.Loads 12183475013507200066
DnsEngine.Top.Loaded.Returns 9545611122237633159
-/
#guard_msgs in
#statement_pin DnsLoaded.ReturnsFromEveryLoad

/--
info: Dns.Spec.Encode 1407680822421274666
Dns.Spec.ProtoSpec 6693688568846478912
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Inv.Responder.Run 17355645823649211344
DnsEngine.Top.Loaded.Calls 3021734487279216972
DnsEngine.Top.Loaded.Returns 9545611122237633159
DnsEngine.Top.Loaded.Truncated 11408827382082357268
-/
#guard_msgs in
#statement_pin DnsLoaded.TruncatesWhatItAnswers

/--
info: DnsEngine.Top.Loaded.Calls 16257754372634516480
DnsEngine.Top.Loaded.Loads 3479145193004143227
-/
#guard_msgs in
#statement_pin DnsLoaded.engineInRust
