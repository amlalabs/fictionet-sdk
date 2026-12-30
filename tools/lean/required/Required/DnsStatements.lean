import DnsEngine.Top.Loaded.Answer
import DnsEngine.Top.Loaded.Loads
import DnsEngine.Top.Loaded.Returns
import DnsEngine.Top.Loaded.Stream
import StatementPin

/-! The pins of the four statements about a DNS server that a program has loaded, and of the server that one of them is proved for: for each
file that has a part of their text, the hash of the definitions they rest on there, outside the translation of the Rust. A change to one of
them fails this file, and the new pin goes in with the commit that changes the text. -/

/--
info: Dns.Spec.Encode 1407680822421274666
Dns.Spec.ProtoSpec 112870267271399024
Dns.Spec.Satisfiable 17306409395897077189
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Inv.Responder.Run 11476553919079921320
DnsEngine.Top.Loaded.Answer 7125664920662098290
DnsEngine.Top.Loaded.Calls 2477441303751833735
-/
#guard_msgs in
#statement_pin DnsLoaded.AnswersWhatWasLoaded

/--
info: Dns.Spec.ProtoSpec 11361387064437136307
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Inv.Responder.Run 7218642837714860177
DnsEngine.Top.Loaded.Calls 2477441303751833735
DnsEngine.Top.Loaded.Stream 15109026585718511723
-/
#guard_msgs in
#statement_pin DnsLoaded.KeepsEveryQuery

/--
info: Dns.Spec.ProtoSpec 1439770830860714501
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Inv.Responder.Run 17355645823649211344
DnsEngine.Top.Loaded.Calls 9637766064148822824
DnsEngine.Top.Loaded.Returns 18199315585715892264
-/
#guard_msgs in
#statement_pin DnsLoaded.ReturnsFromEveryQuery

/--
info: Dns.Spec.ProtoSpec 1439770830860714501
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Inv.Responder.Run 17355645823649211344
DnsEngine.Top.Loaded.Calls 7399130424899444753
DnsEngine.Top.Loaded.Loads 12183475013507200066
DnsEngine.Top.Loaded.Returns 12596040490300309836
-/
#guard_msgs in
#statement_pin DnsLoaded.ReturnsFromEveryLoad

/--
info: DnsEngine.Top.Loaded.Calls 14051675384419231584
DnsEngine.Top.Loaded.Loads 12035329532234356036
-/
#guard_msgs in
#statement_pin DnsLoaded.engineInRust
