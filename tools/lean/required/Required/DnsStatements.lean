import DnsEngine.Top.Loaded.Answer
import DnsEngine.Top.Loaded.Stream
import StatementPin

/-! The pins of the two statements about a DNS server that a program has loaded: for each file that has a part of their text, the hash of
the definitions they rest on there, outside the translation of the Rust. A change to one of them fails this file, and the new pin goes in
with the commit that changes the text. -/

/--
info: Dns.Spec.Encode 1407680822421274666
Dns.Spec.ProtoSpec 112870267271399024
Dns.Spec.Satisfiable 17306409395897077189
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Inv.Responder.Run 11476553919079921320
DnsEngine.Top.Loaded.Answer 9711970548537457440
DnsEngine.Top.Loaded.Calls 1416007948118719585
-/
#guard_msgs in
#statement_pin DnsLoaded.AnswersWhatWasLoaded

/--
info: Dns.Spec.ProtoSpec 11361387064437136307
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Inv.Responder.Run 7218642837714860177
DnsEngine.Top.Loaded.Calls 1416007948118719585
DnsEngine.Top.Loaded.Stream 3602720815447500522
-/
#guard_msgs in
#statement_pin DnsLoaded.KeepsEveryQuery
