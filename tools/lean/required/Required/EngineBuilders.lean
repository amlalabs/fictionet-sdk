import CidrFacts
import DhcpEngine.Top.Client.Build
import DhcpEngine.Top.Server.Allocation
import DhcpEngine.Top.Server.Build
import DnsEngine.Top.Resolver.Build
import DnsEngine.Top.Resolver.Setters
import DnsEngine.Top.Responder.Build
import DhcpEngine.Effect.Builder.BuildAnswers
import DhcpEngine.Effect.Builder.RequestedLease
import DhcpEngine.Effect.Server.Builder.Setters
import DnsEngine.Effect.Resolver.BuildAnswers
import DnsEngine.Effect.Responder.BuildAnswers
import RestsOnFoundations
import StatementPin

/-! The builders of the DHCP client and server and of the DNS server and resolver return and report refused allocations.
A DHCP client asks for the lease its builder was given, and a DHCP server runs on the settings its builder was given.
A DNS resolver keeps the spans of time its builder was given, in milliseconds.
Each theorem rests on Lean's foundations alone (`RestsOnFoundations`). Its pin has, for each file with a part of the
statement, the hash of the definitions it rests on there, outside the translation of the Rust. A change to one of them
fails this file, and the new pin goes in with the commit that changes the text. -/

#rests_on_foundations
  DhcpEffect.build_cases
  DhcpEngineRfc.build_starts
  DnsEffect.Responder.build_cases
  DnsResponderRun.build_starts
  DhcpAllocation.build_answers
  DhcpAllocation.reversed_refuted
  DhcpEffect.requested_lease_ok
  CidrFacts.new_ok
  CidrFacts.any_v4_ok
  CidrFacts.any_v6_ok
  DhcpServerBuilder.builder_holds
  DhcpServerBuilder.setters_store
  DhcpServerBuilder.allocator_stores
  DhcpServerAllocation.build_in_returns
  DhcpServerAllocation.build_answers
  DhcpServerAllocation.reversed_refuted
  DhcpEngineRfc.server_build_starts
  DhcpEngineRfc.owned_lawful
  DhcpEngineRfc.arrays_lawful
  DhcpEngineRfc.only_ipv4
  DhcpEngineRfc.times_ok
  DnsServerAllocation.build_answers
  DnsServerAllocation.blame_refuted
  DnsResolver.build_cases
  DnsResolver.build_starts
  DnsResolver.spans_store
  DnsResolverAllocation.build_answers
  DnsResolverAllocation.blame_refuted
  DnsResolverAllocation.reversed_refuted

/--
info: DhcpEngine.Effect.Builder.Build 8040336170290556358
-/
#guard_msgs in
#statement_pin DhcpEffect.build_cases

/--
info: DhcpEngine.Top.Client.Build 1688939283227784995
-/
#guard_msgs in
#statement_pin DhcpEngineRfc.build_starts

/--
info: CoreModels.Duration 17502809680274934601
DhcpEngine.Effect.Builder.Checks 2610623650364269222
DhcpEngine.Effect.Builder.RequestedLease 12832077206223550914
StorageLaws 2801115541096138724
-/
#guard_msgs in
#statement_pin DhcpEffect.requested_lease_ok

/--
info: CidrFacts 11939815129403268829
-/
#guard_msgs in
#statement_pin CidrFacts.new_ok

/--
info: CidrFacts 9587247705512869780
-/
#guard_msgs in
#statement_pin CidrFacts.any_v4_ok

/--
info: CidrFacts 3064731302742360905
-/
#guard_msgs in
#statement_pin CidrFacts.any_v6_ok

/--
info: DhcpEngine.Effect.Server.Builder.Setters 17923786727975126340
-/
#guard_msgs in
#statement_pin DhcpServerBuilder.builder_holds

/--
info: CoreModels.Duration 17502809680274934601
DhcpEngine.Effect.Server.Builder.Setters 13218477600319763918
DhcpEngine.Effect.Values.Span 12790280885130370489
-/
#guard_msgs in
#statement_pin DhcpServerBuilder.setters_store

/--
info: DhcpEngine.Effect.Server.Builder.Setters 15240424611252741319
-/
#guard_msgs in
#statement_pin DhcpServerBuilder.allocator_stores

/--
info: DhcpEngine.Top.Server.Allocation 14331733228158809949
StorageLaws 2801115541096138724
-/
#guard_msgs in
#statement_pin DhcpServerAllocation.build_in_returns

/--
info: BlockModels.Room 4130213061723544966
DhcpEngine.Top.Server.Allocation 12227425765535409955
-/
#guard_msgs in
#statement_pin DhcpServerAllocation.build_answers

/--
info: DhcpEngine.Top.Server.Build 15248646152430378422
-/
#guard_msgs in
#statement_pin DhcpEngineRfc.server_build_starts

/--
info: DhcpEngine.Top.Server.Build 16796493735236671295
StorageLaws 2801115541096138724
-/
#guard_msgs in
#statement_pin DhcpEngineRfc.owned_lawful

/--
info: DhcpEngine.Top.Server.Build 13304415062630029738
StorageLaws 2801115541096138724
-/
#guard_msgs in
#statement_pin DhcpEngineRfc.arrays_lawful

/--
info: DhcpEngine.Top.Server.Build 15788419290980647582
StorageLaws 2801115541096138724
-/
#guard_msgs in
#statement_pin DhcpEngineRfc.only_ipv4

/--
info: CoreModels.Duration 17502809680274934601
DhcpEngine.Effect.Builder.Checks 18210951752606974367
DhcpEngine.Top.Server.Build 5579877672948921027
StorageLaws 2801115541096138724
-/
#guard_msgs in
#statement_pin DhcpEngineRfc.times_ok

/--
info: DnsEngine.Effect.Responder.Build 9634070078087104967
-/
#guard_msgs in
#statement_pin DnsEffect.Responder.build_cases

/--
info: DnsEngine.Top.Responder.Build 3616870945114781437
-/
#guard_msgs in
#statement_pin DnsResponderRun.build_starts

/--
info: BlockModels.Room 4130213061723544966
DhcpEngine.Effect.Builder.BuildAnswers 4651049196831561213
DhcpEngine.Top.Client.Allocation 5968597766513479783
-/
#guard_msgs in
#statement_pin DhcpAllocation.build_answers

/--
info: BlockModels.Room 4130213061723544966
DnsEngine.Effect.Responder.BuildAnswers 14452727822700429815
DnsEngine.Top.Responder.Allocation 16329531589946050845
-/
#guard_msgs in
#statement_pin DnsServerAllocation.build_answers

/--
info: DnsEngine.Effect.Resolver.Allocate 18179801379504716054
DnsEngine.Top.Resolver.Build 16309687089290185879
DnsEngine.Top.Resolver.BuildReturns 13141177339687467537
-/
#guard_msgs in
#statement_pin DnsResolver.build_cases

/--
info: Dns.Spec.ProtoSpec 2779734669862813898
Dns.Spec.Resolver 13679836343501250104
DnsEngine.Effect.Resolver.Allocate 18179801379504716054
DnsEngine.Record.Resolver.Tables 11470483744219307020
DnsEngine.Top.Resolver.Build 13902168574565161871
DnsEngine.Top.Resolver.Program 415423547432560163
DnsEngine.Top.Resolver.Settings 770446134786340125
TimersSpec.TickRate 7261729120127640339
-/
#guard_msgs in
#statement_pin DnsResolver.build_starts

/--
info: BlockModels.Room 4130213061723544966
DnsEngine.Effect.Resolver.BuildAnswers 11105292051208332680
DnsEngine.Effect.Resolver.Layout 5327796429529566351
DnsEngine.Top.Resolver.Allocation 13099276610921157096
-/
#guard_msgs in
#statement_pin DnsResolverAllocation.build_answers

/--
info: CoreModels.Duration 17502809680274934601
DnsEngine.Top.Resolver.Setters 6649741376711411245
-/
#guard_msgs in
#statement_pin DnsResolver.spans_store
