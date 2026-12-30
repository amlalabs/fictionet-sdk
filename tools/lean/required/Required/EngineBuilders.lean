import DhcpEngine.Top.Client.Build
import DnsEngine.Top.Resolver.Build
import DnsEngine.Top.Responder.Build
import DhcpEngine.Effect.Builder.BuildAnswers
import DnsEngine.Effect.Resolver.BuildAnswers
import DnsEngine.Effect.Responder.BuildAnswers
import RestsOnFoundations
import StatementPin

/-! The builders of the DHCP client, the DNS server and the DNS resolver return and report refused allocations. Each theorem rests
on Lean's foundations alone (`RestsOnFoundations`). Its pin has, for each file with a part of the statement, the hash of the definitions
it rests on there, outside the translation of the Rust. A change to one of them fails this file, and the new pin goes in with the commit
that changes the text. -/

#rests_on_foundations
  DhcpEffect.build_cases
  DhcpEngineRfc.build_starts
  DnsEffect.Responder.build_cases
  DnsResponderRun.build_starts
  DhcpAllocation.build_answers
  DhcpAllocation.reversed_refuted
  DnsServerAllocation.build_answers
  DnsServerAllocation.blame_refuted
  DnsResolver.build_cases
  DnsResolver.build_starts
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
