import DnsEngine.Record.Resolver.OwnMemory
import DnsEngine.Top.Resolver.Answered
import DnsEngine.Top.Resolver.BuildReturns
import DnsEngine.Top.Resolver.Calls
import DnsEngine.Top.Resolver.Choice
import DnsEngine.Top.Resolver.DataRfc
import DnsEngine.Top.Resolver.Found
import DnsEngine.Top.Resolver.Idle
import DnsEngine.Top.Resolver.Lookup
import DnsEngine.Top.Resolver.Over
import DnsEngine.Top.Resolver.PlaceRfc
import DnsEngine.Top.Resolver.QueryWire
import DnsEngine.Top.Resolver.ReadMessage
import DnsEngine.Top.Resolver.Reply
import DnsEngine.Top.Resolver.RoundTrip
import DnsEngine.Top.Resolver.SendUdp
import DnsEngine.Top.Resolver.Wakes
import DnsEngine.Top.Responder.Names
import StatementPin

/-! The pins of the release theorems about a DNS resolver: for each file that has a part of their text, the hash of the definitions they rest
on there, outside the translation of the Rust. A change to one of them fails this file, and the new pin goes in with the commit that changes
the text. -/

/--
info: Dns.Spec.Encode 1407680822421274666
Dns.Spec.ProtoSpec 1207098680671138041
Dns.Spec.Resolver 10269388988905904602
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Inv.Responder.Run 17355645823649211344
DnsEngine.Lemmas.Resolver.QueryMessage 11020428216700589722
DnsEngine.Record.Resolver.Memory 15133688867640934719
DnsEngine.Record.Resolver.Tables 8714075830278717047
DnsEngine.Record.Responder.Arena 5291432709762058162
DnsEngine.Top.Resolver.Calls 12193165519251775992
DnsEngine.Top.Resolver.Closing 7994832096934356444
DnsEngine.Top.Resolver.LookupShows 1920497550450536800
DnsEngine.Top.Resolver.Over 4098928474625913059
DnsEngine.Top.Resolver.Program 17357614595482837911
DnsEngine.Top.Resolver.Run 13896153656211785896
DnsEngine.Top.Resolver.Sends 6026325088931950340
DnsEngine.Top.Resolver.Settings 770446134786340125
TimersSpec.TickRate 7261729120127640339
-/
#guard_msgs in
#statement_pin DnsResolver.resolver_rfc

/--
info: Dns.Spec.ProtoSpec 12035206651235554843
Dns.Spec.Resolver 504495672299121217
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Inv.Responder.Run 17355645823649211344
DnsEngine.Record.Resolver.Blocked 8529985575010034027
DnsEngine.Record.Resolver.Held 6396302581050905187
DnsEngine.Record.Resolver.Memory 15133688867640934719
DnsEngine.Record.Resolver.Tables 9583012728748238523
DnsEngine.Record.Responder.Arena 5291432709762058162
DnsEngine.Top.Resolver.Choice 5822482265971697405
DnsEngine.Top.Resolver.PlaceRfc 17630420897785882979
DnsEngine.Top.Resolver.Places 2102577912801776863
DnsEngine.Top.Resolver.Program 415423547432560163
DnsEngine.Top.Resolver.Settings 770446134786340125
TimersSpec.TickRate 7261729120127640339
-/
#guard_msgs in
#statement_pin DnsResolver.place_rfc

/--
info: Dns.Spec.ProtoSpec 16353448947242674609
Dns.Spec.Resolver 10269388988905904602
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Inv.Responder.Run 17355645823649211344
DnsEngine.Lemmas.Resolver.QueryMessage 11020428216700589722
DnsEngine.Record.Resolver.Memory 15133688867640934719
DnsEngine.Record.Resolver.Tables 8714075830278717047
DnsEngine.Record.Responder.Arena 5291432709762058162
DnsEngine.Top.Resolver.Data 2497989173526044762
DnsEngine.Top.Resolver.DataRfc 18388766397895387819
DnsEngine.Top.Resolver.LookupShows 1920497550450536800
DnsEngine.Top.Resolver.Over 4098928474625913059
DnsEngine.Top.Resolver.Program 11509739141008980324
DnsEngine.Top.Resolver.ReadMessage 6286976743569803287
DnsEngine.Top.Resolver.Run 13896153656211785896
DnsEngine.Top.Resolver.Settings 770446134786340125
TimersSpec.TickRate 7261729120127640339
-/
#guard_msgs in
#statement_pin DnsResolver.data_rfc

/--
info: Dns.Spec.ProtoSpec 15485278635637778200
Dns.Spec.Resolver 14927743000918051229
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Inv.Responder.Run 17355645823649211344
DnsEngine.Lemmas.Resolver.QueryMessage 2717831372321603159
DnsEngine.Record.Resolver.Memory 15133688867640934719
DnsEngine.Record.Resolver.Tables 8714075830278717047
DnsEngine.Record.Responder.Arena 5291432709762058162
DnsEngine.Top.Resolver.Calls 5003365270612605866
DnsEngine.Top.Resolver.Over 4098928474625913059
DnsEngine.Top.Resolver.Program 16073639575905447538
DnsEngine.Top.Resolver.Run 4769211175281664222
DnsEngine.Top.Resolver.Settings 770446134786340125
TimersSpec.TickRate 7261729120127640339
-/
#guard_msgs in
#statement_pin DnsResolver.now_rfc

/--
info: Dns.Spec.ProtoSpec 5783553816725200401
Dns.Spec.Resolver 13679836343501250104
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Inv.Responder.Run 17355645823649211344
DnsEngine.Record.Resolver.Memory 15133688867640934719
DnsEngine.Record.Resolver.Tables 11470483744219307020
DnsEngine.Record.Responder.Arena 5291432709762058162
DnsEngine.Top.Resolver.Program 415423547432560163
DnsEngine.Top.Resolver.Settings 770446134786340125
DnsEngine.Top.Resolver.Sleep 8125969644987249028
DnsEngine.Top.Resolver.Wakes 1193959756193981262
TimersSpec.TickRate 7261729120127640339
-/
#guard_msgs in
#statement_pin DnsResolver.wake_rfc

/--
info: Dns.Spec.ProtoSpec 17228933440740599973
Dns.Spec.Resolver 13679836343501250104
DnsEngine.Record.Resolver.Memory 15133688867640934719
DnsEngine.Record.Responder.Arena 5291432709762058162
DnsEngine.Top.Resolver.BuildReturns 1527815020861426219
DnsEngine.Top.Resolver.Settings 770446134786340125
TimersSpec.TickRate 7261729120127640339
-/
#guard_msgs in
#statement_pin DnsResolver.build_in_returns

/--
info: Dns.Spec.ProtoSpec 10368293840849842179
DnsEngine.Lemmas.Resolver.QueryMessage 13823096688527767654
DnsEngine.Record.Resolver.Memory 15133688867640934719
DnsEngine.Record.Resolver.Shape 17607896620663423513
DnsEngine.Record.Resolver.Tables 13728135523030846748
DnsEngine.Record.Responder.Arena 5291432709762058162
DnsEngine.Top.Resolver.Choice 18231271488682654557
DnsEngine.Top.Resolver.Returns 12659631476574321642
-/
#guard_msgs in
#statement_pin DnsResolver.build_in_shaped

/--
info: Dns.Spec.ProtoSpec 10368293840849842179
DnsEngine.Lemmas.Resolver.QueryMessage 13823096688527767654
DnsEngine.Record.Resolver.Memory 15133688867640934719
DnsEngine.Record.Resolver.Shape 17607896620663423513
DnsEngine.Record.Resolver.Tables 13728135523030846748
DnsEngine.Record.Responder.Arena 5291432709762058162
DnsEngine.Top.Resolver.Choice 18231271488682654557
DnsEngine.Top.Resolver.Returns 215605747899881147
-/
#guard_msgs in
#statement_pin DnsResolver.step_returns

/--
info: Dns.Spec.ProtoSpec 10368293840849842179
DnsEngine.Lemmas.Resolver.QueryMessage 13823096688527767654
DnsEngine.Record.Resolver.Memory 15133688867640934719
DnsEngine.Record.Resolver.Shape 17607896620663423513
DnsEngine.Record.Resolver.Tables 13728135523030846748
DnsEngine.Record.Responder.Arena 5291432709762058162
DnsEngine.Top.Resolver.Choice 18231271488682654557
DnsEngine.Top.Resolver.Returns 554721738932523148
-/
#guard_msgs in
#statement_pin DnsResolver.take_below_returns

/--
info: Dns.Spec.ProtoSpec 10368293840849842179
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Inv.Responder.Run 17355645823649211344
DnsEngine.Lemmas.Resolver.QueryMessage 13823096688527767654
DnsEngine.Record.Resolver.Memory 15133688867640934719
DnsEngine.Record.Resolver.Shape 17607896620663423513
DnsEngine.Record.Resolver.Tables 13728135523030846748
DnsEngine.Record.Responder.Arena 5291432709762058162
DnsEngine.Top.Resolver.Choice 18231271488682654557
DnsEngine.Top.Resolver.Returns 12630178426566830494
-/
#guard_msgs in
#statement_pin DnsResolver.take_above_returns

/--
info: Dns.Spec.ProtoSpec 10368293840849842179
DnsEngine.Lemmas.Resolver.QueryMessage 13823096688527767654
DnsEngine.Record.Resolver.Memory 15133688867640934719
DnsEngine.Record.Resolver.Shape 17607896620663423513
DnsEngine.Record.Resolver.Tables 13728135523030846748
DnsEngine.Record.Responder.Arena 5291432709762058162
DnsEngine.Top.Resolver.Choice 18231271488682654557
DnsEngine.Top.Resolver.Returns 7753988562783702631
-/
#guard_msgs in
#statement_pin DnsResolver.give_returns

/--
info: Dns.Spec.ProtoSpec 10368293840849842179
DnsEngine.Lemmas.Resolver.QueryMessage 13823096688527767654
DnsEngine.Record.Resolver.Shape 17607896620663423513
DnsEngine.Record.Resolver.Tables 13728135523030846748
DnsEngine.Top.Resolver.Choice 18231271488682654557
DnsEngine.Top.Resolver.Returns 13085750863718384533
-/
#guard_msgs in
#statement_pin DnsResolver.wake_returns

/--
info: Dns.Spec.ProtoSpec 10368293840849842179
DnsEngine.Lemmas.Resolver.QueryMessage 13823096688527767654
DnsEngine.Record.Resolver.Shape 17607896620663423513
DnsEngine.Record.Resolver.Tables 13728135523030846748
DnsEngine.Top.Resolver.Choice 18231271488682654557
DnsEngine.Top.Resolver.Returns 6883381879784935947
-/
#guard_msgs in
#statement_pin DnsResolver.now_returns

/--
info: Dns.Spec.ProtoSpec 13323657695085932319
DnsEngine.Lemmas.Resolver.QueryMessage 11020428216700589722
DnsEngine.Record.Resolver.Tables 14278633995413175177
DnsEngine.Top.Resolver.Answered 12943288067212359881
DnsEngine.Top.Resolver.LookupShows 10061578219428276129
DnsEngine.Top.Resolver.Run 17874880330253206024
-/
#guard_msgs in
#statement_pin DnsResolver.answered_rfc

/--
info: Dns.Spec.ProtoSpec 17228933440740599973
Dns.Spec.Resolver 13679836343501250104
DnsEngine.Top.Resolver.Settings 10984664060523140124
TimersSpec.TickRate 7261729120127640339
-/
#guard_msgs in
#statement_pin DnsResolver.built_rfc

/--
info: Dns.Spec.ProtoSpec 7516877100940356762
DnsEngine.Lemmas.Resolver.QueryMessage 11020428216700589722
DnsEngine.Record.Resolver.Tables 13337973984414072727
DnsEngine.Top.Resolver.Idle 506098739207313743
DnsEngine.Top.Resolver.Run 14943997002013316171
-/
#guard_msgs in
#statement_pin DnsResolver.close_rfc

/--
info: Dns.Spec.ProtoSpec 7961217922811327421
Dns.Spec.Resolver 13152616824247958585
DnsEngine.Lemmas.Resolver.QueryMessage 2717831372321603159
DnsEngine.Record.Resolver.Tables 11470483744219307020
DnsEngine.Top.Resolver.Found 1971700070119077163
DnsEngine.Top.Resolver.LookupShows 10653071509210193362
DnsEngine.Top.Resolver.Run 15630404071422196910
-/
#guard_msgs in
#statement_pin DnsResolver.found_rfc

/--
info: Dns.Spec.ProtoSpec 9228939711289636333
DnsEngine.Lemmas.Resolver.QueryMessage 16374435031481201943
DnsEngine.Record.Resolver.Memory 15133688867640934719
DnsEngine.Record.Resolver.Tables 11889247168223532172
DnsEngine.Record.Responder.Arena 5291432709762058162
DnsEngine.Top.Resolver.Lookup 18365094471339935454
-/
#guard_msgs in
#statement_pin DnsResolver.lookup_rfc

/--
info: Dns.Spec.ProtoSpec 10285159076710692239
DnsEngine.Top.Resolver.RoundTrip 1788807966695518927
-/
#guard_msgs in
#statement_pin DnsResolver.mean_rfc

/--
info: Dns.Spec.ProtoSpec 10285159076710692239
Dns.Spec.Resolver 16324587106526649294
DnsEngine.Top.Resolver.Choice 884413534375377312
-/
#guard_msgs in
#statement_pin DnsResolver.next_rfc

/--
info: Dns.Spec.ProtoSpec 10285159076710692239
Dns.Spec.Resolver 16324587106526649294
DnsEngine.Record.Resolver.Tables 16171829031368289475
DnsEngine.Top.Resolver.Choice 5822482265971697405
DnsEngine.Top.Resolver.Idle 15766574514770304411
-/
#guard_msgs in
#statement_pin DnsResolver.out_of_use_rfc

/--
info: Dns.Spec.ProtoSpec 5145579953002259653
Dns.Spec.Resolver 4870859033471313977
DnsEngine.Top.Resolver.Over 11758338170731653649
-/
#guard_msgs in
#statement_pin DnsResolver.over_rfc

/--
info: Dns.Spec.ProtoSpec 1754500286077957729
DnsEngine.Lemmas.Resolver.QueryMessage 13823096688527767654
DnsEngine.Top.Resolver.ReadMessage 17485041375726547796
-/
#guard_msgs in
#statement_pin DnsResolver.read_rfc

/--
info: Dns.Spec.ProtoSpec 1515633954339774137
Dns.Spec.Resolver 14760164962035132604
DnsEngine.Record.Resolver.Memory 15133688867640934719
DnsEngine.Record.Resolver.Tables 5653342921088181008
DnsEngine.Record.Responder.Arena 5291432709762058162
DnsEngine.Top.Resolver.Choice 18231271488682654557
DnsEngine.Top.Resolver.Reply 15563486576430892093
-/
#guard_msgs in
#statement_pin DnsResolver.reply_rfc

/--
info: Dns.Spec.ProtoSpec 3026504733765631405
Dns.Spec.Resolver 11089578108287177191
DnsEngine.Effect.Resolver.UdpWays 11739650529168856967
DnsEngine.Lemmas.Resolver.QueryMessage 5001569658440368038
DnsEngine.Record.Resolver.Memory 15133688867640934719
DnsEngine.Record.Resolver.Tables 16171829031368289475
DnsEngine.Record.Responder.Arena 5291432709762058162
DnsEngine.Top.Resolver.Choice 5822482265971697405
DnsEngine.Top.Resolver.SendUdp 7306765447634039318
-/
#guard_msgs in
#statement_pin DnsResolver.udp_rfc

/--
info: Dns.Spec.Encode 1407680822421274666
Dns.Spec.ProtoSpec 17250648548598875429
DnsEngine.Lemmas.Resolver.QueryMessage 11020428216700589722
DnsEngine.Top.Resolver.QueryWire 18246838298361463509
-/
#guard_msgs in
#statement_pin DnsQueryWire.query_wire_rfc

/-! What the premises of these theorems are met by: the memories that a program can give, and every `Name` that it can have. -/

/--
info: DnsEngine.Record.Build 14222084269887555361
DnsEngine.Record.Resolver.Memory 15133688867640934719
DnsEngine.Record.Resolver.OwnMemory 6346186829573369787
DnsEngine.Record.Responder.Arena 5291432709762058162
-/
#guard_msgs in
#statement_pin DnsResolver.sliceMemory_lawful

/--
info: DnsEngine.Record.Resolver.Memory 15133688867640934719
DnsEngine.Record.Resolver.OwnMemory 17598017301910437931
DnsEngine.Record.Responder.Arena 5291432709762058162
-/
#guard_msgs in
#statement_pin DnsResolver.arrayMemory_lawful

/--
info: DnsEngine.Record.Resolver.Memory 15133688867640934719
DnsEngine.Record.Resolver.OwnMemory 13580475565551646116
DnsEngine.Record.Responder.Arena 5291432709762058162
-/
#guard_msgs in
#statement_pin DnsResolver.owned_lawful

/--
info: Dns.Spec.ProtoSpec 1439770830860714501
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Inv.Responder.Run 17355645823649211344
DnsEngine.Top.Responder.Names 12537480268812390181
-/
#guard_msgs in
#statement_pin DnsResponderNames.root_ok

/--
info: Dns.Spec.ProtoSpec 1439770830860714501
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Inv.Responder.Run 17355645823649211344
DnsEngine.Top.Responder.Names 15923382488067895950
-/
#guard_msgs in
#statement_pin DnsResponderNames.from_text_ok

/--
info: Dns.Spec.ProtoSpec 1439770830860714501
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Inv.Responder.Run 8222237149028035507
DnsEngine.Top.Responder.Names 12642732706322961591
-/
#guard_msgs in
#statement_pin DnsResponderNames.from_wire_ok

/--
info: Dns.Spec.ProtoSpec 1439770830860714501
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Inv.Responder.Run 17355645823649211344
DnsEngine.Top.Responder.Names 5361875970257465475
-/
#guard_msgs in
#statement_pin DnsResponderNames.with_case_ok

/--
info: Dns.Spec.ProtoSpec 1439770830860714501
DnsEngine.Effect.Names.NameBytes 8861951970449376592
DnsEngine.Inv.Responder.Run 17355645823649211344
DnsEngine.Top.Responder.Names 8158185401053728906
-/
#guard_msgs in
#statement_pin DnsResponderNames.clone_ok
