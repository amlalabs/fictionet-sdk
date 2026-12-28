import StackProofs.Top.Glue.PollPublicTcpLoopbackAcceptRearmed
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangePoll4Ack
import StackProofs.Lemmas.StandardMessages

/-! Native socket identity of the original loopback entries. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- The named entry and the native handle minted for that very slot. The
entry counter is separate from the TCP row's open generation. -/
structure LoopbackTcpEntryIdentity (ss : AppVecSockets) (handle : sockets.TcpHandle)
    (slot : U32) (rowGeneration : U64) (entry : sockets.TcpEntry) : Prop where
  row : handle.row = slot
  read : ss.tcp.entries.slice.val[slot.val]? = some entry
  named : entry.state = .Named
  opened : entry.opened = some rowGeneration
  tag : entry.tag = handle.tag
  generation : entry.generation = 1#u32
  generationLt : entry.generation < core.num.U32.MAX
  tagOf : sockets.tag_of ss.tcp.set entry.generation = ok handle.tag

private theorem loopback_entry_identity {ss : AppVecSockets} {id : U32}
    {handle : sockets.TcpHandle} {slot : U32} {rowGeneration : U64} {entry : sockets.TcpEntry}
    (set : ss.tcp.set = id) (row : handle.row = slot)
    (read : ss.tcp.entries.slice.val[slot.val]? = some entry)
    (named : entry.state = .Named) (opened : entry.opened = some rowGeneration)
    (tag : entry.tag = handle.tag) (generation : entry.generation = 1#u32)
    (tagOf : sockets.tag_of id 1#u32 = ok handle.tag) :
    LoopbackTcpEntryIdentity ss handle slot rowGeneration entry := by
  refine ⟨row, read, named, opened, tag, generation, ?_, ?_⟩
  · rw [generation]; decide
  · rwa [set, generation]

/-- A call that preserves the slot and socket-set identity preserves the
same native handle, including the generation used by subsequent reuse. -/
theorem LoopbackTcpEntryIdentity.of_same_slot
    {before after : AppVecSockets} {handle : sockets.TcpHandle}
    {slot : U32} {rowGeneration : U64} {entry : sockets.TcpEntry}
    (original : LoopbackTcpEntryIdentity before handle slot rowGeneration entry)
    (set : after.tcp.set = before.tcp.set)
    (read : after.tcp.entries.slice.val[slot.val]? = before.tcp.entries.slice.val[slot.val]?) :
    LoopbackTcpEntryIdentity after handle slot rowGeneration entry :=
  { original with read := read.trans original.read
                  tagOf := by rw [set]; exact original.tagOf }

/-- Native entry metadata proofs also transport identity when an application
call changes other fields of the entry, such as its TCP options or room. -/
theorem LoopbackTcpEntryIdentity.of_metadata
    {before after : AppVecSockets} {handle : sockets.TcpHandle}
    {slot : U32} {rowGeneration : U64} {entry updated : sockets.TcpEntry}
    (original : LoopbackTcpEntryIdentity before handle slot rowGeneration entry)
    (set : after.tcp.set = before.tcp.set)
    (read : after.tcp.entries.slice.val[slot.val]? = some updated)
    (metadata : updated.state = entry.state ∧ updated.tag = entry.tag ∧ updated.generation = entry.generation)
    (opened : updated.opened = entry.opened) :
    LoopbackTcpEntryIdentity after handle slot rowGeneration updated := by
  refine ⟨original.row, read, metadata.1.trans original.named, opened.trans original.opened,
    metadata.2.1.trans original.tag, metadata.2.2.trans original.generation, ?_, ?_⟩
  · rw [metadata.2.2]; exact original.generationLt
  · rw [set, metadata.2.2]; exact original.tagOf

variable {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
variable {stamp : time.Instant} {id : U32} {tcpKey udpKey : Array U8 32#usize}
variable {serverPort clientPort : U16}

/-- Native listen and connect preserve the original named entries in the
two-slot fixture, and record the distinct opened host generations. -/
theorem BareIpLoopbackTcpOpenedState.entry_identity
    {f : BareIpLoopbackTcpPairFixture sources ports ipv4Ids stamp id tcpKey udpKey}
    (opened : BareIpLoopbackTcpOpenedState f serverPort clientPort) :
    ∃ first second, opened.ssConnect.tcp.entries.slice.val = [first, second] ∧
      LoopbackTcpEntryIdentity opened.ssConnect f.server 0#u32 1#u64 first ∧
      LoopbackTcpEntryIdentity opened.ssConnect f.client 1#u32 2#u64 second := by
  obtain ⟨first, second, entries, tag₀, named₀, named₁⟩ := opened.tcpEntries
  obtain ⟨open₀, open₁, _, _, tag₁⟩ := opened.tcpEntrySettings first second entries
  obtain ⟨gen₀, gen₁⟩ := opened.tcpEntryGenerations first second entries
  exact ⟨first, second, entries,
    loopback_entry_identity opened.tcpSet (by rw [f.serverEq]) (by rw [entries]; rfl)
      named₀ open₀ (by rw [tag₀, f.serverEq]) gen₀ (by rw [f.serverEq]; exact f.tagEq),
    loopback_entry_identity opened.tcpSet (by rw [f.clientEq]) (by rw [entries]; rfl)
      named₁ open₁ (by rw [tag₁, f.clientEq]) gen₁ (by rw [f.clientEq]; exact f.tagEq)⟩

/-- The same native identities in the three-slot fixture, with the third
entry still free. -/
theorem BareIpLoopbackTcpThreeOpenedState.entry_identity
    {f : BareIpLoopbackTcpThreeFixture sources ports ipv4Ids stamp id tcpKey udpKey}
    (opened : BareIpLoopbackTcpThreeOpenedState f serverPort clientPort) :
    ∃ first second, opened.ssConnect.tcp.entries.slice.val = [first, second, sockets.TcpEntry.EMPTY] ∧
      LoopbackTcpEntryIdentity opened.ssConnect f.server 0#u32 1#u64 first ∧
      LoopbackTcpEntryIdentity opened.ssConnect f.client 1#u32 2#u64 second := by
  obtain ⟨first, second, entries, tag₀, named₀, named₁⟩ := opened.tcpEntries
  obtain ⟨open₀, open₁, _, _, tag₁⟩ := opened.tcpEntrySettings first second entries
  obtain ⟨gen₀, gen₁⟩ := opened.tcpEntryGenerations first second entries
  exact ⟨first, second, entries,
    loopback_entry_identity opened.tcpSet (by rw [f.serverEq]) (by rw [entries]; rfl)
      named₀ open₀ (by rw [tag₀, f.serverEq]) gen₀ (by rw [f.serverEq]; exact f.tagEq),
    loopback_entry_identity opened.tcpSet (by rw [f.clientEq]) (by rw [entries]; rfl)
      named₁ open₁ (by rw [tag₁, f.clientEq]) gen₁ (by rw [f.clientEq]; exact f.tagEq)⟩

/-- Actual fourth poll of the two-slot public handshake, preserving the
listener's original accepted handle and its native reuse identity. -/
theorem BareIpLoopbackTcpEstablishedOutcome.entry_identity
    {f : BareIpLoopbackTcpPairFixture sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {opened : BareIpLoopbackTcpOpenedState f serverPort clientPort}
    {p1 : BareIpLoopbackPoll1SynOutcome opened} {distinct : serverPort ≠ clientPort}
    {p2 : BareIpLoopbackPoll2SynAckOutcome distinct p1} {p3 : BareIpLoopbackPoll3AckOutcome p2}
    (established : BareIpLoopbackTcpEstablishedOutcome p3) :
    ∃ first second, established.polled.ss4.tcp.entries.slice.val = [first, second] ∧
      established.polled.ss4.tcp.set = id ∧ established.server.generation = 1#u64 ∧
      LoopbackTcpEntryIdentity established.polled.ss4 f.server 0#u32 1#u64 first ∧
      LoopbackTcpEntryIdentity established.polled.ss4 f.client 1#u32 2#u64 second := by
  obtain ⟨first, second, entries, server, client⟩ := opened.entry_identity
  have same := established.polled.tcpEntries.trans p3.ss3TcpEntries
  have set := established.polled.tcpSet.trans p3.ss3TcpSet
  exact ⟨first, second, by rw [same]; exact entries, set.trans opened.tcpSet,
    established.serverQuiet.generation,
    server.of_same_slot set (by rw [same]), client.of_same_slot set (by rw [same])⟩

/-- Actual fourth poll of the three-slot public handshake. The original
pair remains named and retains both entry counters and native handle tags. -/
theorem BareIpLoopbackThreeHandshake.entry_identity
    (handshake : BareIpLoopbackThreeHandshake sources ports ipv4Ids id tcpKey udpKey serverPort clientPort) :
    ∃ first second,
      handshake.state.sockets.tcp.entries.slice.val = [first, second, sockets.TcpEntry.EMPTY] ∧
      handshake.state.sockets.tcp.set = id ∧ handshake.established.server.generation = 1#u64 ∧
      LoopbackTcpEntryIdentity handshake.state.sockets handshake.fixture.server 0#u32 1#u64 first ∧
      LoopbackTcpEntryIdentity handshake.state.sockets handshake.fixture.client 1#u32 2#u64 second := by
  obtain ⟨first, second, entries, server, client⟩ := handshake.opened.entry_identity
  have same := handshake.established.polled.tcpEntries.trans handshake.third.ss3TcpEntries
  have set := handshake.established.polled.tcpSet.trans handshake.third.ss3TcpSet
  have table : handshake.state.sockets.tcp.entries.slice.val = [first, second, sockets.TcpEntry.EMPTY] := by
    change handshake.established.polled.ss4.tcp.entries.slice.val = _
    rw [same]
    exact entries
  exact ⟨first, second, table, set.trans handshake.opened.tcpSet, handshake.established.serverQuiet.generation,
    server.of_same_slot set (congrArg (fun table => table.slice.val[(0#u32 : U32).val]?) same),
    client.of_same_slot set (congrArg (fun table => table.slice.val[(1#u32 : U32).val]?) same)⟩

/-- On the exact rearmed table, the accepted and client entries are still
the original first and second entries from the actual public handshake. -/
theorem LoopbackReachedListenerContinuity.entry_identity
    {handshake : BareIpLoopbackThreeHandshake sources ports ipv4Ids id tcpKey udpKey serverPort clientPort}
    {after : AppVecState 7172#usize standardMessages BareIpLoopbackState} {listening : LoopbackTcpRow}
    (continuity : LoopbackReachedListenerContinuity handshake after listening)
    {first second third : sockets.TcpEntry}
    (entries : after.sockets.tcp.entries.slice.val = [first, second, third]) :
    after.sockets.tcp.set = id ∧ handshake.established.server.generation = 1#u64 ∧
      LoopbackTcpEntryIdentity after.sockets handshake.fixture.server 0#u32 1#u64 first ∧
      LoopbackTcpEntryIdentity after.sockets handshake.fixture.client 1#u32 2#u64 second := by
  obtain ⟨oldFirst, oldSecond, table, set, generation, server, client⟩ := handshake.entry_identity
  have oldEntries : handshake.state.sockets.tcp.entries = handshake.opened.ssConnect.tcp.entries :=
    handshake.established.polled.tcpEntries.trans handshake.third.ss3TcpEntries
  have firstRead : after.sockets.tcp.entries.slice.val[0]? = handshake.state.sockets.tcp.entries.slice.val[0]? := by
    rw [oldEntries]
    exact continuity.firstEntry
  have secondRead : after.sockets.tcp.entries.slice.val[1]? = handshake.state.sockets.tcp.entries.slice.val[1]? := by
    rw [oldEntries]
    exact continuity.secondEntry
  have sameFirst : first = oldFirst := by rw [entries, table] at firstRead; exact Option.some.inj firstRead
  have sameSecond : second = oldSecond := by rw [entries, table] at secondRead; exact Option.some.inj secondRead
  subst first second
  exact ⟨continuity.native.tcpSet.trans set, generation,
    server.of_same_slot continuity.native.tcpSet firstRead, client.of_same_slot continuity.native.tcpSet secondRead⟩

end StackGlue.Poll
