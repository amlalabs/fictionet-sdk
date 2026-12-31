import RfcFormTcpReplyPorts
import TcpLayer.Lemmas.Handshake.Open.OwedPair
import TcpLayer.Top.Answers.RingAfterFlush
import TcpLayer.Top.Join.QueueSent

/-! # No SYN waits between two sockets whose ring has none

The ring holds TCP's replies, a SYN,ACK with a cookie among them, and a row holds only a reset. So when the ring has no
SYN for a pair, none is queued in the log (`no_syn_queued`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopHandshakeOpen TcpLayerAnswers

set_option autoImplicit false

namespace TcpLayerTopJoin

/-- The octets between two addresses are a SYN between the sockets of the pair. -/
structure SynBetween (pair : Lookup.Pair Address) (sent : Address × Address × Bytes) : Prop where
  source : sent.1 = pair.localSocket.address
  destination : sent.2.1 = pair.remoteSocket.address
  source_port : (parseHeader sent.2.2).srcPort = pair.localSocket.port
  destination_port : (parseHeader sent.2.2).dstPort = pair.remoteSocket.port
  syn : (parseHeader sent.2.2).flags.syn = true

/-- The header that octets of a segment have is the header of the segment. -/
theorem header_of_encodes {net : Network} {seg : Segment} {bytes : Bytes} (encodes : Encodes net seg bytes) :
    parseHeader bytes = seg.header := by
  obtain ⟨_, _, _, _, _, _, _, rfl⟩ := (Wire.decode_ok_iff net bytes seg).mp encodes.1
  rfl

/-- A queued reply has the flags that the ring or the row has for it. -/
private theorem flags_of_matches {item : Owed} {entry : QueuedReply} (same : OwedItemMatches item entry) :
    (parseHeader (queuedSegment entry).2.2).flags = Flags.ofNat item.flags.val := by
  unfold OwedItemMatches at same
  cases entry <;> exact (congrArg Header.flags (header_of_encodes same.encodes)).trans same.flags

/-- A SYN between the sockets of a pair that waits in the ring goes to that pair. -/
private theorem pair_of_syn {item : Owed} {entry : QueuedReply} (same : OwedItemMatches item entry)
    (ports : ∀ a diffserv seg bs, entry = .reply a diffserv seg bs →
      seg.header.srcPort = a.seg.header.dstPort ∧ seg.header.dstPort = a.seg.header.srcPort)
    {pair : Lookup.Pair Address} (syn : SynBetween pair (queuedSegment entry)) : entry.pair = pair := by
  obtain ⟨source, destination, sourcePort, destinationPort, -⟩ := syn
  unfold OwedItemMatches at same
  cases entry with
  | reply a diffserv seg bs =>
    obtain ⟨here, there⟩ := ports a diffserv seg bs rfl
    simp only [queuedSegment, header_of_encodes same.encodes, here, there] at *
    simp only [QueuedReply.pair, Arriving.pair, source, destination, sourcePort, destinationPort]
  | conn =>
    simp only [queuedSegment, header_of_encodes same.encodes] at *
    simp only [QueuedReply.pair, source, destination, sourcePort, destinationPort]

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}

/-- **No SYN is queued between two sockets for which the ring has none.** -/
theorem no_syn_queued {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : EndpointConfig} {cookies : Option Cookie.Tag} {cs : Nat → List (Inc Msg)}
    (reads : HostReads cfgOf secret tolPpm cfg (toHostLog l) cs cookies) (queue : HostOwedMatch mem laws s l)
    {ends : conn.Ends} (none_ : ¬ CookieQueued laws s ends) :
    ∃ owed, owedState l = some owed ∧
      ∀ sent ∈ (allOwed owed).map queuedSegment, ¬ SynBetween (endsToPair ends) sent := by
  obtain ⟨owed, held, length, places, -, rows, -⟩ := queue
  refine ⟨owed, held, fun sent queued syn => ?_⟩
  obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp queued
  have flags := syn.syn
  rcases List.mem_append.mp inside with reply | reset
  · obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp reply
    have below := length ▸ (List.getElem?_eq_some_iff.mp at_).1
    obtain ⟨item, _, read, here, same⟩ := places k below
    cases at_.symm.trans here
    have ports a diffserv seg bs (is : entry = .reply a diffserv seg bs) := reply_ports reads held (is ▸ reply)
    have is := (pair_of_matches same ports).symm.trans (pair_of_syn same ports syn)
    rw [flags_of_matches same] at flags
    exact none_ ⟨k, below, item, read, flags, endsToPair_inj is⟩
  · obtain ⟨⟨nm, _⟩, waits, rfl⟩ := List.mem_map.mp reset
    obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, same⟩ := rows nm _ waits
    rw [flags_of_matches same] at flags
    simp [abortResetOwed, Flags.ofNat, arrive.RST, Nat.testBit] at flags

#print axioms no_syn_queued

end TcpLayerTopJoin
