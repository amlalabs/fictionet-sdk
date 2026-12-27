import RfcFormTcpReplyPorts
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Handshake.Open.Helpers
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec

/-! # A reset queued for a pair, in the row's ring and in the log -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopHandshakeOpen

/-- The pair a queued reply goes to, this host's socket first. -/
def queuedPair : QueuedReply → Lookup.Pair AddressesRoutes.Address
  | .reply a _ _ => a.pair
  | .conn source destination tx _ =>
    ⟨⟨source, tx.seg.header.srcPort⟩, ⟨destination, tx.seg.header.dstPort⟩⟩

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}

/-- A place of the ring goes to the pair of the queued reply it holds. -/
theorem queuedPair_of_matches {item : Owed} {entry : QueuedReply} (same : OwedItemMatches item entry)
    (ports : ∀ a seg bs, entry = .reply a seg bs →
      seg.header.srcPort = a.seg.header.dstPort ∧ seg.header.dstPort = a.seg.header.srcPort) :
    queuedPair entry = endsToPair item.ends := by
  unfold OwedItemMatches at same
  unfold endsToPair
  cases entry with
  | reply a seg bs =>
    obtain ⟨source, destination⟩ := ports a seg bs rfl
    simp only [queuedPair, Arriving.pair, same.destination, same.source, ← source, ← destination,
      same.source_port, same.destination_port]
    cases item.ends.network <;> rfl
  | conn src dst tx more =>
    simp only [queuedPair, same.source, same.destination, same.source_port, same.destination_port]
    cases item.ends.network <;> rfl

/-- The ring owes a reset to `ends` exactly when the log has a reply queued for their pair. -/
theorem owedFor_iff_queued {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {cookies : Option Cookie.Tag} {cs : Nat → List (Inc Msg)}
    (reads : HostReads cfgOf secret tolPpm cfg (toHostLog l) cs cookies)
    (queue : HostOwedMatch mem laws s l) (ends : conn.Ends) :
    TcpLayerTopHandshakeSpecs.OwedFor ((owedLaw laws).view s.owed).val ends s.owed_start.val
        s.owed_len.val ↔
      ∃ owed, owedState l = some owed ∧ ∃ r ∈ owed.replies, queuedPair r = endsToPair ends := by
  obtain ⟨owed, held, length, places, -⟩ := queue
  have pair {item : Owed} {entry : QueuedReply} (same : OwedItemMatches item entry)
      (inside : entry ∈ owed.replies) : queuedPair entry = endsToPair item.ends :=
    queuedPair_of_matches same fun a seg bs h => reply_ports reads held (h ▸ inside)
  constructor
  · rintro ⟨k, below, item, at_, rfl⟩
    obtain ⟨item', entry, at', here, same⟩ := places k below
    cases Option.some.inj (at_.symm.trans at')
    have inside := List.mem_of_getElem? here
    exact ⟨owed, held, entry, inside, pair same inside⟩
  · rintro ⟨owed', held', entry, inside, goes⟩
    cases Option.some.inj (held.symm.trans held')
    obtain ⟨k, here⟩ := List.mem_iff_getElem?.mp inside
    have below : k < s.owed_len.val := by
      rw [← length]; exact (List.getElem?_eq_some_iff.mp here).1
    obtain ⟨item, entry', at_, here', same⟩ := places k below
    cases Option.some.inj (here.symm.trans here')
    exact ⟨k, below, item, at_, endsToPair_inj ((pair same inside).symm.trans goes)⟩

end TcpLayerTopHandshakeOpen
