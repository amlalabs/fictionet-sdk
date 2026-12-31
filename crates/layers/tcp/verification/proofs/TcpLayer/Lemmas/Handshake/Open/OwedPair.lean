import RfcFormTcpReplyPorts
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Effect.Conn.SendShut
import TcpLayer.Lemmas.Handshake.Open.Helpers
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec

/-! # A SYN,ACK queued for a pair, in the host's ring and in the log -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopHandshakeOpen

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}

/-- A place of the ring goes to the pair of the queued reply it holds. -/
theorem pair_of_matches {item : Owed} {entry : QueuedReply} (same : OwedItemMatches item entry)
    (ports : ∀ a diffserv seg bs, entry = .reply a diffserv seg bs →
      seg.header.srcPort = a.seg.header.dstPort ∧ seg.header.dstPort = a.seg.header.srcPort) :
    entry.pair = endsToPair item.ends := by
  unfold OwedItemMatches at same
  unfold endsToPair
  cases entry with
  | reply a diffserv seg bs =>
    obtain ⟨source, destination⟩ := ports a diffserv seg bs rfl
    simp only [QueuedReply.pair, Arriving.pair, same.destination, same.source, ← source, ← destination,
      same.source_port, same.destination_port]
    cases item.ends.network <;> rfl
  | conn src dst tx more =>
    simp only [QueuedReply.pair, same.source, same.destination, same.source_port, same.destination_port]
    cases item.ends.network <;> rfl

/-- The reset of an ABORT that the log owes for a pair is one that a row owes. -/
theorem abort_owner (queue : HostOwedMatch mem laws s l) {owed : OwedState} (state : owedState l = some owed)
    {nm : Nat} {entry : QueuedReply} (inside : (nm, entry) ∈ owed.aborts) {ends : conn.Ends}
    (goes : entry.pair = endsToPair ends) :
    ∃ i row, SlotSome mem s i row ∧ slotRecordId i row = nm ∧ TcpEffect.resetEnds row.reset = some ends := by
  obtain ⟨_, state', -, -, -, forth, -⟩ := queue
  cases Option.some.inj (state.symm.trans state')
  obtain ⟨i, row, e, _, _, _, _, _, _, slot, named, owes, same⟩ := forth _ _ inside
  have pair := pair_of_matches same fun a diffserv seg bs is =>
    absurd (is ▸ inside) ((queueAnswers state).2 _ a diffserv seg bs)
  exact ⟨i, row, slot, named, owes ▸ congrArg some (endsToPair_inj (pair.symm.trans goes))⟩

/-- The log owes no reset of an ABORT for a pair if no row owes one. -/
theorem none_owed (queue : HostOwedMatch mem laws s l) {ends : conn.Ends}
    (gone : ∀ i row, SlotSome mem s i row → TcpEffect.resetEnds row.reset ≠ some ends) : NoneOwed l (endsToPair ends) := by
  intro owed state abort inside goes
  obtain ⟨i, row, slot, -, owes⟩ := abort_owner queue state inside goes
  exact gone i row slot owes

/-- An active OPEN goes in the log with no reset owed for its pair if no row owes one. -/
theorem owes_of_active (before : LogOwes l) (queue : HostOwedMatch mem laws s l) {la ra : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {lp rp : U16} (network : network_of la ra = ok (some net))
    (gone : ∀ i row, SlotSome mem s i row →
      TcpEffect.resetEnds row.reset ≠ some { network := net, local_port := lp, remote_port := rp }) {nm t : Nat} :
    LogOwes (l ++ [.host (.conn nm ⟨none, some (.active (UInt16.ofNat lp.val) ⟨tcpToAddr ra, UInt16.ofNat rp.val⟩),
      .entry (.user t (.openActive (some (tcpToAddr la)) false none))⟩)]) := by
  refine before.answer (.of_none rfl) fun _ pair names => ?_
  obtain ⟨localEnd, remoteEnd, -⟩ := network_of_facts lp rp network
  obtain ⟨⟨_, _⟩, _⟩ := pair
  obtain ⟨⟨-, -, -, rfl, rfl⟩, address⟩ := names
  cases address _ _ _ _ rfl
  exact (congrArg (NoneOwed l) (congrArg₂ Lookup.Pair.mk localEnd remoteEnd)).mp (none_owed queue gone)

/-- A queued reply is a SYN,ACK exactly when the ring has one for it. -/
theorem syn_of_matches {item : Owed} {entry : QueuedReply} (same : OwedItemMatches item entry) :
    entry.syn = (Flags.ofNat item.flags.val).syn := by
  unfold OwedItemMatches at same
  cases entry <;> exact congrArg Flags.syn same.flags

/-- The ring owes a SYN,ACK to `ends` exactly when the log has one queued for their pair. -/
theorem cookieFor_iff_queued {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {cookies : Option Cookie.Tag} {cs : Nat → List (Inc Msg)}
    (reads : HostReads cfgOf secret tolPpm cfg (toHostLog l) cs cookies)
    (queue : HostOwedMatch mem laws s l) (ends : conn.Ends) :
    TcpLayerTopHandshakeSpecs.CookieFor ((owedLaw laws).view s.owed).val ends s.owed_start.val
        s.owed_len.val ↔
      ∃ owed, owedState l = some owed ∧ ∃ r ∈ owed.replies, r.syn = true ∧ r.pair = endsToPair ends := by
  obtain ⟨owed, held, length, places, -⟩ := queue
  have pair {item : Owed} {entry : QueuedReply} (same : OwedItemMatches item entry)
      (inside : entry ∈ owed.replies) : entry.pair = endsToPair item.ends :=
    pair_of_matches same fun a diffserv seg bs h => reply_ports reads held (h ▸ inside)
  constructor
  · rintro ⟨k, below, item, at_, syn, rfl⟩
    obtain ⟨item', entry, at', here, same⟩ := places k below
    cases Option.some.inj (at_.symm.trans at')
    have inside := List.mem_of_getElem? here
    exact ⟨owed, held, entry, inside, (syn_of_matches same).trans syn, pair same inside⟩
  · rintro ⟨owed', held', entry, inside, syn, goes⟩
    cases Option.some.inj (held.symm.trans held')
    obtain ⟨k, here⟩ := List.mem_iff_getElem?.mp inside
    have below : k < s.owed_len.val := by
      rw [← length]; exact (List.getElem?_eq_some_iff.mp here).1
    obtain ⟨item, entry', at_, here', same⟩ := places k below
    cases Option.some.inj (here.symm.trans here')
    exact ⟨k, below, item, at_, (syn_of_matches same).symm.trans syn,
      endsToPair_inj ((pair same inside).symm.trans goes)⟩

end TcpLayerTopHandshakeOpen
