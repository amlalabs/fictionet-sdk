import StackProofs.Top.Glue.PollUdpPublicPollResolvingPrefixState
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingSync
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingPublicIngressNotice

/-! # How the waiting wildcards and their tokens follow the poll's calls -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls Machines.Storage
open StackEffect

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- `occ` is the first entry of its row and waits for the lookup `hop`. -/
def ColdWildcardResolvingHistory.FirstWaits (history : ColdWildcardResolvingHistory)
    (occ : ColdWildcardOccurrence) (hop : U64) : Prop :=
  history.lookups occ.slot = .resolving hop ∧ ∃ t ∈ history.base.tracked, t.occ = occ ∧ t.pos = 0

/-- A wildcard that waited for a token still does, or Link gave the lookup up, or
its row reported a datagram that does not fit. -/
theorem ColdWildcardResolvingFollows.waits {history final : ColdWildcardResolvingHistory}
    {added : ColdWildcardEgressEvents} {lookupAdded : List ColdWildcardLookupEvent} {reports : List TransportReport}
    (follows : ColdWildcardResolvingFollows history final added lookupAdded reports)
    {occ : ColdWildcardOccurrence} {hop : U64} (first : history.FirstWaits occ hop) :
    final.FirstWaits occ hop ∨ .failed occ hop ∈ lookupAdded ∨
      ∃ destination, .udp (.Unsent occ.slot .DoesNotFit destination) ∈ reports := by
  obtain ⟨waits, t, ht, rfl, pos⟩ := first
  exact (follows.gone t ht pos hop waits).imp_left fun stays => ⟨stays, follows.heads _ hop stays t ht rfl pos⟩

/-- A wildcard that waits for a token afterwards waited for the same one before. -/
theorem ColdWildcardResolvingFollows.waited {history final : ColdWildcardResolvingHistory}
    {added : ColdWildcardEgressEvents} {lookupAdded : List ColdWildcardLookupEvent} {reports : List TransportReport}
    (follows : ColdWildcardResolvingFollows history final added lookupAdded reports) {before after : Socks}
    (start : history.At udp c₀ facts₀ n before) (end_ : final.At udp c₀ facts₀ n after)
    {occ : ColdWildcardOccurrence} {hop : U64} (last : final.FirstWaits occ hop) : history.FirstWaits occ hop := by
  obtain ⟨stays, t', ht', rfl, pos'⟩ := last
  have waits := follows.tokens _ hop stays
  obtain ⟨_, _, _, _, st⟩ := start
  obtain ⟨_, _, _, _, st'⟩ := end_
  obtain ⟨t, ht, slot, pos, _⟩ := st.body.lookupHead _ (by rw [waits]; intro h; cases h)
  obtain ⟨t'', ht'', occ, pos''⟩ := follows.heads _ hop stays t ht slot pos
  obtain rfl := coldWildcard_first_unique st'.body.ordered ht'' ht' (by rw [occ, slot]) pos'' pos'
  exact ⟨waits, t, ht, occ.symm, pos⟩

#print axioms ColdWildcardResolvingFollows.waits
#print axioms ColdWildcardResolvingFollows.waited
end StackGlue.Poll
