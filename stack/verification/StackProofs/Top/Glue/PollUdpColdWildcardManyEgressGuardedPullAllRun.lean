import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressGuardedPullAllNative
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressGuardedPullAllTotals
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingPull

/-! # `UdpSockets.pull_all` from each reached stage

Each theorem starts from the literal native call and the history at the sockets
it was called on. It returns every native read in order, the last read that
found nothing, the state after each read, and the history at the sockets that
came back. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSockets" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr

variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- What one `pull_all` did, from the native reads to the history at the state
it returned. `final` describes the native sockets that came back. -/
structure ColdWildcardPullAllDone (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (tick : U64) (history final : ColdWildcardResolvingHistory)
    (u u' : UdpState) (reads : List (ColdWildcardPullRead UM U P Rows Addr))
    (last : ColdWildcardPullRead UM U P Rows Addr) : Prop where
  /-- The native pulls, in order, with the state after each. -/
  native : UdpPullAllReads mem tick (decide (n = 1#usize)) u (reads.map fun r => (r.answer, r.after)) u'
  /-- The read that ended the drain found nothing to report. -/
  ended : last = ⟨.Nothing, .silent, none, u'⟩
  /-- Each read moves the whole history, from the state before the call to the
  state it returned. -/
  trace : ∃ q tagged q' tagged',
    ColdWildcardPullAllTrace mem c₀ facts₀ n tick (history.pullAt u q tagged) (reads ++ [last])
      (final.pullAt u' q' tagged') ∧
    ColdWildcardPullAllTotals (history.pullAt u q tagged) (final.pullAt u' q' tagged') (reads ++ [last])
  /-- Nothing is owed, and no lookup is left that had failed. -/
  settled : u'.send_error = none ∧ final.base.refusal = none ∧ ∀ i hop, final.lookups i ≠ .failed hop
  /-- A row that waited for `hop` still does, with the same wildcard first, unless
  that wildcard was reported as too large. -/
  waits : ∀ i hop, history.lookups i = .resolving hop →
    (∀ r ∈ reads, ∀ occ, occ.slot = i → r.source ≠ .queued occ) →
    final.lookups i = .resolving hop ∧ ∀ t ∈ history.base.tracked, t.occ.slot = i → t.pos = 0 →
      ∃ t' ∈ final.base.tracked, t'.occ = t.occ ∧ t'.pos = 0

end StackGlue.Poll
