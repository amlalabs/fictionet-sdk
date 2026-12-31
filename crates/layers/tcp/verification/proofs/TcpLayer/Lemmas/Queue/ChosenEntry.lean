import RfcFormTcpCalls.OldestTo
import TcpLayer.Inv.TopInv.OwedRing
import TcpLayer.Inv.TopInv.TcpTopRel

/-! # The chosen owed reply is the oldest the text holds on its way -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopInv

/-- The way of the text's entry for an owed reply is the reply's path. -/
theorem OwedItemMatches.way {o : Owed} {entry : QueuedReply} (same : OwedItemMatches o entry) :
    entry.way.1 = TcpLayerTop.localAddrOf o.ends.network ∧ entry.way.2.1 = TcpLayerTop.remoteAddrOf o.ends.network ∧
      o.tos.val = 4 * entry.way.2.2 := by
  cases entry with
  | reply => exact ⟨OwedReplyMatches.destination same, OwedReplyMatches.source same, OwedReplyMatches.tos same⟩
  | conn => exact ⟨OwedConnMatches.source same, OwedConnMatches.destination same, OwedConnMatches.tos same⟩

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow}
  {l : List (CallsEv Msg)}

/-- The invariant places the queue in its storage. -/
theorem ClockInv.owed_ring (inv : ClockInv mem laws config key cookieKey deviceMtu s l) :
    OwedRing (owedLaw laws) s :=
  ⟨inv.owed_start_lt, inv.owed_len_le⟩

/-- The text's entry for the chosen reply is the one it takes for that way. -/
theorem ChosenReply.entry {o : Owed} (chosen : ChosenReply (owedLaw laws) s o)
    (hq : HostQueueInv mem laws s l) {ost : OwedState} (at_ : owedState l = some ost) :
    ∃ entry, OwedItemMatches o entry ∧ ost.replies[(TcpEffect.chosenOwed s).val]? = some entry ∧
      takeOldestTo entry.way ost.replies =
        some (entry, ost.replies.eraseIdx (TcpEffect.chosenOwed s).val) := by
  obtain ⟨_, same, length_, items, -⟩ := hq.owed_match
  obtain rfl := Option.some.inj (at_.symm.trans same)
  obtain ⟨_, entry, read, entryAt, matched⟩ := items _ chosen.below
  obtain rfl := Option.some.inj (chosen.read.symm.trans read)
  refine ⟨entry, matched, entryAt, takeOldestTo_of_first entryAt fun k lt _ otherAt => ?_⟩
  obtain ⟨item, _, itemAt, at_, both⟩ := items k (lt.trans chosen.below)
  obtain rfl := Option.some.inj (otherAt.symm.trans at_)
  refine fun way => chosen.alone k lt item itemAt ?_
  obtain ⟨local_, remote, tos⟩ := both.way
  obtain ⟨local', remote', tos'⟩ := matched.way
  rw [way] at local_ remote tos
  exact Prod.ext (TcpLayerTop.network_ext (local_.symm.trans local') (remote.symm.trans remote'))
    (UScalar.eq_of_val_eq (tos.trans tos'.symm))

end TcpLayerTopInv
