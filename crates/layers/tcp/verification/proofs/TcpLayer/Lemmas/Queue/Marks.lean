import TcpLayer.Effect.Tcp.OwedGoFirst
import TcpLayer.Inv.TopInv.OwedItemMatches
import TcpLayer.Inv.TopInv.OwedRing

/-! # The ring of owed replies, but for their marks

`Tcp::owed_go_first` leaves each reply in its place. -/

open Aeneas Aeneas.Std fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- Without its mark the reply of each place is the same. -/
theorem SameButMarks.places {a b : Slice Owed} (same : SameButMarks a b) (start nth : Nat) :
    (TcpLayerTopInv.ringAt a start nth).map unmarked = (TcpLayerTopInv.ringAt b start nth).map unmarked := by
  unfold TcpLayerTopInv.ringAt
  rw [same.length, ← List.getElem?_map, ← List.getElem?_map, same]

theorem SameButMarks.ring {a b : Slice Owed} (same : SameButMarks a b) {start nth : Nat} {owed : Owed}
    (held : TcpLayerTopInv.ringAt a start nth = some owed) :
    ∃ mark, TcpLayerTopInv.ringAt b start nth = some { owed with goes_first := mark } := by
  have there := same.places start nth
  rw [held] at there
  obtain ⟨other, held', is⟩ := Option.map_eq_some_iff.mp there.symm
  exact ⟨other.goes_first, held'.trans (congrArg (fun o : Owed => some { o with goes_first := other.goes_first }) is)⟩

/-- What a reply is in the record doesn't depend on its mark. -/
theorem _root_.TcpLayerTopInv.OwedItemMatches.marked {owed : Owed} {entry : TcpProtoSpec.HostCalls.QueuedReply}
    (is : TcpLayerTopInv.OwedItemMatches owed entry) (mark : Bool) :
    TcpLayerTopInv.OwedItemMatches { owed with goes_first := mark } entry := by
  cases entry <;> exact { is with }

end TcpEffect
