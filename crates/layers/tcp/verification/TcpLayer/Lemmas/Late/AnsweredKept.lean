import TcpLayer.Inv.TopInv.ResendKept
import TcpLayer.Lemmas.Late.Answered

/-! # Steps after which every expiry stays answered

A step logs entries at the end of its row's log. With no expiry among them, and no octet outstanding that was not
outstanding before, every expiry that was answered stays answered. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerLetGo

/-- Every expiry stays answered in a log grown by `es`. -/
theorem answered_kept {inc inc' : Inc Msg} {es : List (Entry Msg)} (log : entries inc'.log = entries inc.log ++ es)
    (quiet : ∀ t, .timerExpired t ∉ es)
    (shrinks : ∀ y, outstanding (sndState inc'.agreed inc'.proto) y = true →
      outstanding (sndState inc.agreed inc.proto) y = true)
    (answered : RetransmittedOnExpiry inc.agreed (entries inc.log)) :
    RetransmittedOnExpiry inc'.agreed (entries inc'.log) := by
  have shrinks : ∀ y, outstanding (sndState inc'.agreed (proj (entries inc'.log))) y = true → _ := shrinks
  rw [log] at shrinks ⊢
  exact answered_append (answered_agreed _ answered) quiet fun y out => .inl
    ((TcpLayerTopDataAgreedIndep.outstanding_agreed _ _ _ y).trans (shrinks y out))

/-- With nothing outstanding every expiry is answered. -/
theorem answered_of_idle {inc : Inc Msg} (none_ : earliestOutstanding inc.agreed inc.proto = none) :
    RetransmittedOnExpiry inc.agreed (entries inc.log) :=
  answered_of_none none_

/-- An expiry before anything was sent or received is of no segment. -/
theorem answered_of_start {a : Agreed} {tr es : List (Entry Msg)} (start : proj tr = [])
    (quiet : ∀ t, .timerExpired t ∉ es) : RetransmittedOnExpiry a (tr ++ es) := by
  intro i t y expired waits
  have inside : i < tr.length := by
    by_contra past
    rw [List.getElem?_append_right (by omega)] at expired
    exact quiet t (List.mem_of_getElem? expired)
  have none_ : proj (tr.take i) = [] :=
    List.prefix_nil.mp (start ▸ (List.take_prefix i tr).filterMap Entry.event?)
  rw [List.take_append_of_le_length inside.le, none_] at waits
  exact nomatch waits

end TcpLayerLetGo
