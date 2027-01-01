import LinkLayer.Effect.ReceiveLimit.Discovery
import LinkLayer.Top.ReceiveLimit

/-! # A frame within the receive limit is taken as without one -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

/-- The link without a limit gives the same answer, and leaves what the link itself leaves, but for the limit. -/
theorem arrive_fits {link unlimited out : lm.State} {limit : Usize} {now : U64} {frame : Slice U8} {answer}
    (reads : Link.impl.receive_limit lm.mem link = ok limit) (fits : frame.length ≤ limit.val)
    (lifted : Link.set_receive_limit lm.mem link core.num.Usize.MAX = ok unlimited)
    (ran : lm.takes.arrive unlimited now { bytes := frame } = ok (answer, out)) :
    ∃ next, lm.takes.arrive link now { bytes := frame } = ok (answer, next) ∧
      Link.set_receive_limit lm.mem out limit = ok next := by
  cases Library.ok_inj ((receive_limit_eq lm.mem link).symm.trans reads)
  cases Library.ok_inj ((set_receive_limit_eq lm.mem link _).symm.trans lifted)
  exact ⟨_, (LinkReceiveLimit.receive_fitting_of_run link.receive_limit
    (Nat.not_lt.mp (LinkEffect.slice_len_not_gt_max frame)) fits ran).1, set_receive_limit_eq lm.mem out _⟩

end LinkLayerTop
