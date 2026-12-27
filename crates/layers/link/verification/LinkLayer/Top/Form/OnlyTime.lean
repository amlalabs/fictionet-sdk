import RfcFormLinkCalls

/-! # Events by which only time passes for the link -/

set_option autoImplicit false

namespace LinkLayerState

/-- `es` moves the clock to `now` and drops ARP entries out of date by then, nothing else. -/
def OnlyTime (now : Nat) (es : List _root_.Link.Calls.Ev) : Prop :=
  ∀ e ∈ es, e = .tick now ∨ ∃ entry after, e = .station (.flush now entry after)

end LinkLayerState
