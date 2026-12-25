import FictionetLayerTcp.Groups.conn_Fin

/-! # SND.WND as taken and the highest edge offered, in the row and in the log

The row keeps the window of the peer three ways: `send.taken` is SND.WND (RFC 9293 section
3.10.7.4), an offset from SND.UNA; `send.edge` is the highest right edge the peer has offered, past
which no octet goes (RFC 7323 section 2.4); and `send.window` is what is left of the last window
taken, the octets from SND.UNA to its right edge. -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace TcpLayerTopInv

/-- The window fields of a row against SND.WND `wnd` and the highest offered edge `best` of its
log. Until the peer offers an edge there is no SND.WND either, and `edge` is 2^32,
where the first cycle of positions begins, or less. No window is wider than 65535 * 2^14 octets
(RFC 7323 section 2.3). From
the first offer on `edge` is the highest one, at or past SND.UNA and within 2^30 of it. `taken` is
SND.WND, and while our SYN is not acknowledged that window ends by `edge`. Once our SYN is
acknowledged `window` follows from the others: SND.WND less the octets acknowledged since SND.WL2,
that is, since the segment that set it. -/
structure EdgeSync (iss una wl2 window taken edge : U64)
    (wnd : Option (UInt32 × UInt32 × Nat)) (best : Option UInt32) : Prop where
  unset : best = none → wnd = none ∧ edge.val ≤ 4294967296
  taken_le : taken.val ≤ 1073725440
  taken_eq : ∀ w, wnd = some w → w.2.2 = taken.val
  best_eq : best ≠ none → best = some (UInt32.ofNat edge.val)
  una_le : best ≠ none → una.val ≤ edge.val
  edge_lt : best ≠ none → edge.val < una.val + 1073741824
  first : wnd ≠ none → una = iss → una.val + taken.val ≤ edge.val
  window_eq : iss.val < una.val →
    wl2.val ≤ una.val ∧ window.val = taken.val - (una.val - wl2.val)

end TcpLayerTopInv
