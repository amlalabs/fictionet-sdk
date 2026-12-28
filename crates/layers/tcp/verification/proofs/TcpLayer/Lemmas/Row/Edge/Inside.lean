import TcpLayer.Inv.TopInv.RowDefs.TextKept
import TcpLayer.Inv.TopInv.RowDefs.EdgeSync
import TcpLayer.Effect.Output.FinGoes
import TcpLayer.Effect.Output.SendableUnsent
import TcpProtoSpec.SendStream

/-! # Positions the window fields of a row allow, in the log

What new text and a FIN go by on the row (`openWindow`, `FinRoom`), read against SND.WND and the
highest offered edge of the log (`EdgeSync`). -/

open Aeneas Aeneas.Std
open TcpProtoSpec
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopInv

variable {iss una wl2 window taken edge : U64} {wnd : Option (UInt32 × UInt32 × Nat)}
  {best : Option UInt32}

/-- A position from SND.UNA on and before `edge` lies before the highest edge offered. -/
theorem EdgeSync.before_edge (sync : EdgeSync iss una wl2 window taken edge wnd best) {at_ : Nat}
    (starts : una.val ≤ at_) (inside : at_ < edge.val) :
    ∀ e, best = some e → lt32 (UInt32.ofNat at_) e = true := by
  intro e is
  have set : best ≠ none := by rw [is]; exact Option.some_ne_none _
  have near := sync.edge_lt set
  obtain rfl := Option.some.inj (is.symm.trans (sync.best_eq set))
  rw [TcpProtoSpec.SendStream.lt32_iff]
  simp only [TcpProtoSpec.SendStream.u32_sub_toNat, TcpProtoSpec.SendStream.u32_ofNat_toNat]
  omega

/-- A window the peer set and left open takes no octet only when the highest edge it offered is not past
SND.UNA. -/
theorem EdgeSync.edge_of_shut {send : conn.Sending} {w : UInt32 × UInt32 × Nat}
    (sync : EdgeSync send.iss send.una send.wl2 send.window send.taken send.edge wnd best)
    (set : wnd = some w) (open_ : 0 < w.2.2) (shut : WindowShut send) :
    ∃ e, best = some e ∧ lt32 (UInt32.ofNat send.una.val) e = false := by
  have some_ : best ≠ none := fun none_ => by
    have := (sync.unset none_).1.symm.trans set
    cases this
  have literal := sync.taken_eq w set
  have past := sync.una_le some_
  refine ⟨_, sync.best_eq some_, ?_⟩
  rcases shut with zero | edge
  · omega
  · have same : send.edge.val = send.una.val := by omega
    rw [same, ← Bool.not_eq_true, TcpProtoSpec.SendStream.lt32_iff, TcpProtoSpec.SendStream.u32_sub_toNat]
    omega

/-- Text in the open window ends in what is left of the last window, or in SND.WND before the
highest edge. -/
theorem openWindow_cases {send : conn.Sending} {last : Nat}
    (inside : last ≤ send.una.val + TcpEffect.openWindow send) :
    last ≤ send.una.val + send.window.val ∨
      (last ≤ send.una.val + send.taken.val ∧ last ≤ send.edge.val) := by
  unfold TcpEffect.openWindow at inside
  split at inside <;> omega

/-- A FIN the window has a place for lies in what is left of the last window, in SND.WND before the
highest edge, or at SND.UNA, sent before. -/
theorem EdgeSync.fin_cases {send : conn.Sending} {at_ : Nat}
    (sync : EdgeSync send.iss send.una send.wl2 send.window send.taken send.edge wnd best)
    (set : wnd ≠ none) (place : TcpEffect.FinRoom send at_) :
    at_ < send.una.val + send.window.val ∨
      (at_ < send.una.val + send.taken.val ∧ at_ < send.edge.val) ∨
      (at_ = send.una.val ∧ ∃ finAt, send.fin = .Sent finAt) := by
  rcases place with inside | ⟨inside, before | first⟩ | same
  · exact .inl inside
  · exact .inr (.inl ⟨inside, before⟩)
  · have := sync.first set first
    exact .inr (.inl ⟨inside, by omega⟩)
  · exact .inr (.inr same)

end TcpLayerTopInv
