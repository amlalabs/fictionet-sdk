import TcpLayer.Lemmas.Row.Edge.Offer
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base

/-! # The first window of an active open

In SYN-SENT no segment has been processed, so the peer has offered no edge. The first one comes
with its `<SYN,ACK>` or, in a simultaneous open, with its `<SYN>`: SND.WND is that segment's
window, unscaled, and the highest edge is its right edge (RFC 7323 section 2.2). -/

open Aeneas Aeneas.Std
open TcpProtoSpec
open TcpLayerTopHandshakeSynSentAgreedBase (NoProc noProc_append_left noProc_snoc_received
  sndShiftNow_noProc)

set_option autoImplicit false

namespace TcpLayerEdge

/-- With no segment processed no edge is offered. -/
theorem maxOfferedEdge_noProc (a : Agreed) :
    ∀ (p : List Event), NoProc p → maxOfferedEdge a p = none := by
  intro p
  induction p using List.reverseRecOn with
  | nil => intro _; rfl
  | append_singleton q e ih =>
    intro quiet
    rw [← ih (noProc_append_left quiet)]
    cases e with
    | received r => exact maxOfferedEdge_not_processed (noProc_snoc_received quiet)
    | _ => exact maxOfferedEdge_not_received (fun _ h => by cases h)

/-- The first segment processed offers the highest edge. -/
theorem maxOfferedEdge_first {a : Agreed} {p : List Event} {e : Event} (quiet : NoProc p) :
    maxOfferedEdge a (p ++ [e]) = offeredEdge a (p, e) := by
  rw [TcpLayerTopEmitOfferedEdgeInv.maxOfferedEdge_append, maxOfferedEdge_noProc a p quiet]
  cases offeredEdge a (p, e) <;> rfl

/-- The `<SYN,ACK>` of our SYN offers SEG.ACK + SEG.WND, its window unscaled. -/
theorem maxOfferedEdge_synAck {a : Agreed} {p : List Event} {x : Rx} (quiet : NoProc p)
    (processed : x.d.action = .process) (ack : x.seg.header.flags.ack = true)
    (syn : (sndState a p).iss.isSome = true)
    (low : le32 (sndState a p).una x.seg.header.ack = true)
    (high : le32 x.seg.header.ack (sndState a p).nxt = true) :
    maxOfferedEdge a (p ++ [.received x]) =
      some (x.seg.header.ack + UInt32.ofNat (peerWindow x.seg 0)) := by
  rw [maxOfferedEdge_first quiet]
  simp [offeredEdge, processed, ack, syn, low, high, sndShiftNow_noProc a quiet]

/-- The `<SYN>` that crosses ours offers SND.UNA + SEG.WND, its window unscaled. -/
theorem maxOfferedEdge_crossing {a : Agreed} {p : List Event} {x : Rx} (quiet : NoProc p)
    (processed : x.d.action = .process) (ack : x.seg.header.flags.ack = false)
    (initial : x.seg.isInitialSyn = true) (syn : (sndState a p).iss.isSome = true)
    (fresh : (sndState a p).wnd = none) :
    maxOfferedEdge a (p ++ [.received x]) =
      some ((sndState a p).una + UInt32.ofNat (peerWindow x.seg 0)) := by
  rw [maxOfferedEdge_first quiet]
  simp [offeredEdge, processed, ack, initial, syn, fresh]

end TcpLayerEdge

namespace TcpLayerTopInv

/-- The first window taken: SND.WND is it, and the highest edge is its right edge. -/
theorem EdgeSync.of_first {iss una wl2 window taken edge : U64} {s k : UInt32}
    (right : edge.val = una.val + taken.val) (width : taken.val ≤ 1073725440)
    (acked : iss.val < una.val → wl2 = una ∧ window = taken) :
    EdgeSync iss una wl2 window taken edge (some (s, k, taken.val))
      (some (UInt32.ofNat una.val + UInt32.ofNat taken.val)) := by
  refine ⟨fun h => (Option.some_ne_none _ h).elim, width, ?_, fun _ => ?_, fun _ => by omega,
    fun _ => by omega, fun _ _ => by omega, fun h => ?_⟩
  · intro w h
    obtain rfl := Option.some.inj h
    rfl
  · rw [right, UInt32.ofNat_add]
  · obtain ⟨rfl, rfl⟩ := acked h
    omega

end TcpLayerTopInv
