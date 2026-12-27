import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Row.Recovery.Ack.AdvEnterSyncs
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.Received

/-! # The log side of the budget gate across an ACK (`TcpLayerTopRowRecoveryAckGate`)

The partial-ACK clause of `TcpLayerTopRowRecovery.FastGate` reads `SeenAck`: an ACK of new data
logged while the active loss episode runs, from the episode's opening. Across an arrival that
keeps the episode open (a partial ACK, RFC 6582 section 3.2 step 3, or an ACK of nothing new)
the opening is kept over the received entry and the reaction entries after it, and the partial
ACK itself is such an ACK.
-/

open TcpProtoSpec
open Machines Machines.Calls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowRecoveryAckGate

open TcpLayerTopRowRecovery

/-- Reaction entries keep an open loss episode open, from the same opening. -/
theorem lossEpisode_reaction_open (a : Agreed) (tr es : List (Entry Msg))
    (q : ∀ e ∈ es, Reaction e) (h0 : (lossEpisode a tr).1.isSome = true) :
    (lossEpisode a (tr ++ es)).1.isSome = true ∧
      lossEpisodeStart a (tr ++ es) = lossEpisodeStart a tr := by
  induction es generalizing tr with
  | nil => rw [List.append_nil]; exact ⟨h0, rfl⟩
  | cons e es ih =>
    have he := q e List.mem_cons_self
    have step : (lossEpisode a (tr ++ [e])).1.isSome = true ∧
        lossEpisodeStart a (tr ++ [e]) = lossEpisodeStart a tr := by
      rcases he with qe | ⟨t, y, rfl⟩
      · rw [lossEpisode_snoc_quiet a tr e qe]
        exact ⟨h0, lossEpisodeStart_snoc_of_eq a tr e (lossEpisode_snoc_quiet a tr e qe) qe.2.2.2⟩
      · have s1 := TcpLayerTopRowRecoveryAck.lossEpisode_isSome_of_lossDetected a tr
          [Entry.lossDetected t y] (fun x hx => by
            rw [List.mem_singleton] at hx; subst hx; exact Or.inr ⟨t, y, rfl⟩)
          ⟨t, y, List.mem_singleton_self _⟩
        exact ⟨s1, lossEpisodeStart_snoc_of_some a tr _ h0 s1⟩
    obtain ⟨s1, s2⟩ := step
    obtain ⟨r1, r2⟩ := ih (tr ++ [e]) (fun x hx => q x (List.mem_cons_of_mem e hx)) s1
    rw [show tr ++ e :: es = (tr ++ [e]) ++ es by simp]
    exact ⟨r1, r2.trans s2⟩

/-- An arrival after which the episode is still open, then reaction entries: the opening is
kept. -/
theorem lossEpisodeStart_received_open (a : Agreed) (tr es : List (Entry Msg)) (x : Rx)
    (m : RecvMore) (q : ∀ e ∈ es, Reaction e) (h0 : (lossEpisode a tr).1.isSome = true)
    (h1 : (lossEpisode a (tr ++ [.received x m])).1.isSome = true) :
    lossEpisodeStart a (tr ++ .received x m :: es) = lossEpisodeStart a tr := by
  rw [show tr ++ .received x m :: es = (tr ++ [.received x m]) ++ es by simp]
  rw [(lossEpisode_reaction_open a _ es q h1).2]
  exact lossEpisodeStart_snoc_of_some a tr _ h0 h1

/-- An ACK of new data in the open episode, kept open after it, is a `SeenAck` of the log it
ends with its reaction entries. -/
theorem SeenAck.of_ack (a : Agreed) (tr es : List (Entry Msg)) (x : Rx) (m : RecvMore)
    (q : ∀ e ∈ es, Reaction e) (ack : acksNew a (proj tr) x = true)
    (h0 : (lossEpisode a tr).1.isSome = true)
    (h1 : (lossEpisode a (tr ++ [.received x m])).1.isSome = true) :
    SeenAck a (tr ++ .received x m :: es) := by
  have start := lossEpisodeStart_received_open a tr es x m q h0 h1
  unfold SeenAck
  rw [List.any_eq_true]
  refine ⟨tr.length, List.mem_range.mpr (by simp), ?_⟩
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
  simp only [List.take_left, ack, h0, start, beq_self_eq_true, Bool.and_self]

/-- An old `SeenAck` over an arrival that keeps the episode open, then reaction entries. -/
theorem SeenAck.received_open {a : Agreed} {tr es : List (Entry Msg)} {x : Rx} {m : RecvMore}
    (h : SeenAck a tr) (q : ∀ e ∈ es, Reaction e) (h0 : (lossEpisode a tr).1.isSome = true)
    (h1 : (lossEpisode a (tr ++ [.received x m])).1.isSome = true) :
    SeenAck a (tr ++ .received x m :: es) :=
  h.append (lossEpisodeStart_received_open a tr es x m q h0 h1)

end TcpLayerTopRowRecoveryAckGate
