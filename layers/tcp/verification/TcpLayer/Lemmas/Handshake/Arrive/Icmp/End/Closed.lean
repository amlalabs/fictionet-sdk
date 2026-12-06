import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import Endpoints
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Lists
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Effect.Conn.Constants

/-! # TcpLayerTopHandshakeArriveIcmpEnd: the cold mask and the SYN observers after a closed entry -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim
open TcpLayerTopRecoverable
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveIcmpEnd

theorem cold_mask_clear_deferred_bits (cm : U8) :
    ((cm &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_DEFERRED.val) = 0 ∧
    ((cm &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_TX.val) = (cm.val &&& conn.COLD_TX.val) ∧
    ((cm &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_RX.val) = (cm.val &&& conn.COLD_RX.val) := by
  have hand_val : ∀ a b : U8, (a.val &&& b.val) = (a.bv &&& b.bv).toNat := fun a b => by
    change a.bv.toNat &&& b.bv.toNat = (a.bv &&& b.bv).toNat
    rw [BitVec.toNat_and]
  refine ⟨?_, ?_, ?_⟩
  · rw [hand_val]
    change ((cm.bv &&& ~~~(conn.COLD_DEFERRED.bv ||| conn.COLD_IW.bv)) &&& conn.COLD_DEFERRED.bv).toNat = 0
    rw [BitVec.and_assoc]
    have h0 : ~~~(conn.COLD_DEFERRED.bv ||| conn.COLD_IW.bv) &&& conn.COLD_DEFERRED.bv = 0#8 := by
      simp only [conn.COLD_DEFERRED_eq, conn.COLD_IW_eq]; decide
    rw [h0, BitVec.and_zero]; rfl
  · rw [hand_val, hand_val]
    change ((cm.bv &&& ~~~(conn.COLD_DEFERRED.bv ||| conn.COLD_IW.bv)) &&& conn.COLD_TX.bv).toNat = (cm.bv &&& conn.COLD_TX.bv).toNat
    rw [BitVec.and_assoc]
    have h1 : ~~~(conn.COLD_DEFERRED.bv ||| conn.COLD_IW.bv) &&& conn.COLD_TX.bv = conn.COLD_TX.bv := by
      simp only [conn.COLD_DEFERRED_eq, conn.COLD_IW_eq, conn.COLD_TX_eq]; decide
    rw [h1]
  · rw [hand_val, hand_val]
    change ((cm.bv &&& ~~~(conn.COLD_DEFERRED.bv ||| conn.COLD_IW.bv)) &&& conn.COLD_RX.bv).toNat = (cm.bv &&& conn.COLD_RX.bv).toNat
    rw [BitVec.and_assoc]
    have h2 : ~~~(conn.COLD_DEFERRED.bv ||| conn.COLD_IW.bv) &&& conn.COLD_RX.bv = conn.COLD_RX.bv := by
      simp only [conn.COLD_DEFERRED_eq, conn.COLD_IW_eq, conn.COLD_RX_eq]; decide
    rw [h2]

private theorem txs_snoc_closed (p : List Event) (t : Nat) (cause : CloseCause) :
    txs (p ++ [.closed t cause]) = txs p := by
  unfold txs; rw [List.filterMap_append]; simp [Event.tx?]

private theorem rxs_snoc_closed (p : List Event) (t : Nat) (cause : CloseCause) :
    rxs (p ++ [.closed t cause]) = rxs p := by
  unfold rxs; rw [List.filterMap_append]; simp [Event.rx?]

theorem ourSyns_snoc_closed (p : List Event) (t : Nat) (cause : CloseCause) :
    ourSyns (p ++ [.closed t cause]) = ourSyns p := by
  unfold ourSyns; rw [txs_snoc_closed]

theorem peerSyns_snoc_closed (p : List Event) (t : Nat) (cause : CloseCause) :
    peerSyns (p ++ [.closed t cause]) = peerSyns p := by
  have hfs : ∀ {α β : Type} (f : α → Option β) (xs : List α) (e : α), f e = none →
      (xs ++ [e]).findSome? f = xs.findSome? f := by
    intro _ _ f xs e he; induction xs with
    | nil => simp [he]
    | cons a rest ih => simp only [List.cons_append, List.findSome?_cons]; cases f a <;> simp [ih]
  unfold peerSyns
  rw [rxs_snoc_closed, withPrefix_snoc, hfs _ _ _ rfl]

theorem crossingSyns_snoc_closed (p : List Event) (t : Nat) (cause : CloseCause) :
    crossingSyns (p ++ [.closed t cause]) = crossingSyns p := by
  unfold crossingSyns
  rw [ourSyns_snoc_closed, rxs_snoc_closed]

end TcpLayerTopHandshakeArriveIcmpEnd
