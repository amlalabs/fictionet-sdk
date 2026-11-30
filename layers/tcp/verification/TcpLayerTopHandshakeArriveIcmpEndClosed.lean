import TcpLayerTopDataGeneralProcHost
import TcpLayerTopTimersTickCloseRow
import TcpLayerTopRowReadsFrame
import TcpLayerTopHandshakeArriveIcmp
import TcpLayerTopClosePullStep
import TcpLayerTopDataReclaim
import TcpLayerTopCloseArriveReopenRfc
import TcpLayerTopHandshakeSynRecvCloseBlocked
import TcpLayerTopHandshakeSynRecvCloseStep
import TcpLayerTopHandshakeSynRecvBoundLocal
import TcpLayerTopTimersTickReturnListenLog
import TcpLayerTopHandshakeIcmpNoMatch
import TcpLayerTopHandshakeArriveIcmpNoReduce
import TcpLayerTopTimersTickReturnListenSlot
import TcpLayerTopRowPathNative
import TcpLayerTopRowsInvPlusSteps
import TcpLayerTopDataHostBurst
import TcpLayerTopDataGeneralGoReadsAppend
import TcpLayerTopHandshakeHostLog
import TcpLayerTopCloseArriveOpenFinRfc
import TcpLayerTopDataGeneralGoReactCong
import TcpLayerTopDataProcTail
import TcpLayerTopRouteFree
import TcpLayerTopTimersTickRecordInputs
import TcpLayerTopTimersTickShared
import TcpLayerTopHandshakeArriveIcmpEndLists

/-! # TcpLayerTopHandshakeArriveIcmpEnd: the cold mask and the SYN observers after a closed entry -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeSynSentSpecs
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim
open TcpLayerTopHandshakeIcmpTrace
open TcpLayerTopHandshakeIcmpSpecs
open TcpLayerTopHandshakeArriveIcmp
open TcpLayerTopRecoverable
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveIcmpEnd
open TcpLayerScoreboard (ok_inj)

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
      simp only [conn.COLD_DEFERRED, conn.COLD_IW]; decide
    rw [h0, BitVec.and_zero]; rfl
  · rw [hand_val, hand_val]
    change ((cm.bv &&& ~~~(conn.COLD_DEFERRED.bv ||| conn.COLD_IW.bv)) &&& conn.COLD_TX.bv).toNat = (cm.bv &&& conn.COLD_TX.bv).toNat
    rw [BitVec.and_assoc]
    have h1 : ~~~(conn.COLD_DEFERRED.bv ||| conn.COLD_IW.bv) &&& conn.COLD_TX.bv = conn.COLD_TX.bv := by
      simp only [conn.COLD_DEFERRED, conn.COLD_IW, conn.COLD_TX]; decide
    rw [h1]
  · rw [hand_val, hand_val]
    change ((cm.bv &&& ~~~(conn.COLD_DEFERRED.bv ||| conn.COLD_IW.bv)) &&& conn.COLD_RX.bv).toNat = (cm.bv &&& conn.COLD_RX.bv).toNat
    rw [BitVec.and_assoc]
    have h2 : ~~~(conn.COLD_DEFERRED.bv ||| conn.COLD_IW.bv) &&& conn.COLD_RX.bv = conn.COLD_RX.bv := by
      simp only [conn.COLD_DEFERRED, conn.COLD_IW, conn.COLD_RX]; decide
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
