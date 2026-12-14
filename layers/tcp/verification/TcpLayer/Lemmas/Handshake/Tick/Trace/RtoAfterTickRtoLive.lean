import TcpProtoSpec.SendStream
import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Handshake.Tick.Trace.EndpointTraceUntimedTickRtoR1On
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser

open TcpProtoSpec
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim
open TcpLayerTopHandshakeIcmpTrace

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeTickTrace

theorem rtoAfter_snoc_timerExpired {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (t : Nat)
    (heo : (earliestRtoPosition a tr).isSome = true) :
    let st := rtoAfter p a tr
    rtoAfter p a (tr ++ [.timerExpired t]) =
      { st with
        rto := match p.cap with | none => 2 * st.rto | some c => min c (2 * st.rto)
        backoffs := st.backoffs + 1
        shortSyn := st.shortSyn || ((awaitingSynAck a (proj tr) ||
          (deferredRtoOrigin a tr).any (·.syn)) && decide (st.rto < 3000)) } := by
  unfold rtoAfter
  rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only [rtoStep]
  rw [proj_snoc_none tr (.timerExpired t) rfl, Bool.and_assoc, Bool.and_not_self, Bool.and_false]
  simp only [Bool.false_eq_true, ↓reduceIte, heo]
  rfl

theorem rtoAfter_tick_rto_live {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (t : Nat) (k : TickKind)
    (hk : k = .rtoOnly ∨ k = .rtoR1Off ∨ k = .rtoR1On)
    (heo : (earliestRtoPosition a tr).isSome = true) :
    let st := rtoAfter p a tr
    rtoAfter p a (tr ++ k.suffix M t) =
      { st with
        rto := match p.cap with | none => 2 * st.rto | some c => min c (2 * st.rto)
        backoffs := st.backoffs + 1
        shortSyn := st.shortSyn || ((awaitingSynAck a (proj tr) ||
          (deferredRtoOrigin a tr).any (·.syn)) && decide (st.rto < 3000)) } := by
  rcases hk with rfl | rfl | rfl
  · exact rtoAfter_snoc_timerExpired p a tr t heo
  · have h : tr ++ [Entry.timerExpired t, .negativeAdvice t] =
        (tr ++ [.timerExpired t]) ++ [.negativeAdvice t] := by simp
    dsimp only [TickKind.suffix]; rw [h]
    rw [rtoAfter_snoc_neutral p a _ (.negativeAdvice t) rfl
      (fun _ _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)]
    exact rtoAfter_snoc_timerExpired p a tr t heo
  · have h : tr ++ [Entry.timerExpired t, .negativeAdvice t, .report t .excessiveRetransmission] =
        ((tr ++ [.timerExpired t]) ++ [.negativeAdvice t]) ++ [.report t .excessiveRetransmission] := by simp
    dsimp only [TickKind.suffix]; rw [h]
    rw [rtoAfter_snoc_neutral p a _ (.report t .excessiveRetransmission) rfl
      (fun _ _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h),
      rtoAfter_snoc_neutral p a _ (.negativeAdvice t) rfl
      (fun _ _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)]
    exact rtoAfter_snoc_timerExpired p a tr t heo

end TcpLayerTopHandshakeTickTrace
