import TcpLayer.Lemmas.AgreedSame.Cong.Fns
import TcpLayer.Lemmas.AgreedSame.Rtt.Fns
import TcpLayer.Lemmas.AgreedSame.User.Common
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Cong.Fns
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Rtt.Fns
import TcpLayer.Lemmas.Row.Recovery.Base.TimerStart

/-! # What started a timer does not turn on options the log has not used -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTimerStart TcpLayerTopAgreedSameBase

set_option autoImplicit false

namespace TcpLayerTopRowRecovery

/-- Both agreements read the log before an entry, and the entry, the same. -/
structure TimerReads (a a' : Agreed) (before : List (Entry Msg)) (x : Rx) : Prop where
  new : acksNew a' (proj before) x = acksNew a (proj before) x
  reduced : ∀ j, reducedThisWindow a' (before.take j) = reducedThisWindow a (before.take j)
  sent : ∀ j, sentNew a' (before.take j) = sentNew a (before.take j)
  acked : ackedStreamOffset a' (proj before) = ackedStreamOffset a (proj before)
  zero : zeroWindowRegime a' (proj before) = zeroWindowRegime a (proj before)
  zeroNext : x.d.action = .process →
    zeroWindowRegime a' (proj before ++ [.received x]) = zeroWindowRegime a (proj before ++ [.received x])
  first : earliestOutstanding a' (proj before) = earliestOutstanding a (proj before)

variable {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg} {a a' : Agreed}
  {before : List (Entry Msg)} {e : Entry Msg}

theorem startsTimer_agreed {y : UInt32} (reads : ∀ x more, e = .received x more → TimerReads a a' before x)
    (waits : earliestRtoPosition a' before = earliestRtoPosition a before)
    (starts : startsTimer a before y e) : startsTimer a' before y e := by
  cases e with
  | received x more =>
    obtain ⟨new, reduced, sent, acked, zero, zeroNext, first⟩ := reads x more rfl
    have reducedNow := reduced before.length
    have sentNow := sent before.length
    rw [List.take_length] at reducedNow sentNow
    rcases starts with new_ | ⟨⟨act, ece, may, red, cwnd⟩, below⟩ | ⟨ack, act, zero_, none_⟩
    · exact Or.inl (new.trans new_)
    · refine Or.inr (Or.inl ⟨⟨act, ece, may, reducedNow.trans red, cwnd⟩, fun j y m at_ earlier => ?_⟩)
      obtain ⟨act', ece', may', red', cwnd'⟩ := earlier
      rw [sent, sentNow, acked]
      exact below j y m at_ ⟨act', ece', may', (reduced j).symm.trans red', cwnd'⟩
    · exact Or.inr (Or.inr ⟨ack, act, by rw [zero, zeroNext act]; exact zero_, first.trans none_⟩)
  | timerExpired => unfold startsTimer at starts ⊢; rwa [waits]
  | lowerDeferred => exact ⟨starts.1, waits.trans starts.2⟩
  | _ => exact starts

/-- The start of a timer under another agreement that reads the log the same. -/
theorem StartedBy.agreed {p : RtoProfile} {log : List (Entry Msg)}
    {P Q : List (Entry Msg) → Entry Msg → Prop} {timer : Rat} (started : StartedBy p a log P timer)
    (rto : ∀ pre, pre <+: log → rtoAfter p a pre = rtoAfter p a' pre)
    (new : ∀ k x more, log[k]? = some (.received x more) →
      acksNew a' (proj (log.take k)) x = acksNew a (proj (log.take k)) x)
    (also : ∀ k e, log[k]? = some e → P (log.take k) e → Q (log.take k) e) : StartedBy p a' log Q timer := by
  obtain ⟨k, e, at_, is_, runs, bound⟩ := started
  refine ⟨k, e, at_, also k e at_ is_, runs.imp_right fun none_ j x more here => ?_, ?_⟩
  · have there := none_ j x more here
    rw [← List.take_add] at there ⊢
    rw [List.getElem?_drop] at here
    exact (new _ x more here).trans there
  rwa [← TcpLayerRtoWhole.wholeRto_congr fun pre head => rto pre (head.trans (List.take_prefix _ _))]

theorem TimerStart.agreed (h : TimerStart row inc)
    (rto : ∀ pre, pre <+: entries inc.log →
      rtoAfter tcpEndpointConfig.rto inc.agreed pre = rtoAfter tcpEndpointConfig.rto a' pre)
    (reads : ∀ k x more, (entries inc.log)[k]? = some (.received x more) →
      TimerReads inc.agreed a' ((entries inc.log).take k) x)
    (waits : ∀ k, earliestRtoPosition a' ((entries inc.log).take k) =
      earliestRtoPosition inc.agreed ((entries inc.log).take k))
    (count : ∀ y, retransmissionTimeouts a' (entries inc.log) y =
      retransmissionTimeouts inc.agreed (entries inc.log) y) :
    TimerStart row { inc with agreed := a' } where
  waits f some_ := StartedBy.agreed (h.waits f some_) rto (fun k x more at_ => (reads k x more at_).new) fun k _ at_ =>
    startsTimer_agreed (fun x more is_ => reads k x more (is_ ▸ at_)) (waits k)
  stall f deferred := StartedBy.agreed (h.stall f deferred) rto (fun k x more at_ => (reads k x more at_).new) fun k _ at_ =>
    startsTimer_agreed (fun x more is_ => reads k x more (is_ ▸ at_)) (waits k)
  whole f some_ := by
    have kept := h.whole f some_
    simp only [RunsWhole, ← count] at kept
    exact kept

theorem TimerStart.agreed_same (h : TimerStart row inc) (same : Same inc.agreed a' (proj (entries inc.log))) :
    TimerStart row { inc with agreed := a' } :=
  h.agreed (waits := fun k => (TcpLayerTopAgreedSameUserTimers.earliestRtoPosition_same _ _
      (TcpLayerTopAgreedSameUserCommon.same_take same k)).symm)
    (count := fun y => (TcpLayerTopAgreedSameUserTimers.retransmissionTimeouts_same _ _ same y).symm)
    (fun _ head => TcpLayerTopAgreedSameRttFns.rtoAfter_same _ _ _
      (TcpLayerTopAgreedSameRttFns.same_proj_prefix head same))
    fun k x more at_ => by
      have here := TcpLayerTopAgreedSameUserCommon.same_take same k
      exact ⟨(TcpLayerTopAgreedSameCongFns.acksNew_eqA _ _ here x).symm,
        fun j => (TcpLayerTopAgreedSameCongFns.reducedThisWindow_eqA _ _
          (TcpLayerTopAgreedSameUserCommon.same_take here j)).symm,
        fun j => (TcpLayerTopAgreedSameCongFns.sentNew_eqA _ _
          (TcpLayerTopAgreedSameUserCommon.same_take here j)).symm,
        (TcpLayerTopAgreedSameCongFns.ackedStreamOffset_eqA _ _ here).symm,
        (zeroWindowRegime_agreed_same _ _ here).symm,
        fun _ => (zeroWindowRegime_agreed_same _ _
          (TcpLayerTopAgreedSameUserCommon.same_take_received same at_)).symm,
        (TcpLayerTopAgreedSameCongFns.earliestOutstanding_eqA _ _ here).symm⟩

/-- Before the peer's SYN is taken no agreement is read. -/
theorem TimerStart.agreed_noProc (h : TimerStart row inc)
    (none_ : TcpLayerTopHandshakeSynSentAgreedBase.NoProc (proj (entries inc.log))) :
    TimerStart row { inc with agreed := a' } :=
  h.agreed (waits := fun k => (TcpLayerTopHandshakeSynSentAgreedUserTimers.earliestRtoPosition_noProc _ _
      (TcpLayerTopHandshakeSynSentAgreedCongFns.np_take none_ k)).symm)
    (count := fun y => (TcpLayerTopHandshakeSynSentAgreedUserTimers.retransmissionTimeouts_noProc _ _ none_ y).symm)
    (fun _ head => TcpLayerTopHandshakeSynSentAgreedRttFns.rtoAfter_noProc _ _ _
      (TcpLayerTopHandshakeSynSentAgreedRttFns.noProc_proj_prefix head none_))
    fun k x more at_ => by
      have here := TcpLayerTopHandshakeSynSentAgreedCongFns.np_take none_ k
      have taken : proj ((entries inc.log).take (k + 1)) = proj ((entries inc.log).take k) ++ [.received x] :=
        TcpLayerTopHandshakeSynSentAgreedUserCommon.proj_take_succ_received at_
      exact ⟨(TcpLayerTopHandshakeSynSentAgreedCongFns.acksNew_eqA _ _ here x).symm,
        fun j => (TcpLayerTopHandshakeSynSentAgreedCongFns.reducedThisWindow_eqA _ _ (TcpLayerTopHandshakeSynSentAgreedCongFns.np_take here j)).symm,
        fun j => (TcpLayerTopHandshakeSynSentAgreedCongFns.sentNew_eqA _ _ (TcpLayerTopHandshakeSynSentAgreedCongFns.np_take here j)).symm,
        (TcpLayerTopHandshakeSynSentAgreedCongFns.ackedStreamOffset_eqA _ _ here).symm,
        (TcpLayerTopHandshakeSynSentAgreedBase.zeroWindowRegime_agreed_noProc _ _ here).symm,
        fun _ => (TcpLayerTopHandshakeSynSentAgreedBase.zeroWindowRegime_agreed_noProc _ _
          (taken ▸ TcpLayerTopHandshakeSynSentAgreedCongFns.np_take none_ (k + 1))).symm,
        (TcpLayerTopHandshakeSynSentAgreedCongFns.earliestOutstanding_eqA _ _ here).symm⟩

end TcpLayerTopRowRecovery
