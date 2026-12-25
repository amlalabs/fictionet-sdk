import TcpLayer.Lemmas.AgreedSame.Cong.Fns
import TcpLayer.Lemmas.AgreedSame.Rtt.Fns
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Cong.Fns
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Sync.NoProcEcn
import TcpLayer.Lemmas.Row.Recovery.Base.HoldStart

/-! # The hold's start does not turn on options the log has not used -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerEcnEcho TcpLayerTopAgreedSameBase
open TcpLayerTopHandshakeSynSentAgreedBase (NoProc)
open TcpLayerTopAgreedSameRttFns (same_take)

set_option autoImplicit false

namespace TcpLayerEcnEcho
variable {a a' : Agreed} {tr es : List (Entry Msg)} {x : Rx} {m : RecvMore}

/-- Before a segment is processed ECN is not agreed, so no echo counts. -/
theorem not_echo_of_noProc (none_ : NoProc (proj tr)) : ¬ EchoAtOne a tr x := fun echo =>
  nomatch (TcpLayerTopHandshakeSynSentCrossingSync.ecnMayMark_noProc none_).symm.trans echo.2.2.1

theorem EchoesCounted.of_noProc (none_ : NoProc (proj tr)) : EchoesCounted a tr := fun j _ _ _ echo =>
  absurd echo (not_echo_of_noProc (TcpLayerTopHandshakeSynSentAgreedCongFns.np_take none_ j))

/-- The first segment that is processed is no echo either. -/
theorem EchoesCounted.first_processed (none_ : NoProc (proj tr)) (noArrival : ∀ y m, .received y m ∉ es) :
    EchoesCounted a (tr ++ .received x m :: es) :=
  (EchoesCounted.of_noProc none_).arrival noArrival fun echo => absurd echo (not_echo_of_noProc none_)

theorem echoAtOne_same (same : Same a a' (proj tr)) : EchoAtOne a' tr x ↔ EchoAtOne a tr x := by
  unfold EchoAtOne
  rw [TcpLayerTopAgreedSameCongFns.reducedThisWindow_eqA a a' same]

theorem EchoesCounted.agreed_same (counted : EchoesCounted a tr) (same : Same a a' (proj tr)) :
    EchoesCounted a' tr := by
  intro j y m at_ echo
  unfold CountedAt
  rw [← TcpLayerTopAgreedSameCongFns.lastReductionOffset_eqA a a' same,
    ← TcpLayerTopAgreedSameCongFns.sentNew_eqA a a' (same_take same j)]
  exact counted j y m at_ ((echoAtOne_same (same_take same j)).mp echo)

theorem EchoHoldsUntil.agreed_same {p : RtoProfile} {ends : Rat} (held : EchoHoldsUntil p a tr ends)
    (same : Same a a' (proj tr)) : EchoHoldsUntil p a' tr ends := by
  obtain ⟨i, x, m, at_, ⟨echo, first⟩, bound, noExpiry⟩ := held
  have before := same_take same i
  refine ⟨i, x, m, at_, ⟨(echoAtOne_same before).mpr echo, fun j y n here earlier => ?_⟩, ?_, noExpiry⟩
  · have then_ := same_take before j
    rw [← TcpLayerTopAgreedSameCongFns.sentNew_eqA a a' then_,
      ← TcpLayerTopAgreedSameCongFns.sentNew_eqA a a' before,
      ← TcpLayerTopAgreedSameCongFns.ackedStreamOffset_eqA a a' before]
    exact first j y n here ((echoAtOne_same then_).mp earlier)
  · rwa [← TcpLayerRtoWhole.wholeRto_congr fun pre head =>
      TcpLayerTopAgreedSameRttFns.rtoAfter_same _ _ _
        (TcpLayerTopAgreedSameRttFns.same_proj_prefix (head.trans (List.take_prefix _ _)) same)]

end TcpLayerEcnEcho

namespace TcpLayerTopRowRecovery

variable {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed}

theorem HoldStart.agreed_same (h : HoldStart row inc) (same : Same inc.agreed a' (proj (entries inc.log))) :
    HoldStart row { inc with agreed := a' } :=
  ⟨fun f => (h.counted f).agreed_same same, fun f on => (h.held f on).agreed_same same, h.timer, h.soon⟩

/-- Before a segment is processed no echo has started a hold. -/
theorem HoldStart.free_of_noProc (h : HoldStart row inc) (none_ : NoProc (proj (entries inc.log)))
    (timed : Timed row) : row.ecn.timer_hold = false := by
  refine Bool.eq_false_iff.mpr fun on => ?_
  obtain ⟨i, _, _, _, echo, -⟩ := h.held timed on
  exact not_echo_of_noProc (TcpLayerTopHandshakeSynSentAgreedCongFns.np_take none_ i) echo.1

/-- The row keeps no hold over the first segment that is processed. -/
theorem HoldStart.first_processed {row' : conn.Conn Bf Rn} {inc' : Inc Msg} {x : Rx} {m : RecvMore}
    (h : HoldStart row inc) (none_ : NoProc (proj (entries inc.log)))
    (log : entries inc'.log = entries inc.log ++ [.received x m]) (timed : Timed row)
    (una : row'.send.una = row.send.una) (smax : row'.send.max = row.send.max)
    (handoff : row'.retrans.first_handoff = row.retrans.first_handoff)
    (retransmit : row'.timers.retransmit = row.timers.retransmit)
    (hold : row'.ecn.timer_hold = row.ecn.timer_hold) (rto : row'.rtt.rto = row.rtt.rto) :
    HoldStart row' inc' := by
  have free := h.free_of_noProc none_ timed
  have free' := hold.trans free
  refine ⟨fun _ => by rw [log]; exact .first_processed none_ (by simp),
    fun _ on => (nomatch free'.symm.trans on), fun _ on => (nomatch free'.symm.trans on),
    fun _ _ idle put => ?_⟩
  obtain ⟨e, member, bound⟩ := h.soon timed free (by rw [← una, ← smax]; exact idle) (handoff ▸ put)
  exact ⟨e, by rw [log]; exact List.mem_append_left _ member, by rw [retransmit, rto]; exact bound⟩

end TcpLayerTopRowRecovery
