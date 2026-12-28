import TcpLayer.Effect.Arrive.TimerStep
import TcpLayer.Lemmas.AgreedSame.Event.Common
import TcpLayer.Lemmas.Close.Arrive.Rfc.ArriveFinToTimeWait
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.Proc.Burst.Obs.CwndReduced.AckAllowanceAndKeepAlivesSnocCwndReduced
import TcpLayer.Lemmas.Emit.Send.SynAck

/-! # A connection in TIME-WAIT stays there when a segment arrives -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataGeneralGoAckObs

set_option autoImplicit false

namespace TcpLayerNothingLeft

private theorem timeWait_react (a : Agreed) (p : List Event) {ws : List Event} (cwnd : CwndOnly ws) :
    timeWait a (p ++ ws) = timeWait a p ∧ ourFinAcked a (p ++ ws) = ourFinAcked a p := by
  induction ws using List.reverseRecOn with
  | nil => simp
  | append_singleton ws e before =>
    obtain ⟨t, rfl⟩ := cwnd e (by simp)
    have before := before fun e inside => cwnd e (List.mem_append_left _ inside)
    have obs := TcpLayerTopDataProcBurstObs.cwndReduced_proto_obs a (p ++ ws) t
    rw [← List.append_assoc]
    exact ⟨obs.time_wait.trans before.1, obs.our_fin_acked.trans before.2⟩

variable {Bf Rn M Rw Ow : Type} {row next : conn.Conn Bf Rn} {deviceMtu : U32}
  {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {l l' : List (CallsEv Msg)} {nm nm' : Nat} {inc inc' : Inc Msg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}

theorem timeWait_stays (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (matched' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l' nm' next inc')
    (four' : HasFourTuple next.state) (over : row.state = .TimeWait)
    (synced : row.send.iss.val < row.send.una.val) (una : next.send.una = row.send.una)
    (iss : next.send.iss = row.send.iss) (max : next.send.max = row.send.max) (within : row.send.una.val ≤ row.send.max.val)
    (log : entries inc'.log = entries inc.log ++ .received x m :: es) (react : ∀ e ∈ es, ReactEntry e)
    (agreed : (peerSyn inc.proto).isSome = true →
      TcpLayerTopAgreedSameBase.Same inc.agreed inc'.agreed inc.proto) : next.state = .TimeWait := by
  have four : HasFourTuple row.state := by rw [over]; trivial
  have was := matched.state_sync four
  rw [over] at was
  have same := agreed (TcpLayerTopEmitSendSynAck.peerSyn_isSome_of_phase_ge
    (.inr (matched.phase_eq.trans (by rw [rowPhase, over]))))
  have proto : inc'.proto = inc.proto ++ [.received x] ++ proj es := by
    change proj (entries inc'.log) = proj (entries inc.log) ++ [.received x] ++ proj es
    rw [log, TcpLayerTopDataRfc.proj_append, List.append_assoc]; rfl
  have cwnd := cwndOnly_proj react
  have acked : ourFinAcked inc'.agreed inc'.proto = true := by
    have sent : ourFinSeq inc'.proto = ourFinSeq inc.proto := by
      unfold ourFinSeq
      rw [proto, txs_cwnd _ _ cwnd, TcpLayerTopDataRfcRx.txs_snoc_received]
    have fin := was.2.2.2
    unfold ourFinAcked at fin ⊢
    rw [sent, (matched'.snd_sync four' (by rw [iss, max]; omega)).2.1, una,
      ← (matched.snd_sync four (synced.trans_le within)).2.1]
    exact fin
  have stays := TcpLayerTopCloseArriveRfc.timeWait_snoc_received_of_timeWait inc'.agreed inc.proto x
    ((TcpLayerTopAgreedSameEventCommon.timeWait_agreed _ _ same).symm.trans was.1)
    ((timeWait_react inc'.agreed _ cwnd).2.symm.trans (proto ▸ acked))
  have now := (matched'.state_sync four').1
  rw [proto, (timeWait_react inc'.agreed _ cwnd).1, stays] at now
  revert now
  cases next.state <;> simp

end TcpLayerNothingLeft
