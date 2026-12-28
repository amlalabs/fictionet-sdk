import TcpLayer.Effect.Arrive.TimerStep
import TcpLayer.Lemmas.Data.AgreedIndep
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Emit.Send.SynAck
import TcpLayer.Lemmas.Late.Window.Open

/-! # A processed segment answers the probes of a closed window

The ACK of a processed segment starts the count to R2 again (RFC 9293 section 3.8.6.1), so the row counts no timeout of
a probe that was put off (`uncounted_of_processed`). Until our SYN is acknowledged there is nothing to count. -/

open Aeneas Aeneas.Std fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)

set_option autoImplicit false

namespace TcpLayerTopInv

variable {deviceMtu : U32} {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {P : Prop} {l l' : List (CallsEv Msg)} {nm nm' : Nat} {inc inc' : Inc Msg} {row next : conn.Conn Bf Rn} {x : Rx}
  {m : RecvMore} {es : List (Entry Msg)}

/-- Once our SYN is acknowledged a SYN of the peer has been processed. -/
theorem peerSyn_of_acked (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (four : HasFourTuple row.state)
    (opening : row.state = .SynSent ∨ row.state = .SynReceived → row.send.una = row.send.iss)
    (acked : row.send.iss.val < row.send.una.val) : (peerSyn inc.proto).isSome = true := by
  refine TcpLayerTopEmitSendSynAck.peerSyn_isSome_of_phase_ge (.inr (matched.phase_eq.trans ?_))
  have closed (state : row.state = .SynSent ∨ row.state = .SynReceived) : False :=
    absurd (congrArg UScalar.val (opening state)) acked.ne'
  unfold rowPhase
  cases state : row.state <;> first
    | rfl
    | exact (closed (.inl state)).elim
    | exact (closed (.inr state)).elim
    | (rw [state] at four; exact four.elim)

private theorem windowProbes_react {a : Agreed} (react : ∀ e ∈ es, ReactEntry e) (log : List (Entry Msg)) :
    windowProbes a (log ++ es) = windowProbes a log := by
  induction es generalizing log with
  | nil => rw [List.append_nil]
  | cons e es ih =>
    rw [List.append_cons, ih fun e inside => react e (List.mem_cons_of_mem _ inside)]
    refine windowProbes_quiet ?_
    rcases react e List.mem_cons_self with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial

theorem uncounted_of_processed (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (matched' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l' nm' next inc')
    (four : HasFourTuple row.state) (four' : HasFourTuple next.state) (wf' : ConnectedRowWfWith laws P next)
    (step : TcpEffect.TimerStep next { row with now := next.now }) (live : next.state ≠ .TimeWait)
    (rested : RestedWith true inc'.agreed (entries inc'.log))
    (log : entries inc'.log = entries inc.log ++ .received x m :: es) (react : ∀ e ∈ es, ReactEntry e)
    (taken : x.d.action = .process) (acks : row.send.iss.val < row.send.una.val → x.seg.header.flags.ack = true) :
    ¬ CountsPutOff next := fun counts => by
  have none_ : (windowProbes inc'.agreed (entries inc'.log)).2.2 = none := by
    rw [log, List.append_cons, windowProbes_react react]
    by_cases acked : row.send.iss.val < row.send.una.val
    · rw [windowProbes_acked x m (acks acked) taken]
    · obtain ⟨past, all, -⟩ :=
        TcpLayerNothingLeft.row_acked matched' four' wf' (Bool.and_eq_true_iff.mp rested.1.1).2 rested.1.2
      have sent : row.send.iss.val < row.send.max.val := by
        rw [← show next.send.iss = row.send.iss from step.iss, ← show next.send.max = row.send.max from step.max, ← all]
        exact past
      have young := (matched.snd_sync four sent).2.2.2.1.trans (decide_eq_false acked)
      rw [(TcpLayerTopDataAgreedIndep.sndState_core_agreed_indep inc.agreed inc'.agreed inc.proto).2.2.2] at young
      rw [windowProbes_snoc, windowProbes_eq_none (windowProbes_of_not_synAcked young)]
      dsimp only
      split <;> rfl
  rw [(matched'.window_probe_sync.stall four' live rested.shut).first, ite_eq_right counts.2.1] at none_
  cases none_

end TcpLayerTopInv
