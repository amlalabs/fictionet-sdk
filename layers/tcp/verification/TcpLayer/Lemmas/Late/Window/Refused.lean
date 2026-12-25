import TcpLayer.Lemmas.Late.Window.Arrival

/-! # What waits for the window after a segment that the row does not take

The segment writes nothing that a wait reads, but the row may owe its answer, and what waits starts to wait
(`Started`). SND.NXT goes back only for a SYN that is asked for again, before anything can wait. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpEffect (TimerRuns TimerStep)

set_option autoImplicit false

namespace TcpLayerTopInv

variable {Bf Rn : Type} {row next : conn.Conn Bf Rn}

/-- What the row keeps when it does not take a segment. -/
structure Untaken (row next : conn.Conn Bf Rn) (nx : U64) : Prop where
  state : next.state = row.state
  send : next.send = { row.send with next := nx }
  cursor : nx = row.send.next ∨ (nx = row.send.iss ∧ row.send.una = row.send.iss)
  buffer : next.send_buffer = row.send_buffer
  sendCold : next.send_cold = row.send_cold
  retrans : next.retrans = row.retrans
  resend : next.resend = row.resend
  retransmit : next.timers.retransmit = row.timers.retransmit
  persist : next.timers.persist.val ≤ row.timers.persist.val
  rtt : next.rtt = row.rtt
  wakes : ∀ {clock : U64}, PersistWake clock row → PersistWake clock next
  hold : next.ecn.timer_hold = row.ecn.timer_hold
  owes : row.owes = true → next.owes = true

theorem Untaken.step {nx : U64} (kept : Untaken row next nx)
    (mark : TcpEffect.MarkKept next row) : TimerStep next { row with now := next.now } := by
  have una : next.send.una = row.send.una := by rw [kept.send]
  have rto : TcpEffect.rtoMs next = TcpEffect.rtoMs row := by
    unfold TcpEffect.rtoMs
    rw [show next.incarnation.rtt = row.incarnation.rtt from kept.rtt]
  have runs : TimerRuns next { row with now := next.now } :=
    { now := rfl
      stamps := congrArg (·.ts_bytes_at) kept.sendCold
      max := congrArg (·.max) kept.send
      iss := congrArg (·.iss) kept.send
      una := (congrArg UScalar.val una).ge
      handoff := (congrArg (·.first_handoff) kept.retrans).symm.trans
      timer := fun _ => .inr ⟨kept.retransmit, congrArg (core.num.U64.saturating_add next.now) rto⟩
      since := .inl (congrArg (·.una_since) kept.retrans)
      settled := TcpEffect.settled_iff.mpr ∘ kept.wakes ∘ TcpEffect.settled_iff.mp }
  have back (nxt : row.send.next = row.send.una → next.send.next = next.send.una)
      (old : (TcpEffect.timerView { row with now := next.now }).Rewound) : (TcpEffect.timerView next).Rewound := by
    refine ⟨nxt old.1, ?_, ?_, ?_⟩ <;> dsimp only [TcpEffect.timerView]
    · rw [kept.send]; exact old.2.1
    · rw [kept.send, kept.sendCold]; exact old.2.2.1
    · rw [kept.send, kept.retrans, kept.resend, kept.buffer]; exact old.2.2.2
  rcases kept.cursor with same | ⟨iss, syn⟩
  · have send : next.send = row.send := by rw [kept.send, same]
    have still : (TcpEffect.timerView next).Still (TcpEffect.timerView { row with now := next.now }) :=
      ⟨congrArg (·.window) send, congrArg (·.una_since) kept.retrans, congrArg (·.retry_since) kept.retrans⟩
    refine ⟨⟨⟨runs, fun _ => back fun at_ => by rw [send]; exact at_, fun moved => absurd (congrArg UScalar.val una).symm moved.ne,
      fun _ _ live => ?_, fun _ _ => .inl still.2.2⟩, fun _ _ _ => ⟨fun _ => still.2.1, fun _ _ => still.2.2⟩⟩, fun _ _ _ => .inl still⟩
    refine ⟨?_, fun waits => ?_, kept.owes, kept.persist, fun on => ⟨kept.hold.trans on, (congrArg UScalar.val kept.retransmit).ge⟩,
      rto, congrArg (·.first_handoff) kept.retrans, mark, (congrArg (·.len) kept.buffer).trans⟩
    · change TcpEffect.Live row.state
      rw [← kept.state]
      exact live
    · dsimp only [TcpEffect.timerView] at waits ⊢
      unfold TcpEffect.waitsWith TcpEffect.finUnsent TcpEffect.unsentOf at waits ⊢
      rw [show next.incarnation.send = row.incarnation.send from send, kept.buffer] at waits
      exact waits
  · exact .of_syn runs syn una (back fun _ => by rw [kept.send]; exact iss.trans syn.symm)

variable {deviceMtu : U32} {M Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {P P' : Prop} {l l' : List (CallsEv Msg)} {nm nm' : Nat} {inc inc' : Inc Msg} {x : Rx}
  {m : RecvMore}

/-- **A segment that is not taken keeps the clause.** -/
theorem WindowWaits.of_untaken {nx : U64} (kept : WindowWaits row inc.agreed (entries inc.log)) (same : Untaken row next nx)
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (matched' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l' nm' next inc')
    (four : HasFourTuple row.state) (live : row.state ≠ .TimeWait)
    (wf : RowSlotWfWith laws config P row) (wf' : ConnectedRowWfWith laws P' next) (started : Started next)
    (wake : PersistWake next.now next)
    (cold : next.cold_mask.val &&& conn.COLD_DEFERRED.val = row.cold_mask.val &&& conn.COLD_DEFERRED.val)
    (opening : row.state = .SynSent ∨ row.state = .SynReceived → row.send.una = row.send.iss)
    (stamps : row.send_cold.ts_bytes_at.val ≤ row.now.val) (later : row.now.val ≤ next.now.val)
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ [.received x m])
    (time : next.now.val ≤ x.t) : WindowWaits next inc'.agreed (entries inc'.log) :=
  kept.of_arrival matched matched' four (same.state ▸ four) (wf.connected four) wf' (same.step cold) started wake opening
    wf.deferred_first stamps later (fun over => absurd (same.state.symm.trans over) live) log (by simp) time (by simp)
    fun _ => agreed ▸ TcpLayerTopAgreedSameBase.same_refl _ _

end TcpLayerTopInv
