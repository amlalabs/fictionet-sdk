import TcpEngineRefines.Send.SendFin

/-! # CLOSE (RFC 9293 section 3.10.4)

`close_core`: the `.close` command, Mid -> Mid against `TcpSpec.stepCore`,
in every state.

`close_core_quiet` covers the states where CLOSE sends no FIN. CLOSED
answers "connection does not exist"; PENDING rejects the request; LISTEN
and SYN-SENT flush and answer "closing" and "closed"; FIN-WAIT-1 and
FIN-WAIT-2 answer "ok" or "closing" as the choice says; CLOSE-WAIT with a
close already queued, CLOSING, LAST-ACK and TIME-WAIT answer "closing".

`close_mid_fin` covers the other three: SYN-RECEIVED, ESTABLISHED (which
also moves to FIN-WAIT-1), and CLOSE-WAIT with no close queued queue the
close and call `send_fin` (fork C's `send_fin_mid`), which sends the FIN
once every queued octet has gone.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- CLOSE sends a FIN: SYN-RECEIVED, ESTABLISHED, and CLOSE-WAIT with no
close queued. -/
def closeSendsFin (t : TcpSpec.Tcb) : Prop :=
  t.state = .synReceived ∨ t.state = .established ∨ (t.state = .closeWait ∧ t.closeQueued = false)

/-- RFC 9293 section 3.10.4 (`TcpSpec.stepCore .close`) where CLOSE sends no
FIN. `hc` is the step's choice (`Frame.choice`). -/
theorem close_mid_quiet (W : World B S)
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (c : TcpSpec.Choice) (hc : choice s.choice = c) (mid : Mid W s a t [] [])
    (rcvBound : t.rcvNext + 2 ^ 32 < 2 ^ 63)
    (synExact : ∀ x, s.retained_syn = some x → PayloadExact W.view x.payload)
    (quiet : ¬ closeSendsFin t) :
    ∃ s', rules.Tcp.close W.asRef W.asMut W.clone W.services s = ok s' ∧
      Mid W s' a (TcpSpec.stepCore t c .close).1 [] (TcpSpec.stepCore t c .close).2.1 := by
  have r := mid.body.tcb
  have hst := r.state
  have hq := r.closeQueued
  have hok : s.choice.close_ok = c.closeOk := by rw [← hc]; rfl
  unfold closeSendsFin at quiet
  unfold rules.Tcp.close
  simp only [TcpSpec.stepCore]
  cases hs : s.tcb.state <;> rw [hs] at hst <;> simp only [state] at hst <;> rw [← hst] at quiet ⊢ <;>
    simp only []
  · obtain ⟨s1, h1, -, m1⟩ := fail_mid W mid .Nonexistent (by simp)
    exact ⟨s1, h1, by simpa [error] using m1⟩
  · exact reject_mid W mid rcvBound synExact
  · obtain ⟨s', h, m⟩ := flush_then_mid W mid rcvBound (.Error .Closing) .Closed
    exact ⟨s', by simpa [rules.Tcp.fail] using h, by simpa [notice, error] using m⟩
  · obtain ⟨s', h, m⟩ := flush_then_mid W mid rcvBound (.Error .Closing) .Closed
    exact ⟨s', by simpa [rules.Tcp.fail] using h, by simpa [notice, error] using m⟩
  · exact absurd (Or.inl rfl) quiet
  · exact absurd (Or.inr (Or.inl rfl)) quiet
  all_goals first
    | (rw [hok]
       cases c.closeOk
       · obtain ⟨s1, h1, -, m1⟩ := fail_mid W mid .Closing (by simp)
         exact ⟨s1, by simpa using h1, by simpa [error] using m1⟩
       · obtain ⟨s1, h1, -, m1⟩ := tell_mid W mid .Ok (by simp)
         exact ⟨s1, by simpa using h1, by simpa [notice] using m1⟩)
    | (have hcq : t.closeQueued = true := by
         cases h : t.closeQueued
         · exact absurd (Or.inr (Or.inr ⟨rfl, h⟩)) quiet
         · rfl
       rw [hq, hcq]
       obtain ⟨s1, h1, -, m1⟩ := fail_mid W mid .Closing (by simp)
       exact ⟨s1, by simpa using h1, by simpa [error] using m1⟩)
    | (obtain ⟨s1, h1, -, m1⟩ := fail_mid W mid .Closing (by simp)
       exact ⟨s1, h1, by simpa [error] using m1⟩)

/-- The `.close` command where it sends no FIN, Mid -> Mid against
`TcpSpec.stepCore`. -/
theorem close_core_quiet (W : World B S)
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (c : TcpSpec.Choice) (hc : choice s.choice = c) (mid : Mid W s a t [] [])
    (rcvBound : t.rcvNext + 2 ^ 32 < 2 ^ 63)
    (synExact : ∀ x, s.retained_syn = some x → PayloadExact W.view x.payload)
    (quiet : ¬ closeSendsFin t) :
    ∃ s', rules.Tcp.command_core W.asRef W.asMut W.clone W.services s .Close =
        ok ((TcpSpec.stepCore t c .close).2.2, s') ∧
      Mid W s' a (TcpSpec.stepCore t c .close).1 (TcpSpec.releasedBy t c .close)
        (TcpSpec.stepCore t c .close).2.1 := by
  obtain ⟨s', h, m⟩ := close_mid_quiet W c hc mid rcvBound synExact quiet
  refine ⟨s', ?_, ?_⟩
  · have hf : (TcpSpec.stepCore t c .close).2.2 = false := by
      unfold closeSendsFin at quiet
      simp only [TcpSpec.stepCore]
      cases h : t.state <;> simp_all [TcpSpec.quiet]
    simp only [rules.Tcp.command_core, h, bind_ok, hf]
  · simpa only [TcpSpec.releasedBy] using m

/-- Queueing a close keeps the send side's shape: CLOSE queues one only
from a state that holds sequence space, into another such state, and
leaves SND.NXT, the unsent text, the queue and the FIN alone. -/
theorem SendShape.queueClose {t : TcpSpec.Tcb} {st : TcpSpec.State}
    (holds : TcpSpec.holdsSequence t.state = true) (held : TcpSpec.holdsSequence st = true)
    (base : Int) (text : List UInt8) (c : SendShape base text t) :
    SendShape base text { t with closeQueued := true, state := st } :=
  { cursor := fun _ => c.cursor holds
    packed := c.packed
    fin := fun h => ⟨rfl, (c.fin h).2⟩
    quiet := fun h => absurd (h.symm.trans held) (by decide) }

/-- Queueing a close (`close_queued`, and the state `st`) in the middle of an
event keeps the relation. -/
theorem queue_close_mid (W : World B S)
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx) (st : types.State)
    (holds : TcpSpec.holdsSequence t.state = true)
    (held : TcpSpec.holdsSequence (state st) = true)
    (hrtt : RttRel s.tcb.rtt s.tcb.rtt_config s.tcb.ceiling t.rtt t.synRetransmitted (state st)) :
    Mid W { s with tcb := { s.tcb with state := st, close_queued := true } } a
      { t with closeQueued := true, state := state st } rel fx :=
  mid_body mid { mid.body.tcb with state := rfl, closeQueued := rfl, rtt := hrtt }
    (by constructor <;> rfl) (SendShape.queueClose holds held)

/-- The send-side invariant reads neither `closeQueued` nor more of the state
than whether it holds sequence space and is SYN-SENT. -/
theorem side_queue_close {SS Y D : Nat} {t : TcpSpec.Tcb} {st : TcpSpec.State}
    (side : TcpSpec.SendReach.Side SS Y D t)
    (held : TcpSpec.holdsSequence st = TcpSpec.holdsSequence t.state)
    (syn : (st = .synSent) = (t.state = .synSent)) :
    TcpSpec.SendReach.Side SS Y D { t with closeQueued := true, state := st } :=
  TcpSpec.SendReach.Side.of_view side (by simp only [TcpSpec.SendReach.view, held, syn])

/-- RFC 9293 section 3.10.4 (`TcpSpec.stepCore .close`) where CLOSE sends a
FIN. `pos` is the relation's `Positions` and `side` the spec's send-side
invariant, both at the event's start. -/
theorem close_mid_fin (W : World B S)
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (c : TcpSpec.Choice) (mid : Mid W s a t [] [])
    (pos : Positions t) {SS Y D : Nat} (side : TcpSpec.SendReach.Side SS Y D t)
    (fin : closeSendsFin t) :
    ∃ s', rules.Tcp.close W.asRef W.asMut W.clone W.services s = ok s' ∧
      Mid W s' a (TcpSpec.stepCore t c .close).1 [] (TcpSpec.stepCore t c .close).2.1 := by
  have r := mid.body.tcb
  have hst := r.state
  have hq := r.closeQueued
  have go : ∀ st : types.State, TcpSpec.holdsSequence t.state = true →
      TcpSpec.holdsSequence (state st) = TcpSpec.holdsSequence t.state →
      (state st = .synSent) = (t.state = .synSent) →
      RttRel s.tcb.rtt s.tcb.rtt_config s.tcb.ceiling t.rtt t.synRetransmitted (state st) →
      ∃ s', rules.Tcp.send_fin W.asRef W.asMut W.clone W.services
          { s with tcb := { s.tcb with state := st, close_queued := true } } = ok s' ∧
        Mid W s' a (TcpSpec.sendFin { t with closeQueued := true, state := state st }).1 []
          (TcpSpec.sendFin { t with closeQueued := true, state := state st }).2 := by
    intro st holds held syn hrtt
    obtain ⟨s', h, m⟩ := send_fin_mid W
      (queue_close_mid W mid st holds (held.trans holds) hrtt)
      (side_queue_close side held syn) pos.sendWindow pos.scale (by simp)
    exact ⟨s', h, by simpa using m⟩
  have rt := r.rtt
  unfold closeSendsFin at fin
  unfold rules.Tcp.close
  simp only [TcpSpec.stepCore, TcpSpec.quiet]
  cases hs : s.tcb.state <;> rw [hs] at hst <;> simp only [state] at hst <;>
    rw [← hst] at fin rt ⊢ <;> simp only [] <;>
    first
    | (exfalso; simp at fin; done)
    | exact go .SynReceived (by rw [← hst]; rfl) (by rw [← hst]; rfl) (by rw [← hst]; rfl) rt
    | exact go .FinWaitOne (by rw [← hst]; rfl) (by rw [← hst]; rfl) (by rw [← hst]; simp [state])
        (rt.leave (by simp [state]))
    | (have hcq : t.closeQueued = false := by simpa using fin
       rw [hq, hcq]
       exact go .CloseWait (by rw [← hst]; rfl) (by rw [← hst]; rfl) (by rw [← hst]; rfl) rt)

/-- CLOSE never asks for the R2 refresh. -/
theorem close_refresh (t : TcpSpec.Tcb) (c : TcpSpec.Choice) :
    (TcpSpec.stepCore t c .close).2.2 = false := by
  simp only [TcpSpec.stepCore]
  cases t.state <;> simp only [TcpSpec.quiet]
  split <;> rfl

/-- RFC 9293 section 3.10.4: the `.close` command in every state, Mid -> Mid
against `TcpSpec.stepCore`. `hc` is the step's choice (`Frame.choice`),
`pos` the relation's `Positions` and `side` the spec's send-side invariant,
at the event's start. `synExact` is the retained SYN's exact payload until
the core clip lands. -/
theorem close_core (W : World B S)
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (c : TcpSpec.Choice) (hc : choice s.choice = c) (mid : Mid W s a t [] [])
    (pos : Positions t) {SS Y D : Nat} (side : TcpSpec.SendReach.Side SS Y D t)
    (synExact : ∀ x, s.retained_syn = some x → PayloadExact W.view x.payload) :
    ∃ s', rules.Tcp.command_core W.asRef W.asMut W.clone W.services s .Close =
        ok ((TcpSpec.stepCore t c .close).2.2, s') ∧
      Mid W s' a (TcpSpec.stepCore t c .close).1 (TcpSpec.releasedBy t c .close)
        (TcpSpec.stepCore t c .close).2.1 := by
  by_cases fin : closeSendsFin t
  · obtain ⟨s', h, m⟩ := close_mid_fin W c mid pos side fin
    refine ⟨s', ?_, by simpa only [TcpSpec.releasedBy] using m⟩
    simp only [rules.Tcp.command_core, h, bind_ok, close_refresh]
  · exact close_core_quiet W c hc mid pos.rcvHigh synExact fin

#print axioms close_mid_quiet
#print axioms close_core_quiet
#print axioms queue_close_mid
#print axioms close_mid_fin
#print axioms close_core

end TcpEngineRefines
