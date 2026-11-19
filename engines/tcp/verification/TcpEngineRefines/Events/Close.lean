import TcpEngineRefines.Events.Abort

/-! # CLOSE where no FIN is sent (RFC 9293 section 3.10.4)

`close_core_quiet`: the `.close` command, Mid -> Mid against
`TcpSpec.stepCore`, in every state where CLOSE sends no FIN. CLOSED answers
"connection does not exist"; PENDING rejects the request; LISTEN and
SYN-SENT flush and answer "closing" and "closed"; FIN-WAIT-1 and
FIN-WAIT-2 answer "ok" or "closing" as the choice says; CLOSE-WAIT with a
close already queued, CLOSING, LAST-ACK and TIME-WAIT answer "closing".

The other three arms (SYN-RECEIVED, ESTABLISHED, and CLOSE-WAIT with no
close queued) queue the close and call `send_fin`; they follow on fork C's
`send_fin` proof.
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
    (rcvBound : t.rcvNext + 2 ^ 32 < 2 ^ 63) (recv : RECV.val < 2 ^ 32)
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
  · exact reject_mid W mid rcvBound recv synExact
  · obtain ⟨s', h, m⟩ := flush_then_mid W mid rcvBound recv (.Error .Closing) .Closed
    exact ⟨s', by simpa [rules.Tcp.fail] using h, by simpa [notice, error] using m⟩
  · obtain ⟨s', h, m⟩ := flush_then_mid W mid rcvBound recv (.Error .Closing) .Closed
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
    (rcvBound : t.rcvNext + 2 ^ 32 < 2 ^ 63) (recv : RECV.val < 2 ^ 32)
    (synExact : ∀ x, s.retained_syn = some x → PayloadExact W.view x.payload)
    (quiet : ¬ closeSendsFin t) :
    ∃ s', rules.Tcp.command_core W.asRef W.asMut W.clone W.services s .Close =
        ok ((TcpSpec.stepCore t c .close).2.2, s') ∧
      Mid W s' a (TcpSpec.stepCore t c .close).1 (TcpSpec.releasedBy t c .close)
        (TcpSpec.stepCore t c .close).2.1 := by
  obtain ⟨s', h, m⟩ := close_mid_quiet W c hc mid rcvBound recv synExact quiet
  refine ⟨s', ?_, ?_⟩
  · have hf : (TcpSpec.stepCore t c .close).2.2 = false := by
      unfold closeSendsFin at quiet
      simp only [TcpSpec.stepCore]
      cases h : t.state <;> simp_all [TcpSpec.quiet]
    simp only [rules.Tcp.command_core, h, bind_ok, hf]
  · simpa only [TcpSpec.releasedBy] using m

#print axioms close_mid_quiet
#print axioms close_core_quiet

end TcpEngineRefines
