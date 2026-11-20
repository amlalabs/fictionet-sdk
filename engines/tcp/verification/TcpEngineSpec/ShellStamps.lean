import TcpEngineSpec.ShellInv

/-!
# Every part of a step keeps E10 (`EStamp`)

`EStamp` (`EStamp.lean`) is E10 with the send-side invariant it is proved
from. The machine's `Inv` carries it. Each part of a step keeps it (the
clock here; the takes and the settle with `Mid` in `ShellInv.lean`), so
`StepWith.mid` (`ShellLaws.lean`) gives it after a whole step, and
`init_estamp` at the start. `shell_laws`
(`ShellLaws.lean`) uses both to keep `Inv`, and `shell_stamps` there states
E10 in every state of every run of `shell` from its start, with no premise
on the arrivals.

RFC 7323 section 4 and RFC 6298 section 3: a record at or below SND.UNA
exists only while SND.UNA = SND.NXT, and every record above SND.UNA is the
end of a retransmission-queue entry. These are `Rel.stale` and the
left-to-right half of `SentView.stamps` (`TcpEngineRefines/Rel.lean`).
-/

namespace TcpSpec

open Machines Aeneas.Std
open TcpSpec.SendReach (Side EngineSide EventFits)
open TcpSpec.Stamps (Stamped EngineStamped)

set_option autoImplicit false

/-! ## The parts of a step -/

section Parts

variable {P : SocketPair} {L : UInt64}

theorem Clock.stamp {c : Choice} {n : Nat} {e e' : Engine} {target : Tick} {did : Bool}
    (clock : Clock engineReserve c n e target did e') (off : c.reopenTimeWait = false)
    (h : Mid P L c e) (clear : e.tcb.Clear) (st : EStamp e) : EStamp e' := by
  induction clock with
  | rest _ => exact st.advance _
  | stall _ _ _ => exact st
  | @service n s target d did s' _ _ room _ ih =>
    obtain ⟨m, c'⟩ := h.own off clear target .poll (Or.inl rfl) room st
    exact ih m c' (st.queue m.fits)
  | out => exact st

end Parts

/-! ## The start -/

section Runs

variable {src : IssSource} {start : Shell}

theorem init_estamp {s : Shell} (init : (shell src engineReserve start).init s) :
    EStamp s.engine := by
  obtain ⟨-, ⟨cfg, recovery, tcb⟩, -, -, -, -, -, -, prev, -, -⟩ := init
  refine ⟨⟨?_, fun old h => by rw [prev] at h; cases h⟩, cfg.sendCapacity, 0, ?_,
    fun old h => by rw [prev] at h; cases h⟩
  · rw [tcb]
    exact Stamps.initial_stamped cfg recovery
  · show Side _ _ _ s.engine.tcb
    rw [tcb]
    exact SendReach.initial_side cfg recovery rfl

end Runs

end TcpSpec
