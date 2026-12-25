import StackProofs.Acceptance.Sent
import TcpProtoSpec.TcpAuditR3Witnesses.Core

/-! # A SYN lost to a next hop that did not answer

`Unsent.lost` holds till the retransmission timer is due, and no longer: a host that stays silent past that time is refused,
with the expiry on its record or without. No theorem carries this to a whole run of the stack. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.TcpAuditR3Witnesses

set_option autoImplicit false

namespace StackAccept

/-- The SYN went at 1 and was lost, and the timeout is a second. -/
theorem lost_waits : WaitsForTimer agreed [.sent openSyn sMore] openSyn sMore 1001 :=
  ⟨[], [], rfl, by decide, by simp, by decide +kernel⟩

/-- **A host with no expiry on record is refused** from a millisecond after the timer was due. -/
theorem lost_silent_refuted (now : Nat) (late : 1002 ≤ now) (x : Tx) (more : SendMore) :
    ¬ WaitsForTimer agreed [.sent openSyn sMore] x more now := by
  rintro ⟨before, after, is, -, -, soon⟩
  have mem : Entry.sent x more ∈ before ++ .sent x more :: after := by simp
  rw [← is] at mem
  obtain ⟨rfl, rfl⟩ := Entry.sent.inj (List.mem_singleton.mp mem)
  have due : (openSyn.t : Rat) + wholeRto tcpEndpointConfig.rto agreed [.sent openSyn sMore] + 1 = 1002 := by decide +kernel
  rw [due] at soon
  exact absurd late (Nat.not_le.mpr (by exact_mod_cast soon))

/-- **A host whose timer ran out, and that did not send the SYN again, is refused** at any time. -/
theorem expired_refuted (now : Nat) (x : Tx) (more : SendMore) :
    ¬ WaitsForTimer agreed [.sent openSyn sMore, .timerExpired 1001] x more now := by
  rintro ⟨before, after, is, -, none_, -⟩
  cases before with
  | nil => obtain ⟨-, rfl⟩ := List.cons.inj is; exact none_ 1001 (List.mem_singleton_self _)
  | cons _ rest =>
    have rest_ := (List.cons.inj is).2
    cases rest with
    | nil => cases (List.cons.inj rest_).1
    | cons _ _ => simpa using (List.cons.inj rest_).2

end StackAccept

#print axioms StackAccept.lost_waits
#print axioms StackAccept.lost_silent_refuted
#print axioms StackAccept.expired_refuted
