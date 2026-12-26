import TcpProtoSpec.SendStream.Part5

/-! # A reset that acknowledges the SYN ends the connection

`reset_ends`: in SYN-SENT, "If the RST bit is set ... If the ACK was acceptable, then ... enter CLOSED state" (RFC 9293
3.10.7.3). The segment has no Timestamps option, so no rule on its echo can refuse it. -/

open TcpProtoSpec

set_option autoImplicit false

namespace TcpTop

variable {net : Network} {cfg : LocalConfig} {a : Agreed} {p : List Event} {x : Rx} {iss : UInt32}

/-- The number behind the ISS is acceptable while the SYN is in flight. -/
theorem acceptable_of_flight {nxt : UInt32} (positive : 0 < (nxt - iss).toNat) (upper : (nxt - iss).toNat < 2 ^ 31) :
    le32 (iss + 1) iss = false ∧ lt32 nxt (iss + 1) = false := by
  have h1 := iss.toNat_lt
  have h2 := nxt.toNat_lt
  simp only [le32, SendStream.lt32_toNat, Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq,
    decide_eq_false_iff_not, ← UInt32.toNat_inj, UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_one,
    Nat.reducePow] at *
  omega

/-- A segment without the Timestamps option echoes nothing. -/
theorem no_echo (plain : x.seg.tsValues = []) : synSentUnsentEcho cfg p x = false := by
  unfold synSentUnsentEcho
  split <;> [rfl; (rw [plain]; split <;> simp_all)]

theorem reset_ends (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe) (recv : RecvOk net cfg a p x)
    (waits : phase a p = .synSent) (selected : (sndState a p).iss = some iss) (rst : x.seg.header.flags.rst = true)
    (ack : x.seg.header.flags.ack = true) (syn : x.seg.header.flags.syn = false) (acks : x.seg.header.ack = iss + 1)
    (plain : x.seg.tsValues = []) : x.d.action = .reset := by
  obtain ⟨_, same, -, positive, upper⟩ := SendStream.synSentFlight_of_eventOk events waits
  cases selected.symm.trans same
  obtain ⟨low, high⟩ := acceptable_of_flight positive upper
  have echo : x.d.rstEcho = none := by
    obtain ⟨-, choice, -⟩ := recv
    rw [rst, plain] at choice
    exact Option.eq_none_iff_forall_ne_some.mpr fun v is => by simp [OptionChoice, is] at choice
  have action := recv.action
  simp only [discardsSyn, syn, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at action
  have accepted : rstEchoAccepted cfg a p x = true := by simp [rstEchoAccepted, echo]
  simp only [ActionOk, waits, accepted, no_echo plain, ack, rst, acks, selected, Option.getD_some, low, high] at action
  simpa using action

#print axioms reset_ends

end TcpTop
