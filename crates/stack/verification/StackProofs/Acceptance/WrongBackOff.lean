import StackProofs.Acceptance.WrongLost

/-! # A SYN that could not go at two expiries

`BackedOff` lets the next SYN wait for the timer that TCP's record gives: it doubled at each expiry, also at those where no SYN
could go. In the record `backedOff` the SYN went at 1 and 1001, was put off at 3001 and 7001, and went at 9000, with a timeout of 8
seconds. A host silent past 17,000 is refused. No theorem carries this to a whole run of the stack. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.TcpAuditR3Witnesses

set_option autoImplicit false

namespace StackAccept

def backedOff : List (Entry fictionet_interface_datagrams.IcmpMessage) :=
  [.sent openSyn sMore, .timerExpired 1001, .sent (mkTx 1001 1000 0 fSyn) sMore, .timerExpired 3001, .lowerDeferred 3001 1000 false,
    .timerExpired 7001, .lowerDeferred 7001 1000 false, .sent (mkTx 9000 1000 0 fSyn) sMore]

/-- Eight seconds after the last SYN the host may still wait. -/
theorem backedOff_waits : WaitsForTimer agreed backedOff (mkTx 9000 1000 0 fSyn) sMore 17000 :=
  ⟨backedOff.take 7, [], rfl, by decide, by simp, by decide +kernel⟩

/-- **A host that stays silent longer is refused.** -/
theorem backedOff_refuted (now : Nat) (late : 17001 ≤ now) (x : Tx) (more : SendMore) : ¬ WaitsForTimer agreed backedOff x more now := by
  rintro ⟨before, after, is, -, none_, soon⟩
  have at_ : backedOff[before.length]? = some (.sent x more) := by rw [is]; simp
  have rest : after = backedOff.drop (before.length + 1) := by rw [is]; simp
  have short : before.length < 8 := (List.getElem?_eq_some_iff.mp at_).1
  have last : before.length = 7 := by
    by_contra other
    have expires : ∀ i < 7, ∃ t, .timerExpired t ∈ backedOff.drop (i + 1) ∨ backedOff[i]? = some (.timerExpired t) ∨
        ∃ y, backedOff[i]? = some (.lowerDeferred t y false) := by
      intro i lt; interval_cases i <;> simp [backedOff]
    obtain ⟨t, mem | no | ⟨_, no⟩⟩ := expires before.length (by omega)
    · exact none_ t (rest ▸ mem)
    · rw [no] at at_; cases at_
    · rw [no] at at_; cases at_
  rw [last] at at_
  obtain ⟨rfl, -⟩ := Entry.sent.inj (Option.some.inj at_)
  have due : ((mkTx 9000 1000 0 fSyn).t : Rat) + wholeRto tcpEndpointConfig.rto agreed backedOff + 1 = 17001 := by decide +kernel
  rw [due] at soon
  exact absurd late (Nat.not_le.mpr (by exact_mod_cast soon))

end StackAccept

#print axioms StackAccept.backedOff_waits
#print axioms StackAccept.backedOff_refuted
