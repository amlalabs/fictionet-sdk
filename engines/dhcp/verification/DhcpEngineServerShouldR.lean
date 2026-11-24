import DhcpEngineServerStep

/-! # RFC 2131's SHOULDs on a reply, from its MUSTs (`ServerSendShould`)

The Table 3 rule of a code is SHOULD only for the 'message' option (56) and
SHOULD NOT only for T1 and T2 (58, 59) in a DHCPACK to a DHCPINFORM; every
other rule is a MUST, a MUST NOT or a MAY, which `ServerSendMust` already
decides. So a reply that meets `ServerReplyOk` (`ReplyFacts`), carries the
'message' option and, to a DHCPINFORM, no timers, meets the Table 3
SHOULDs (`should_of_must`). `send_should`: with no 'yiaddr' in a DHCPACK to
a DHCPINFORM and the timers `TimersReturned` asks for in a DHCPOFFER or a
DHCPACK to a DHCPREQUEST, it meets `ServerSendShould` with no earlier
offer. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerStep

namespace DhcpServerShouldR

/-- The codes whose Table 3 rule is SHOULD or SHOULD NOT: decided on each of
the 256 codes, for each kind of reply and either answer to whether the
request carries a client identifier. -/
theorem rule_should (s : Dhcp.ServerSend) (c : UInt8) :
    (Dhcp.serverOptionRule s c = .should → c = 56) ∧
    (Dhcp.serverOptionRule s c = .shouldNot →
      (c = 58 ∨ c = 59) ∧ ∃ q, s = .ackInform q) := by
  have hc : c = UInt8.ofNat c.toNat := by
    first
    | exact UInt8.ofNat_toNat.symm
    | simp
  have hlt : c.toNat < 256 := UInt8.toNat_lt c
  generalize c.toNat = n at hc hlt
  subst hc
  cases s <;> rename_i q <;> unfold Dhcp.serverOptionRule <;>
    simp only [Dhcp.ServerSend.req, reduceCtorEq, exists_false, and_false,
      Dhcp.ServerSend.ackInform.injEq, exists_eq', and_true] <;>
    generalize q.has 61 = b <;> revert b <;> revert hlt <;> revert n <;> decide

/-- The Table 3 SHOULDs of a reply, from its MUSTs, the 'message' option and,
in a DHCPACK to a DHCPINFORM, no timers. -/
theorem should_of_must (s : Dhcp.ServerSend) (mm : Dhcp.Message)
    (hmust : ∀ c, (Dhcp.serverOptionRule s c).mustHold (mm.has c))
    (h56 : mm.has 56 = true)
    (hinf : ∀ q, s = .ackInform q → mm.has 58 = false ∧ mm.has 59 = false) :
    ∀ c, (Dhcp.serverOptionRule s c).shouldHold (mm.has c) := by
  intro c
  obtain ⟨hs, hsn⟩ := rule_should s c
  cases hr : Dhcp.serverOptionRule s c with
  | should =>
    rw [hs hr]; exact h56
  | shouldNot =>
    obtain ⟨hc, q, hq⟩ := hsn hr
    rcases hc with rfl | rfl
    · exact (hinf q hq).1
    · exact (hinf q hq).2
  | must => have := hmust c; rw [hr] at this; exact this
  | mustNot => have := hmust c; rw [hr] at this; exact this
  | may => trivial

/-- The MUSTs on a reply's options, from `ServerReplyOk`. -/
theorem must_of_facts {c : server.config.Config} {rx : Dhcp.IPv4} {db : Dhcp.ServerDb}
    {m : Dhcp.Message} {send : Dhcp.ServerSend} {len : Usize} {dest : server.Dest}
    {out' : Slice U8} (h : ReplyFacts c rx db m send len dest out') :
    (∀ t, (Dhcp.serverOptionRule send t).mustHold
      ((msgOf (octs (out'.val.take len.val))).has t)) ∧
    (msgOf (octs (out'.val.take len.val))).xid = send.req.xid := by
  obtain ⟨_, _, ⟨_, _, ⟨_, ⟨_, _, _, _, _, hxid, _, _, _, _, _, _, _, _, hmust, _⟩, _⟩⟩, _⟩⟩ := h
  exact ⟨hmust, hxid⟩

/-- `ServerSendShould` with no earlier offer, from the MUSTs, the 'message'
option, no timers and no 'yiaddr' in a DHCPACK to a DHCPINFORM, and
`TimersReturned` in a DHCPOFFER or a DHCPACK to a DHCPREQUEST. -/
theorem send_should (want : UInt8 → Option Dhcp.Bytes) (s : Dhcp.ServerSend) (mm : Dhcp.Message)
    (hmust : ∀ c, (Dhcp.serverOptionRule s c).mustHold (mm.has c))
    (h56 : mm.has 56 = true)
    (hinf : ∀ q, s = .ackInform q → mm.has 58 = false ∧ mm.has 59 = false ∧ mm.yiaddr = 0)
    (htimes : ∀ q, (s = .offer q ∨ s = .ackRequest q) → Dhcp.TimersReturned want s.req mm) :
    Dhcp.ServerSendShould want s none mm := by
  refine ⟨should_of_must s mm hmust h56 (fun q hq => ⟨(hinf q hq).1, (hinf q hq).2.1⟩), ?_,
    ?_, ?_⟩
  · cases s with
    | ackInform q => exact (hinf q rfl).2.2
    | _ => trivial
  · cases s <;> trivial
  · cases s with
    | offer q => exact htimes q (Or.inl rfl)
    | ackRequest q => exact htimes q (Or.inr rfl)
    | _ => trivial

end DhcpServerShouldR
