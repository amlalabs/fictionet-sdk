import DhcpEngine.Lemmas.Server.Step
import DhcpServerProofs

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
open DhcpServerView DhcpServerInv DhcpServerStep

namespace DhcpServerShouldR

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- The codes whose Table 3 rule is SHOULD or SHOULD NOT: decided on each of
the 256 codes, for each kind of reply and either answer to whether the
request carries a client identifier. -/
theorem rule_should (s : Dhcp.ServerSend) (c : UInt8) :
    (Dhcp.serverOptionRule s c = .should → c = 56) ∧
    (Dhcp.serverOptionRule s c = .shouldNot →
      (c = 58 ∨ c = 59) ∧ ∃ q, s = .ackInform q) := by
  by_cases hc : 50 ≤ c.toNat ∧ c.toNat ≤ 61
  · have hc' : c = UInt8.ofNat c.toNat := UInt8.ofNat_toNat.symm
    have h12 : c.toNat = 50 ∨ c.toNat = 51 ∨ c.toNat = 52 ∨ c.toNat = 53 ∨ c.toNat = 54 ∨
        c.toNat = 55 ∨ c.toNat = 56 ∨ c.toNat = 57 ∨ c.toNat = 58 ∨ c.toNat = 59 ∨
        c.toNat = 60 ∨ c.toNat = 61 := by omega
    rcases h12 with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [hc', h] <;>
      cases s <;> rename_i q <;> cases hq : q.has 61 <;>
      simp [Dhcp.serverOptionRule, Dhcp.ServerSend.req, hq]
  · have hr : Dhcp.serverOptionRule s c = .may ∨ Dhcp.serverOptionRule s c = .mustNot := by
      unfold Dhcp.serverOptionRule
      dsimp only
      split
      all_goals first
        | omega
        | (split <;> simp)
    rcases hr with hr | hr <;> rw [hr] <;> simp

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
  obtain ⟨want, _, _, ⟨hsend, _⟩⟩ := h.2.2.1
  exact ⟨hsend.option_rules, hsend.transaction_id⟩

/-- `ServerSendShould` with no earlier offer, from the MUSTs, the 'message'
option, no timers and no 'yiaddr' in a DHCPACK to a DHCPINFORM, and
`TimersReturned` in a DHCPOFFER or a DHCPACK to a DHCPREQUEST. -/
theorem send_should (self : Dhcp.IPv4 → Prop) (want : UInt8 → Option Dhcp.Bytes)
    (s : Dhcp.ServerSend) (mm : Dhcp.Message)
    (hmust : ∀ c, (Dhcp.serverOptionRule s c).mustHold (mm.has c))
    (h56 : mm.has 56 = true)
    (hinf : ∀ q, s = .ackInform q → mm.has 58 = false ∧ mm.has 59 = false ∧ mm.yiaddr = 0)
    (htimes : ∀ q, (s = .offer q ∨ s = .ackRequest q) → Dhcp.TimersReturned self want s mm) :
    Dhcp.ServerSendShould self want s none mm := by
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

/-- `Holds` for a call that sends no reply and holds no offer it did not
hold before. -/
theorem holds_none (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (config : server.config.Config) (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
        (m : Dhcp.Message) (iface : U32)
    (o : server.Outcome) (s' : server.State M B O D Pl J Po Va Pa Cl Cs Su) (out' : Slice U8)
    (hr : replyOf m o out' = none) (hsub : ∀ h ∈ offersOf inst s', h ∈ offersOf inst s) :
    Holds inst config s m iface o s' out' := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun _ => hsub⟩
  · rw [hr] at hx; cases hx
  · rw [hr] at hx; cases hx

end DhcpServerShouldR
