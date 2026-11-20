import DhcpEngineSpec.Satisfiable
import DhcpEngineSpec.ServerWire

namespace DhcpEngineSpec.ServerRunSemantics

open Dhcp (Bytes IPv4)
open Satisfiable
open ServerWire

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def self : IPv4 → Prop := (· = 0xc0000201)

/-- The protocol view of the server configuration used by the run. -/
def config : Dhcp.ServerConfig where
  explicit := fun _ => none
  recognizesHostParameter := fun _ => false
  perClient := fun _ _ => none
  perClass := fun _ _ => none
  perSubnet := fun _ _ => none
  pool := fun net addr => net = 0xc0000200 ∧ addr = 0xc000020a
  subnetOf := fun addr => addr &&& 0xffffff00
  subnetMask := fun _ => 0xffffff00
  reachable := fun net addr => net = 0xc0000200 ∧ addr = 0xc0000201
  understandsClass := fun _ => false
  understandsVendor := fun _ => false
  canUnicast := fun _ _ => true
  defaultLease := .seconds 3600
  authority := (· = 0xc000020a)

def emptyDb : Dhcp.ServerDb := ⟨fun _ => none, fun _ => False, fun _ => none⟩

theorem offer_wire_must (d : Option Bytes) {w : Dhcp.Message}
    (hw : Interface.ReplyWire discoverWire (offerReply d) w) :
    Dhcp.ServerSendMust self (.offer discoverWire) w ∧ Dhcp.ServerTimesMust w := by
  rcases hw with ⟨⟨ps, hp, _⟩, hr, _, hop, hhops, hhlen, hchaddr, hreserved⟩
  cases ht : w.msgType with
  | none => simp [Interface.ofWire, ht] at hp
  | some t =>
    simp only [Interface.ofWire, ht, Option.map_some, Option.some.injEq] at hp
    have hhtype := congrArg Message.htype hp
    have hxid := congrArg Message.xid hp
    have hsecs := congrArg Message.secs hp
    have hciaddr := congrArg Message.ciaddr hp
    have hgiaddr := congrArg Message.giaddr hp
    have htype := congrArg Message.msgType hp
    have hbroadcast := congrArg Message.broadcast hp
    have hserver := congrArg Message.serverId hp
    have hrequest := congrArg Message.requestedIp hp
    have hlease := congrArg Message.leaseTime hp
    have ht1 := congrArg Message.renewalTime hp
    have ht2 := congrArg Message.rebindingTime hp
    have hclient := congrArg Message.clientId hp
    have hprl := congrArg Message.prl hp
    have hmax := congrArg Message.maximumSize hp
    change t = .offer at htype
    subst t
    change w.htype = 1 at hhtype
    change w.xid = 0x12345678 at hxid
    change w.secs = 0 at hsecs
    change w.ciaddr = 0 at hciaddr
    change w.giaddr = 0 at hgiaddr
    change w.broadcast = true at hbroadcast
    change w.serverId = some 0xc0000201 at hserver
    change w.requestedIp = none at hrequest
    change w.durationOpt 51 = some (.seconds 3600) at hlease
    change w.durationOpt 58 = some (.seconds 1971) at ht1
    change w.durationOpt 59 = some (.seconds 3321) at ht2
    change w.opts 61 = none at hclient
    change w.opts 55 = none at hprl
    change w.u16Opt 57 = none at hmax
    have h50 := no_requestedIp hr hrequest
    have h51 := duration_present hlease
    have h54 := addr_present hserver
    have h55 : w.has 55 = false := by simp [Dhcp.Message.has, hprl]
    have h57 := no_maximumSize hr hmax
    have h61 : w.has 61 = false := by simp [Dhcp.Message.has, hclient]
    have hreq61 : (Dhcp.ServerSend.offer discoverWire).req.has 61 = false := rfl
    have h53 : w.has 53 = true := by
      cases h : w.opts 53 with
      | none => simp [Dhcp.Message.msgType, Dhcp.Message.value, h] at ht
      | some bytes => simp [Dhcp.Message.has, h]
    constructor
    · refine ⟨rfl, hop, hhtype, hhlen, hhops, hxid, hsecs, hciaddr, trivial,
        hreserved, hbroadcast, hgiaddr, hchaddr, ht, ?_, ?_,
        ⟨0xc0000201, hserver, rfl⟩, ?_⟩
      · intro c
        unfold Dhcp.serverOptionRule
        dsimp only
        split <;> first
          | trivial
          | (rename_i hc
             rw [show c = UInt8.ofNat c.toNat from UInt8.ofNat_toNat.symm, hc]
             simp_all [Dhcp.Req.mustHold])
      · intro id h
        cases h
      · simp [hlease]
    · simp only [Dhcp.ServerTimesMust, hlease, ht1, ht2]
      decide

/-- The offered 'yiaddr' 192.0.2.10 is an address a host may have, under
the unsubnetted mask the reply implies by carrying no subnet mask. -/
theorem offer_wire_address (d : Option Bytes) {w : Dhcp.Message}
    (hw : Interface.ReplyWire discoverWire (offerReply d) w) :
    Dhcp.ServerAddressMust (.offer discoverWire) w := by
  rcases hw with ⟨⟨ps, hp, hperm⟩, _⟩
  have hempty : ps.Perm [] := hperm
  cases ht : w.msgType with
  | none => simp [Interface.ofWire, ht] at hp
  | some t =>
    simp only [Interface.ofWire, ht, Option.map_some, Option.some.injEq] at hp
    have hy := congrArg Message.yiaddr hp
    have hps := congrArg Message.parameters hp
    change w.yiaddr = 0xc000020a at hy
    change Interface.parametersOfWire w = ps at hps
    have hmask : w.addrOpt 1 = none := by
      rw [← Interface.subnetMask_parametersOfWire, hps, List.Perm.eq_nil hempty]
      rfl
    show Dhcp.usableAddress w.yiaddr (w.addrOpt 1) = true
    rw [hy, hmask]
    decide

theorem no_selected_parameters {s : Dhcp.ServerSend} {w : Dhcp.Message}
    (hprl : s.req.prl = none) : Dhcp.ServerParamsMust self (fun _ => none) s w := by
  cases s with
  | nak req => trivial
  | offer req | ackRequest req | ackInform req =>
    refine ⟨?_, ?_, ?_⟩
    · intro c _ hreq
      simp [Dhcp.Message.requests, hprl] at hreq
    · intro c v _ hv
      cases hv
    · intro other _ _ _ _ _ _ _ _
      simp [Dhcp.carried]

theorem actual_offer_encoded (d : Option Bytes) (hd : d = some [79, 75] ∨ d = none) :
    ∃ out w, (server exampleServer).send discoverWire ⟨offerReply d, offerDest⟩ = some out ∧
      Interface.ServerDatagram discoverWire (offerReply d) offerDest out ∧
      Interface.Means w (offerReply d) ∧
      Dhcp.ServerEncodeMust self (fun _ => none) (.offer discoverWire) w out.payload := by
  obtain ⟨out, hs, hdatagram⟩ := server_sends_offer d hd
  have hdatagramCopy := hdatagram
  obtain ⟨w, kind, hwire, hkind, _, hc, hb, ho, _⟩ := hdatagramCopy
  have hk : kind = .offer discoverWire := by
    exact (Option.some.inj hkind).symm
  subst kind
  obtain ⟨hmust, htimes⟩ := offer_wire_must d hwire
  exact ⟨out, w, hs, hdatagram, hwire.1, hc, hmust, htimes,
    no_selected_parameters (by rfl), hb, ho, offer_wire_address d hwire⟩

theorem actual_offer_step (d : Option Bytes) (hd : d = some [79, 75] ∨ d = none) :
    ∃ out w, (server exampleServer).send discoverWire ⟨offerReply d, offerDest⟩ = some out ∧
      Interface.Means w (offerReply d) ∧
      Dhcp.ServerStepOk self config 0 0xc0000201 emptyDb discoverWire
        (some (.offer discoverWire, w, out.payload, out.dest)) emptyDb := by
  obtain ⟨out, w, hsend, hdatagram, hmeans, hencode⟩ := actual_offer_encoded d hd
  have hdatagramCopy := hdatagram
  obtain ⟨wire, kind, hwire, _, _, _, _, _, hdest⟩ := hdatagramCopy
  have hlease : w.durationOpt 51 = some (.seconds 3600) := by
    obtain ⟨ps, hp, _⟩ := hmeans
    cases ht : w.msgType with
    | none => simp [Interface.ofWire, ht] at hp
    | some t =>
      simp only [Interface.ofWire, ht, Option.map_some, Option.some.injEq] at hp
      exact congrArg Message.leaseTime hp
  have hlimit : out.payload.length + 28 ≤ 576 := hencode.2.2.2.2.1.2
  refine ⟨out, w, hsend, hmeans, ?_⟩
  constructor
  · change emptyDb.sameLeases emptyDb ∧ (_ ∨ ∃ m, _ ∧ _ ∧ _)
    refine ⟨⟨rfl, rfl⟩, Or.inr ⟨w, rfl, ?_, ?_⟩⟩
    · simp [Dhcp.ServerDb.mayGive, Dhcp.ServerDb.active, emptyDb]
    · refine ⟨.seconds 3600, hlease, fun _ => ?_⟩
      change Dhcp.durLe (.seconds 3600) (.seconds 3600) = true
      decide
  · intro x hx
    cases hx
    refine ⟨⟨fun _ => none, ?_, hencode⟩, ?_, hdatagram.size, ?_, ?_, ?_⟩
    · simp [Dhcp.ServerConfig.SelectOk, Dhcp.ServerConfig.choices,
        Dhcp.ServerConfig.hostReq, Dhcp.ServerConfig.later, config, emptyDb]
    · rw [hdest]
      exact ⟨rfl, rfl, rfl⟩
    · rw [hdest]
      exact hlimit
    · exact ⟨0xc0000201, by rw [hdest]; rfl, rfl⟩
    · rcases hencode.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        ⟨a, ha, hself⟩, _⟩
      refine ⟨a, ha, ?_⟩
      change a = 0xc0000201 at hself
      subst a
      exact ⟨rfl, rfl⟩

theorem server_offer_protocol :
    ∃ d, (d = some [79, 75] ∨ d = none) ∧
      serverStep exampleServer exampleEntropy svCheckDrained (.probe 0xc000020a .clear) =
        (.consumed, svOffered d) ∧
      ∃ out w, (server exampleServer).send discoverWire ⟨offerReply d, offerDest⟩ = some out ∧
        Interface.Means w (offerReply d) ∧
        Dhcp.ServerStepOk self config 0 0xc0000201 emptyDb discoverWire
          (some (.offer discoverWire, w, out.payload, out.dest)) emptyDb := by
  obtain ⟨d, hd, hstep⟩ := server_offer
  exact ⟨d, hd, hstep, actual_offer_step d hd⟩

#print axioms offer_wire_must
#print axioms no_selected_parameters
#print axioms actual_offer_encoded
#print axioms actual_offer_step
#print axioms server_offer_protocol

end DhcpEngineSpec.ServerRunSemantics
