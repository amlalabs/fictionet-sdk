import DhcpEngine.Top.Server.Send.Rfc
import DhcpEngine.Top.Server.Check
import DhcpEngine.Top.Check

/-! # The refutation for the SHOULDs on every reply

The mutant `mutReceive` is a `receive` that answers every datagram with a
DHCPOFFER of the message type alone: no 'message' option (56), which RFC
2131 Table 3 makes a SHOULD in every reply. `refutes_nomsg`: the statement
`srvSendRfc` fails for it, on the one-call run from `DhcpServerCheck.s0`,
under the RFC 2131 section 4.3.1 selection (`wantOf`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineRfc DhcpServerCheck

namespace DhcpServerSendCheck

variable {M B O D Pl J : Type}

/-- A DHCPOFFER of the message type alone. -/
def offerBytes : Dhcp.Bytes := Dhcp.Examples.packet [53, 1, 2, 255]

theorem offer_length : offerBytes.length = 244 := by decide +kernel

/-- The offer as translated octets. -/
def offerWire : Slice U8 :=
  DhcpEngineCheck.sl (offerBytes.map fun x => ⟨x.toBitVec⟩)
    (by simp only [List.length_map, offer_length]; decide)

theorem offer_octets :
    List.map (fun x : U8 => (⟨UScalar.bv x⟩ : UInt8)) (offerWire.val.take (244#usize).val) =
      offerBytes := by
  have hl : (244#usize).val = (offerBytes.map fun x => (⟨x.toBitVec⟩ : U8)).length := by
    simp [offer_length]
  rw [hl]
  simp only [offerWire, DhcpEngineCheck.sl_val, List.take_length, List.map_map]
  conv_rhs => rw [← List.map_id offerBytes]
  apply List.map_congr_left
  intro x _
  rfl

/-- Where the offer goes. -/
def dest0 : server.Dest where
  source := DhcpAddress.addr 3232235521#u32
  destination := DhcpAddress.broadcast
  port := 68#u16
  link := .Broadcast

/-- The mutant: a `receive` that answers every datagram with the offer of
the message type alone, changing nothing. -/
def mutReceive (_inst : server.Memory M B O D Pl J) (s : server.Server M B O D Pl J)
    (_payload : Slice U8) (_iface : core.net.ip_addr.Ipv4Addr) (_out : Slice U8) :
    Result (server.Outcome × server.Server M B O D Pl J × Slice U8) :=
  ok (.Reply 244#usize dest0, s, offerWire)

/-- The first step of a run's `ServerRunSendShould`. -/
theorem run_head (self : Dhcp.IPv4 → Prop) (cfg : Dhcp.ServerConfig) (r : Dhcp.ServerRunStep)
    (tr : List Dhcp.ServerRunStep) (h : Dhcp.ServerRunSendShould self cfg (r :: tr)) :
    match r.ev with
    | .recv rxIface req (some x) =>
      ∀ want, cfg.SelectOk
          (match x.1 with
           | .ackInform _ => none
           | _ => r.db.binding (cfg.key req rxIface))
          (Dhcp.netOf req rxIface) req want →
        ∃ prior, Dhcp.ServerSendShould self want x.1 prior x.2.1 ∧
          match x.1 with
          | .ackRequest _ => req.has 54 = true →
            req.requestedIp = some x.2.1.yiaddr ∧
            match prior with
            | some o => Dhcp.offerTo cfg [] (cfg.key req rxIface) = some o ∧
                o.yiaddr = x.2.1.yiaddr
            | none => Dhcp.BindingRetry r.db r.now (cfg.key req rxIface) x.2.1 ∧
                Dhcp.ClassRetry cfg req rxIface x.2.1
          | _ => True
    | _ => True :=
  h 0 (by simp)

/-- Table 3's 'message' SHOULD: every reply carries option 56. -/
theorem message_should (s : Dhcp.ServerSend) (p : Bool)
    (h : (Dhcp.serverOptionRule s 56).shouldHold p) : p = true := by
  cases s <;> simpa [Dhcp.serverOptionRule, Dhcp.Req.shouldHold] using h

/-- RFC 2131 Table 3: a server whose replies carry no 'message' option
breaks the statement on the one-call run from `s0`. -/
theorem refutes_nomsg : ¬ (srvSendRfc @mutReceive) := by
  intro h
  have hrun := h mem (lawful _) (lawful _) (lawful _) (lawful _) (lawful _) cfg arenas0 1000#u64 restored0 s0 new_ok 1
    (fun _ => s0) (fun _ => false) (fun _ => 0#u64) (fun _ => false) (fun _ => Slice.new U8)
    (fun _ => DhcpAddress.unspecified) (fun _ => Slice.new U8) (fun _ => .Reply 244#usize dest0)
    (fun _ => offerWire) rfl
    (by intro i _; simp [mutReceive])
  have h0 := run_head _ _ _ _ hrun
  obtain ⟨_, h1, -⟩ := h0 (DhcpServerChoice.wantOf cfg _ _ _)
    (fun c => DhcpServerChoice.wantOf_choices cfg _ _ _ c)
  have h3 := message_should _ _ (h1.1 56)
  rw [offer_octets] at h3
  revert h3
  decide +kernel

end DhcpServerSendCheck
