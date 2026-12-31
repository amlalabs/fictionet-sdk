import DhcpEngine.Effect.Server.Reply.ToClient
import DhcpEngine.Effect.Server.Reply.BroadcastRoute
import DhcpEngine.Effect.Server.Reply.ToHardware
import DhcpEngine.Effect.Server.Request.Broadcast
import DhcpEngine.Lemmas.Server.Lib

/-! # `reply::destination`, the one place proofs read it

`destination config request answer yiaddr own`: a DHCPACK to a DHCPINFORM
goes to 'ciaddr' (`to_client`); any other reply through a relay goes to
'giaddr', port 67; a DHCPNAK with no relay to the limited broadcast
(`broadcast`); a DHCPOFFER or DHCPACK with no relay to 'ciaddr' when set,
else to the limited broadcast when the BROADCAST bit is set
(`Request::broadcast`) or 'hlen' is not 6, else to the hardware address
when the configuration allows it (`to_hardware`) and the broadcast
otherwise (RFC 2131 section 4.1).

Form: branching (eight outcomes). The `destination_*` lemmas state each
outcome as an equation with the call it ends in; `DestRun` has one
constructor per outcome and `destination_effect` is the iff. `inform_is` and
`nak_is` give the routes of a DHCPACK to a DHCPINFORM and of a DHCPNAK. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerRoute

theorem destination_inform (c : server.config.Config) (r : server.request.Request) (y own : U32) :
    server.reply.destination c r .Inform y own = server.reply.to_client own r.header.ciaddr := by
  unfold server.reply.destination
  simp only [DhcpAddress.from_bits_eq, bind_ok]
  simp

theorem destination_relay (c : server.config.Config) (r : server.request.Request)
    (answer : server.reply.Answer) (y own : U32) (ha : answer ≠ .Inform)
    (hg : r.header.giaddr ≠ 0#u32) :
    server.reply.destination c r answer y own =
      ok
        { source := DhcpAddress.addr own, destination := DhcpAddress.addr r.header.giaddr,
          port := 67#u16, link := .Resolve } := by
  unfold server.reply.destination
  simp only [DhcpAddress.from_bits_eq, bind_ok]
  cases answer <;> simp [hg] at ha ⊢

theorem destination_nak (c : server.config.Config) (r : server.request.Request) (y own : U32)
    (hg : r.header.giaddr = 0#u32) :
    server.reply.destination c r .Nak y own = server.reply.broadcast own := by
  unfold server.reply.destination
  simp only [DhcpAddress.from_bits_eq, bind_ok]
  simp [hg]

theorem destination_ciaddr (c : server.config.Config) (r : server.request.Request)
    (answer : server.reply.Answer) (y own : U32) (ha : answer = .Offer ∨ answer = .Ack)
    (hg : r.header.giaddr = 0#u32) (hc : r.header.ciaddr ≠ 0#u32) :
    server.reply.destination c r answer y own = server.reply.to_client own r.header.ciaddr := by
  unfold server.reply.destination
  simp only [DhcpAddress.from_bits_eq, bind_ok]
  rcases ha with rfl | rfl <;> simp [hg, hc]

theorem destination_flag (c : server.config.Config) (r : server.request.Request)
    (answer : server.reply.Answer) (y own : U32) (ha : answer = .Offer ∨ answer = .Ack)
    (hg : r.header.giaddr = 0#u32) (hc : r.header.ciaddr = 0#u32)
    (hb : server.request.Request.broadcast r = ok true) :
    server.reply.destination c r answer y own = server.reply.broadcast own := by
  unfold server.reply.destination
  simp only [DhcpAddress.from_bits_eq, bind_ok]
  rcases ha with rfl | rfl <;> simp [hg, hc, hb]

theorem destination_hlen (c : server.config.Config) (r : server.request.Request)
    (answer : server.reply.Answer) (y own : U32) (ha : answer = .Offer ∨ answer = .Ack)
    (hg : r.header.giaddr = 0#u32) (hc : r.header.ciaddr = 0#u32)
    (hb : server.request.Request.broadcast r = ok false) (h6 : r.header.hlen ≠ 6#u8) :
    server.reply.destination c r answer y own = server.reply.broadcast own := by
  unfold server.reply.destination
  simp only [DhcpAddress.from_bits_eq, bind_ok]
  rcases ha with rfl | rfl <;> simp [hg, hc, hb, h6]

theorem destination_unicast (c : server.config.Config) (r : server.request.Request)
    (answer : server.reply.Answer) (y own : U32) (ha : answer = .Offer ∨ answer = .Ack)
    (hg : r.header.giaddr = 0#u32) (hc : r.header.ciaddr = 0#u32)
    (hb : server.request.Request.broadcast r = ok false) (h6 : r.header.hlen = 6#u8)
    (hu : c.rules.unicasts_unconfigured = true) :
    server.reply.destination c r answer y own = server.reply.to_hardware own r y := by
  unfold server.reply.destination
  simp only [DhcpAddress.from_bits_eq, bind_ok]
  rcases ha with rfl | rfl <;> simp [hg, hc, hb, h6, hu]

theorem destination_no_unicast (c : server.config.Config) (r : server.request.Request)
    (answer : server.reply.Answer) (y own : U32) (ha : answer = .Offer ∨ answer = .Ack)
    (hg : r.header.giaddr = 0#u32) (hc : r.header.ciaddr = 0#u32)
    (hb : server.request.Request.broadcast r = ok false) (h6 : r.header.hlen = 6#u8)
    (hu : c.rules.unicasts_unconfigured = false) :
    server.reply.destination c r answer y own = server.reply.broadcast own := by
  unfold server.reply.destination
  simp only [DhcpAddress.from_bits_eq, bind_ok]
  rcases ha with rfl | rfl <;> simp [hg, hc, hb, h6, hu]

/-- A run of `destination`, one constructor per outcome. -/
inductive DestRun (c : server.config.Config) (r : server.request.Request) (y own : U32) :
    server.reply.Answer → server.Dest → Prop
  /-- A DHCPACK to a DHCPINFORM: to 'ciaddr'. -/
  | inform {d : server.Dest} (dest : server.reply.to_client own r.header.ciaddr = ok d) :
      DestRun c r y own .Inform d
  /-- Any other reply through a relay: to 'giaddr', port 67. -/
  | relay {answer : server.reply.Answer} (notInform : answer ≠ .Inform)
      (relayed : r.header.giaddr ≠ 0#u32) :
      DestRun c r y own answer
        { source := DhcpAddress.addr own, destination := DhcpAddress.addr r.header.giaddr,
          port := 67#u16, link := .Resolve }
  /-- A DHCPNAK with no relay: the limited broadcast. -/
  | nak {d : server.Dest} (direct : r.header.giaddr = 0#u32)
      (dest : server.reply.broadcast own = ok d) :
      DestRun c r y own .Nak d
  /-- A DHCPOFFER or DHCPACK with no relay, 'ciaddr' set: to 'ciaddr'. -/
  | ciaddr {answer : server.reply.Answer} {d : server.Dest}
      (offerOrAck : answer = .Offer ∨ answer = .Ack) (direct : r.header.giaddr = 0#u32)
      (client : r.header.ciaddr ≠ 0#u32)
      (dest : server.reply.to_client own r.header.ciaddr = ok d) :
      DestRun c r y own answer d
  /-- 'ciaddr' unset and the BROADCAST bit set: the limited broadcast. -/
  | flag {answer : server.reply.Answer} {d : server.Dest}
      (offerOrAck : answer = .Offer ∨ answer = .Ack) (direct : r.header.giaddr = 0#u32)
      (noClient : r.header.ciaddr = 0#u32)
      (bit : server.request.Request.broadcast r = ok true)
      (dest : server.reply.broadcast own = ok d) :
      DestRun c r y own answer d
  /-- No BROADCAST bit, 'hlen' not 6: the limited broadcast. -/
  | hlen {answer : server.reply.Answer} {d : server.Dest}
      (offerOrAck : answer = .Offer ∨ answer = .Ack) (direct : r.header.giaddr = 0#u32)
      (noClient : r.header.ciaddr = 0#u32)
      (bit : server.request.Request.broadcast r = ok false) (notSix : r.header.hlen ≠ 6#u8)
      (dest : server.reply.broadcast own = ok d) :
      DestRun c r y own answer d
  /-- 'hlen' 6 and unicast possible: to the hardware address. -/
  | unicast {answer : server.reply.Answer} {d : server.Dest}
      (offerOrAck : answer = .Offer ∨ answer = .Ack) (direct : r.header.giaddr = 0#u32)
      (noClient : r.header.ciaddr = 0#u32)
      (bit : server.request.Request.broadcast r = ok false) (six : r.header.hlen = 6#u8)
      (possible : c.rules.unicasts_unconfigured = true)
      (dest : server.reply.to_hardware own r y = ok d) :
      DestRun c r y own answer d
  /-- 'hlen' 6 and unicast impossible: the limited broadcast. -/
  | no_unicast {answer : server.reply.Answer} {d : server.Dest}
      (offerOrAck : answer = .Offer ∨ answer = .Ack) (direct : r.header.giaddr = 0#u32)
      (noClient : r.header.ciaddr = 0#u32)
      (bit : server.request.Request.broadcast r = ok false) (six : r.header.hlen = 6#u8)
      (impossible : c.rules.unicasts_unconfigured = false)
      (dest : server.reply.broadcast own = ok d) :
      DestRun c r y own answer d

/-- The effect lemma of `reply::destination`. -/
theorem destination_effect (c : server.config.Config) (r : server.request.Request)
    (answer : server.reply.Answer) (y own : U32) (d : server.Dest) :
    server.reply.destination c r answer y own = ok d ↔ DestRun c r y own answer d := by
  constructor
  · intro h
    by_cases hi : answer = .Inform
    · subst hi; rw [destination_inform] at h; exact .inform h
    by_cases hg : r.header.giaddr = 0#u32
    swap
    · rw [destination_relay c r answer y own hi hg] at h
      cases DhcpServerEffect.ok_inj h; exact .relay hi hg
    by_cases hn : answer = .Nak
    · subst hn; rw [destination_nak c r y own hg] at h; exact .nak hg h
    have ha : answer = .Offer ∨ answer = .Ack := by cases answer <;> simp_all
    by_cases hc : r.header.ciaddr = 0#u32
    swap
    · rw [destination_ciaddr c r answer y own ha hg hc] at h; exact .ciaddr ha hg hc h
    have hb := DhcpServerReply.broadcast_eq r
    cases hbv : decide (r.header.flags ≥ 32768#u16)
    · rw [hbv] at hb
      by_cases h6 : r.header.hlen = 6#u8
      · cases hu : c.rules.unicasts_unconfigured with
        | true =>
          rw [destination_unicast c r answer y own ha hg hc hb h6 hu] at h
          exact .unicast ha hg hc hb h6 hu h
        | false =>
          rw [destination_no_unicast c r answer y own ha hg hc hb h6 hu] at h
          exact .no_unicast ha hg hc hb h6 hu h
      · rw [destination_hlen c r answer y own ha hg hc hb h6] at h
        exact .hlen ha hg hc hb h6 h
    · rw [hbv] at hb
      rw [destination_flag c r answer y own ha hg hc hb] at h
      exact .flag ha hg hc hb h
  · intro hr
    cases hr with
    | inform hd => rw [destination_inform, hd]
    | relay hi hg => exact destination_relay c r _ y own hi hg
    | nak hg hd => rw [destination_nak c r y own hg, hd]
    | ciaddr ha hg hc hd => rw [destination_ciaddr c r _ y own ha hg hc, hd]
    | flag ha hg hc hb hd => rw [destination_flag c r _ y own ha hg hc hb, hd]
    | hlen ha hg hc hb h6 hd => rw [destination_hlen c r _ y own ha hg hc hb h6, hd]
    | unicast ha hg hc hb h6 hu hd => rw [destination_unicast c r _ y own ha hg hc hb h6 hu, hd]
    | no_unicast ha hg hc hb h6 hu hd =>
      rw [destination_no_unicast c r _ y own ha hg hc hb h6 hu, hd]

/-- A DHCPACK to a DHCPINFORM goes to 'ciaddr'. -/
theorem inform_is (c : server.config.Config) (r : server.request.Request) (y own : U32) :
    ∃ d, server.reply.destination c r .Inform y own = ok d ∧
      DestIs d (DhcpAddress.addr own) (DhcpAddress.addr r.header.ciaddr) 68#u16 .Resolve := by
  rw [destination_inform]
  exact to_client_is own r.header.ciaddr

/-- The route of a DHCPNAK: through a relay when 'giaddr' is set, else the
limited broadcast. -/
structure NakRoute (d : server.Dest) (own : U32) (r : server.request.Request) : Prop where
  source : d.source = DhcpAddress.addr own
  relay : r.header.giaddr ≠ 0#u32 → DestIs d (DhcpAddress.addr own)
    (DhcpAddress.addr r.header.giaddr) 67#u16 .Resolve
  direct : r.header.giaddr = 0#u32 → DestIs d
    (DhcpAddress.addr own) DhcpAddress.broadcast 68#u16 .Broadcast

theorem nak_is (c : server.config.Config) (r : server.request.Request) (own : U32) :
    ∃ d, server.reply.destination c r .Nak 0#u32 own = ok d ∧ NakRoute d own r := by
  by_cases hg : r.header.giaddr = 0#u32
  · rw [destination_nak c r 0#u32 own hg]
    obtain ⟨d, hd, hi⟩ := broadcast_is own
    exact ⟨d, hd, { source := hi.source, relay := fun h => absurd hg h, direct := fun _ => hi }⟩
  · rw [destination_relay c r .Nak 0#u32 own (by simp) hg]
    have hd : DestIs {
        source := DhcpAddress.addr own, destination := DhcpAddress.addr r.header.giaddr, port :=
          67#u16, link := .Resolve }
        (DhcpAddress.addr own) (DhcpAddress.addr r.header.giaddr) 67#u16 .Resolve :=
      { source := rfl, destination := rfl, port := rfl, link := rfl }
    exact ⟨_, rfl, { source := rfl, relay := fun _ => hd, direct := fun h => absurd h hg }⟩

end DhcpServerRoute
