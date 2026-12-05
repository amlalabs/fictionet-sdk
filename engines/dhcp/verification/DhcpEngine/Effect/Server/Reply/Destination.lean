import DhcpEngine.Effect.Server.Reply.ToClient
import DhcpEngine.Effect.Server.Reply.BroadcastRoute
import DhcpEngine.Effect.Server.Reply.ToHardware

/-! # `reply::destination`, the one place proofs read it

`destination config request answer yiaddr own`: a DHCPACK to a DHCPINFORM
goes to 'ciaddr' (`to_client`); any other reply through a relay goes to
'giaddr', port 67; a DHCPNAK with no relay to the limited broadcast
(`broadcast`); a DHCPOFFER or DHCPACK with no relay to 'ciaddr' when set,
else to the limited broadcast when the BROADCAST bit is set
(`Request::broadcast`) or 'hlen' is not 6, else to the hardware address
when the configuration allows it (`to_hardware`) and the broadcast
otherwise (RFC 2131 section 4.1). One lemma per outcome, then `inform_is`
and `nak_is`, the routes of a DHCPACK to a DHCPINFORM and of a DHCPNAK. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerRoute

theorem destination_inform (c : server.config.Config) (r : server.request.Request) (y own : U32) :
    server.reply.destination c r .Inform y own = server.reply.to_client own r.header.ciaddr := by
  unfold server.reply.destination
  simp

theorem destination_relay (c : server.config.Config) (r : server.request.Request)
    (answer : server.reply.Answer) (y own : U32) (ha : answer ≠ .Inform)
    (hg : r.header.giaddr ≠ 0#u32) :
    server.reply.destination c r answer y own =
      ok { source := own, destination := r.header.giaddr, port := 67#u16, link := .Resolve } := by
  unfold server.reply.destination
  cases answer <;> simp [hg] at ha ⊢

theorem destination_nak (c : server.config.Config) (r : server.request.Request) (y own : U32)
    (hg : r.header.giaddr = 0#u32) :
    server.reply.destination c r .Nak y own = server.reply.broadcast own := by
  unfold server.reply.destination
  simp [hg]

theorem destination_ciaddr (c : server.config.Config) (r : server.request.Request)
    (answer : server.reply.Answer) (y own : U32) (ha : answer = .Offer ∨ answer = .Ack)
    (hg : r.header.giaddr = 0#u32) (hc : r.header.ciaddr ≠ 0#u32) :
    server.reply.destination c r answer y own = server.reply.to_client own r.header.ciaddr := by
  unfold server.reply.destination
  rcases ha with rfl | rfl <;> simp [hg, hc]

theorem destination_flag (c : server.config.Config) (r : server.request.Request)
    (answer : server.reply.Answer) (y own : U32) (ha : answer = .Offer ∨ answer = .Ack)
    (hg : r.header.giaddr = 0#u32) (hc : r.header.ciaddr = 0#u32)
    (hb : server.request.Request.broadcast r = ok true) :
    server.reply.destination c r answer y own = server.reply.broadcast own := by
  unfold server.reply.destination
  rcases ha with rfl | rfl <;> simp [hg, hc, hb]

theorem destination_hlen (c : server.config.Config) (r : server.request.Request)
    (answer : server.reply.Answer) (y own : U32) (ha : answer = .Offer ∨ answer = .Ack)
    (hg : r.header.giaddr = 0#u32) (hc : r.header.ciaddr = 0#u32)
    (hb : server.request.Request.broadcast r = ok false) (h6 : r.header.hlen ≠ 6#u8) :
    server.reply.destination c r answer y own = server.reply.broadcast own := by
  unfold server.reply.destination
  rcases ha with rfl | rfl <;> simp [hg, hc, hb, h6]

theorem destination_unicast (c : server.config.Config) (r : server.request.Request)
    (answer : server.reply.Answer) (y own : U32) (ha : answer = .Offer ∨ answer = .Ack)
    (hg : r.header.giaddr = 0#u32) (hc : r.header.ciaddr = 0#u32)
    (hb : server.request.Request.broadcast r = ok false) (h6 : r.header.hlen = 6#u8)
    (hu : c.unicast = .Possible) :
    server.reply.destination c r answer y own = server.reply.to_hardware own r y := by
  unfold server.reply.destination
  rcases ha with rfl | rfl <;> simp [hg, hc, hb, h6, hu]

theorem destination_no_unicast (c : server.config.Config) (r : server.request.Request)
    (answer : server.reply.Answer) (y own : U32) (ha : answer = .Offer ∨ answer = .Ack)
    (hg : r.header.giaddr = 0#u32) (hc : r.header.ciaddr = 0#u32)
    (hb : server.request.Request.broadcast r = ok false) (h6 : r.header.hlen = 6#u8)
    (hu : c.unicast = .Impossible) :
    server.reply.destination c r answer y own = server.reply.broadcast own := by
  unfold server.reply.destination
  rcases ha with rfl | rfl <;> simp [hg, hc, hb, h6, hu]

/-- A DHCPACK to a DHCPINFORM goes to 'ciaddr'. -/
theorem inform_is (c : server.config.Config) (r : server.request.Request) (y own : U32) :
    ∃ d, server.reply.destination c r .Inform y own = ok d ∧
      DestIs d own r.header.ciaddr 68#u16 .Resolve := by
  rw [destination_inform]
  exact to_client_is own r.header.ciaddr

/-- The route of a DHCPNAK: through a relay when 'giaddr' is set, else the
limited broadcast. -/
structure NakRoute (d : server.Dest) (own : U32) (r : server.request.Request) : Prop where
  source : d.source = own
  relay : r.header.giaddr ≠ 0#u32 → DestIs d own r.header.giaddr 67#u16 .Resolve
  direct : r.header.giaddr = 0#u32 → DestIs d own server.reply.BROADCAST 68#u16 .Broadcast

theorem nak_is (c : server.config.Config) (r : server.request.Request) (own : U32) :
    ∃ d, server.reply.destination c r .Nak 0#u32 own = ok d ∧ NakRoute d own r := by
  by_cases hg : r.header.giaddr = 0#u32
  · rw [destination_nak c r 0#u32 own hg]
    obtain ⟨d, hd, hi⟩ := broadcast_is own
    exact ⟨d, hd, { source := hi.source, relay := fun h => absurd hg h, direct := fun _ => hi }⟩
  · rw [destination_relay c r .Nak 0#u32 own (by simp) hg]
    have hd : DestIs {
        source := own, destination := r.header.giaddr, port := 67#u16, link := .Resolve }
        own r.header.giaddr 67#u16 .Resolve :=
      { source := rfl, destination := rfl, port := rfl, link := rfl }
    exact ⟨_, rfl, { source := rfl, relay := fun _ => hd, direct := fun h => absurd h hg }⟩

end DhcpServerRoute
