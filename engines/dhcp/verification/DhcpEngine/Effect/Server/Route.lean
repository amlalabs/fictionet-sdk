import FictionetEngineDhcp

/-! # The route of a reply (`reply::to_client`, `reply::broadcast`, `reply::destination`)

`DestIs`: the fields of a `server.Dest` the code made, read by name.
`to_client_is` and `broadcast_is` give the routes those functions make;
`inform_is`: a DHCPACK to a DHCPINFORM goes to 'ciaddr' (RFC 2131 section
4.3.5); `nak_relay_is` and `nak_local_is`: a DHCPNAK goes to 'giaddr', port
67, through a relay, and else to the limited broadcast (RFC 2131 section
4.1). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

namespace DhcpServerRoute

/-- The fields of a destination. -/
structure DestIs (d : server.Dest) (source destination : U32) (port : U16)
    (link : server.Link) : Prop where
  source : d.source = source
  destination : d.destination = destination
  port : d.port = port
  link : d.link = link

theorem to_client_is (own y : U32) :
    ∃ d, server.reply.to_client own y = ok d ∧ DestIs d own y 68#u16 .Resolve :=
  ⟨_, rfl, { source := rfl, destination := rfl, port := rfl, link := rfl }⟩

theorem broadcast_is (own : U32) :
    ∃ d, server.reply.broadcast own = ok d ∧
      DestIs d own server.reply.BROADCAST 68#u16 .Broadcast :=
  ⟨_, rfl, { source := rfl, destination := rfl, port := rfl, link := rfl }⟩

/-- A DHCPACK to a DHCPINFORM goes to 'ciaddr'. -/
theorem inform_is (c : server.config.Config) (r : server.request.Request) (y own : U32) :
    ∃ d, server.reply.destination c r .Inform y own = ok d ∧
      DestIs d own r.header.ciaddr 68#u16 .Resolve := by
  unfold server.reply.destination
  simp only [bind_ok, ↓reduceIte]
  exact to_client_is own r.header.ciaddr

/-- A DHCPNAK through a relay goes to 'giaddr', port 67. -/
theorem nak_relay_is (c : server.config.Config) (r : server.request.Request) (own : U32)
    (hg : r.header.giaddr ≠ 0#u32) :
    ∃ d, server.reply.destination c r .Nak 0#u32 own = ok d ∧
      DestIs d own r.header.giaddr 67#u16 .Resolve := by
  have hb : (r.header.giaddr != 0#u32) = true := by simpa using hg
  unfold server.reply.destination
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hb]
  exact ⟨_, rfl, { source := rfl, destination := rfl, port := rfl, link := rfl }⟩

/-- A DHCPNAK with no relay goes to the limited broadcast. -/
theorem nak_local_is (c : server.config.Config) (r : server.request.Request) (own : U32)
    (hg : r.header.giaddr = 0#u32) :
    ∃ d, server.reply.destination c r .Nak 0#u32 own = ok d ∧
      DestIs d own server.reply.BROADCAST 68#u16 .Broadcast := by
  unfold server.reply.destination
  simp only [hg, bne_self_eq_false, bind_ok, Bool.false_eq_true, ↓reduceIte]
  exact broadcast_is own

/-- The route of a DHCPNAK: through a relay when 'giaddr' is set, else the
limited broadcast. -/
structure NakRoute (d : server.Dest) (own : U32) (r : server.request.Request) : Prop where
  source : d.source = own
  relay : r.header.giaddr ≠ 0#u32 → DestIs d own r.header.giaddr 67#u16 .Resolve
  direct : r.header.giaddr = 0#u32 → DestIs d own server.reply.BROADCAST 68#u16 .Broadcast

theorem nak_is (c : server.config.Config) (r : server.request.Request) (own : U32) :
    ∃ d, server.reply.destination c r .Nak 0#u32 own = ok d ∧ NakRoute d own r := by
  by_cases hg : r.header.giaddr = 0#u32
  · obtain ⟨d, hd, hi⟩ := nak_local_is c r own hg
    exact ⟨d, hd, { source := hi.source, relay := fun h => absurd hg h, direct := fun _ => hi }⟩
  · obtain ⟨d, hd, hi⟩ := nak_relay_is c r own hg
    exact ⟨d, hd, { source := hi.source, relay := fun _ => hi, direct := fun h => absurd h hg }⟩

end DhcpServerRoute
