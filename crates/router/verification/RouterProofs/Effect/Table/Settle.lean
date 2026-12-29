import FictionetRouter.Groups.table_Table_why_not_for_host
import FictionetRouter.Groups.table_Table_why_not_out
import FictionetRouter.Groups.table_Found
import RouterProofs.Effect.Table.Answerer
import RouterProofs.Effect.Table.BroadcastPort

/-! # Effect of `Table::why_not_for_host`, `Table::why_not_out`, and `Table::settle`

This is the only file that unfolds `table.Table.why_not_for_host`,
`table.Table.why_not_out`, and `table.Table.settle`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Table

/-- `Table::why_not_for_host` always returns an optional `Fate` whenever
`header.is_echo_request` and `Table::answerer` are total. -/
theorem why_not_for_host_ok {Ports Routes D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (from_ : rules.Origin) (is_made : Bool)
    (seen : header.Seen)
    (hEcho : ∃ b : Bool, header.is_echo_request seen = ok b)
    (hAns : ∃ o : Option fictionet_core.addresses.Address,
      table.Table.answerer portRoom routeRoom t from_ seen = ok o) :
    ∃ out : Option table.Fate,
      table.Table.why_not_for_host portRoom routeRoom t from_ is_made seen = ok out := by
  unfold table.Table.why_not_for_host
  cases is_made with
  | true =>
    cases t.has_net <;> exact ⟨_, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨b, hb⟩ := hEcho
    rw [hb, bind_ok]
    cases b with
    | false => cases t.has_net <;> exact ⟨_, rfl⟩
    | true =>
      simp only [↓reduceIte]
      obtain ⟨o, ho⟩ := hAns
      rw [ho, bind_ok]
      cases o with
      | some me => exact ⟨some (.Answer me), rfl⟩
      | none => cases t.has_net <;> exact ⟨_, rfl⟩

/-- `Table::why_not_out` always returns an optional `Fate` whenever its
`interface`, `kinds`, `Link`, and `header` helpers are total. -/
theorem why_not_out_ok {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (arrival : Option Usize)
    (seen : header.Seen) (port : Usize) (address : fictionet_core.addresses.Address)
    (hAt : ∀ (s : Slice (interface.Port D)) (p : Usize),
      ∃ o : Option (interface.Used D), interface.at s p = ok o)
    (hFam : ∀ a b, ∃ r : Bool, kinds.same_family a b = ok r)
    (hUni : ∀ a, ∃ r : Bool, kinds.is_unicast a = ok r)
    (hV4 : ∀ a, ∃ r : Bool, kinds.is_v4 a = ok r)
    (hLL : ∀ a, ∃ r : Bool, kinds.is_link_local a = ok r)
    (hBcast : ∀ (s : Slice (interface.Port D)) (p : Usize),
      ∃ b : Bool, interface.broadcasts s p seen.source = ok b)
    (hSupp : ∀ u : interface.Used D,
      ∃ b : Bool,
        fictionet_layer_link.Link.supports_family
          fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
          u.link address = ok b)
    (hMtu : ∀ u : interface.Used D, ∃ m : U32, interface.Used.mtu u address = ok m)
    (hCut : ∃ b : Bool, header.may_be_cut seen.octets = ok b) :
    ∃ out : Option table.Fate,
      table.Table.why_not_out portRoom routeRoom t arrival seen port address = ok out := by
  obtain ⟨s, _, _, hport⟩ := port_spec hPorts routeRoom t port
  obtain ⟨o, ho⟩ := hAt s port
  unfold table.Table.why_not_out
  rw [hport, ho, bind_ok]
  cases o with
  | none => exact ⟨some (.Drop .NoPort), rfl⟩
  | some used =>
    obtain ⟨b, hb⟩ := hFam address seen.destination
    dsimp only
    rw [hb, bind_ok]
    cases b with
    | false => exact ⟨some (.Drop .NoPort), rfl⟩
    | true =>
      simp only [↓reduceIte]
      cases arrival with
      | none =>
        obtain ⟨b1, hb1⟩ := hSupp used
        rw [hb1, bind_ok]
        cases b1 with
        | false => exact ⟨some (.Tell .Unrouted .NoRoute), rfl⟩
        | true =>
          simp only [↓reduceIte]
          obtain ⟨mtu, hmtu⟩ := hMtu used
          obtain ⟨b2, hb2⟩ := hCut
          simp only [hmtu, bind_ok, lift, hb2]
          by_cases hc : (Slice.len seen.octets > UScalar.cast .Usize mtu) && (¬ b2) <;>
            simp only [hc, ↓reduceIte] <;> exact ⟨_, rfl⟩
      | some arrival1 =>
        obtain ⟨b1, hb1⟩ := hUni seen.source
        dsimp only
        rw [hb1, bind_ok]
        cases b1 with
        | false => exact ⟨some (.Drop .Unrouted), rfl⟩
        | true =>
          simp only [↓reduceIte]
          obtain ⟨o1, ho1⟩ := broadcast_port_ok hPorts routeRoom t seen.source hBcast
          rw [ho1, bind_ok]
          by_cases hb2 : core.option.Option.is_some o1
          · exact ⟨some (.Drop .Unrouted), by rw [ite_eq_left hb2]⟩
          · rw [ite_eq_right hb2]
            by_cases hhops : seen.hops <= 1#u8
            · exact ⟨some (.Tell .Expired .OutOfHops), by rw [ite_eq_left hhops]⟩
            · rw [ite_eq_right hhops]
              obtain ⟨b3, hb3⟩ := hV4 seen.source
              obtain ⟨b4, hb4⟩ := hLL seen.destination
              rw [hb3, bind_ok, hb4, bind_ok]
              by_cases hc1 : ((arrival1 != port) || b3) && b4
              · exact ⟨some (.Drop .Unrouted), by rw [ite_eq_left hc1]⟩
              · rw [ite_eq_right hc1]
                obtain ⟨b5, hb5⟩ := hLL seen.source
                rw [hb5, bind_ok]
                by_cases hc2 : ((arrival1 != port) || b3) && b5
                · rw [ite_eq_left hc2]
                  generalize seen.source = s
                  cases s <;> exact ⟨_, rfl⟩
                · rw [ite_eq_right hc2]
                  obtain ⟨b6, hb6⟩ := hSupp used
                  rw [hb6, bind_ok]
                  cases b6 with
                  | false => exact ⟨some (.Tell .Unrouted .NoRoute), rfl⟩
                  | true =>
                    simp only [↓reduceIte]
                    obtain ⟨mtu, hmtu⟩ := hMtu used
                    obtain ⟨b7, hb7⟩ := hCut
                    simp only [hmtu, bind_ok, lift, hb7]
                    by_cases hc3 : (Slice.len seen.octets > UScalar.cast .Usize mtu) && (¬ b7) <;>
                      simp only [hc3, ↓reduceIte] <;> exact ⟨_, rfl⟩

/-- `Table::settle` always returns a `Fate` whenever `why_not_for_host` and
`why_not_out` are total. -/
theorem settle_ok {Ports Routes D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (from_ : rules.Origin) (is_made : Bool)
    (seen : header.Seen) (found : table.Found) (hop : rules.Hop)
    (hHost : ∃ o : Option table.Fate,
      table.Table.why_not_for_host portRoom routeRoom t from_ is_made seen = ok o)
    (hOut : ∀ arr port addr, ∃ o : Option table.Fate,
      table.Table.why_not_out portRoom routeRoom t arr seen port addr = ok o) :
    ∃ fate : table.Fate,
      table.Table.settle portRoom routeRoom t from_ is_made seen found hop = ok fate := by
  unfold table.Table.settle
  cases hop with
  | Host =>
    obtain ⟨why, hwhy⟩ := hHost
    rw [hwhy, bind_ok]
    cases why <;> exact ⟨_, rfl⟩
  | Port port address =>
    cases from_ with
    | Host =>
      obtain ⟨why, hwhy⟩ := hOut none port address
      dsimp only
      rw [hwhy, bind_ok]
      cases why <;> exact ⟨_, rfl⟩
    | Port arrival =>
      cases is_made with
      | true =>
        dsimp only
        simp only [↓reduceIte]
        obtain ⟨why, hwhy⟩ := hOut none port address
        rw [hwhy, bind_ok]
        cases why <;> exact ⟨_, rfl⟩
      | false =>
        dsimp only
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨why, hwhy⟩ := hOut (some arrival) port address
        rw [hwhy, bind_ok]
        cases why <;> exact ⟨_, rfl⟩

end RouterProofs.Table
