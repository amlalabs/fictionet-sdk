import FictionetRouterCounted.table_next_stop
import FictionetRouterCounted.table_Table_stop
import FictionetRouterCounted.table_Table_way
import FictionetRouterCounted.table_Table_still_finds
import FictionetRouterCounted.table_Table_find
import FictionetRouterCounted.table_Table_answerer
import FictionetRouterCounted.table_Table_redirect_source
import FictionetRouterCounted.table_Table_teller
import FictionetRouterCounted.table_Table_why_not_for_host
import FictionetRouterCounted.table_Table_why_not_out
import FictionetRouterCounted.table_Found
import FictionetRouterCounted.table_Table_better_hop
import FictionetRouterCounted.table_Table_report
import FictionetRouterCounted.table_Table_write_options
import RouterProofs.Work.TableMoreLoops

/-! # Counted work bounds for `table` routing and reporting calls

Parametric `Bounded` lemmas for the non-loop routing, settlement, and reporting
functions in `router/src/table.rs`, consuming linear/constant bounds on
`interface`, `options`, `header`, and `message`. -/

open Aeneas Aeneas.Std Result Counted fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Work

/-- `table::next_stop` step bound. -/
theorem table_next_stop_bounded {D : Type} (ports : Slice (interface.Port D))
    (from_ : rules.Origin) (p : Slice U8) {H F : Nat}
    (hHdr : Bounded (Counted.header.header4 p) H)
    (hFol : ∀ s, Bounded (Counted.options.follow_route s ports from_ (Array.repeat 4#usize 0#u8)) F) :
    Bounded (Counted.table.next_stop ports from_ p) (62 + H + F) := by
  unfold Counted.table.next_stop
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub hHdr (fun hdr _ _ => ?_) (by omega)
  refine Bounded.bind_lift fun pr hpr => ?_
  rcases pr with ⟨s, back0⟩
  dsimp only
  have hcopy : Bounded (_root_.Counted.copy_from_slice core.marker.CopyU8 s hdr) 61 := by
    have hle : s.length ≤ 60 := by
      unfold core.array.Array.index_mut at hpr
      obtain ⟨⟨x, k⟩, hp, heq⟩ := Counted.bind_ok_inv hpr
      simp only [ok.injEq, Prod.mk.injEq] at heq
      rw [← heq.1]
      have hlen : x.length ≤ (Array.repeat 60#usize 0#u8).to_slice.length :=
        Counted.len_le_index_mut_range_to hp
      have h60p := (Array.repeat 60#usize 0#u8).property
      have h60 : (60#usize).val = 60 := by decide
      simp only [Slice.length, Array.val_to_slice] at hlen ⊢
      omega
    exact Bounded.copy_from_slice_le core.marker.CopyU8 s hdr hle
  refine Bounded.bind_sub hcopy (fun s1 _ _ => ?_) (by omega)
  refine Bounded.bind_lift fun pr1 _ => ?_
  rcases pr1 with ⟨s2, back1⟩
  dsimp only
  refine Bounded.bind_sub (hFol s2) (fun s3 _ _ => ?_) (by omega)
  exact Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
    Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => Bounded.pure_le _ _

/-- `Table::stop` step bound. -/
theorem table_stop_bounded {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (from_ : rules.Origin) (seen : header.Seen)
    {H R S O F : Nat}
    (hHdr : Bounded (Counted.header.header4 seen.octets) H)
    (hHas : ∀ hdr, Bounded (Counted.options.has_route hdr) R)
    (hStrict : ∀ hdr, Bounded (Counted.options.is_strict hdr) S)
    (hOwns : ∀ (s : Slice (interface.Port D)) a, Bounded (Counted.interface.owns s from_ a) O)
    (hFol : ∀ (s : Slice (interface.Port D)) hdr, Bounded (Counted.options.follow_route hdr s from_ (Array.repeat 4#usize 0#u8)) F) :
    Bounded (Counted.table.Table.stop portRoom routeRoom t from_ seen)
      (64 + 2 * H + R + S + O + F + Counted.table.Stop.at.cost + Counted.kinds.same.cost) := by
  obtain ⟨ports, hall, _, _, _⟩ := Room.all_spec hPorts t.ports
  unfold Counted.table.Table.stop
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.storage_known_sub hall ?_ (by omega)
  cases seen.is_plain with
  | true =>
    simp only [↓reduceIte]
    refine Bounded.bind_sub (Counted.table.Stop.at.bounded seen.destination)
      (fun _ _ _ => Bounded.pure_le _ _) (by omega)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Bounded.bind_sub hHdr (fun hdr _ _ => ?_) (by omega)
    refine Bounded.bind_sub (hHas hdr) (fun hasR _ _ => ?_) (by omega)
    cases hasR with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine Bounded.bind_sub (Counted.table.Stop.at.bounded seen.destination)
        (fun _ _ _ => Bounded.pure_le _ _) (by omega)
    | true =>
      simp only [↓reduceIte]
      refine Bounded.bind_sub (hStrict hdr) (fun isS _ _ => ?_) (by omega)
      refine Bounded.bind_sub (hOwns ports seen.destination) (fun owns _ _ => ?_) (by omega)
      cases owns with
      | true =>
        simp only [↓reduceIte]
        refine Bounded.bind_sub (table_next_stop_bounded ports from_ seen.octets hHdr (hFol ports))
          (fun addr _ _ => ?_) (by omega)
        refine Bounded.bind_sub (Counted.kinds.same.bounded addr seen.destination)
          (fun _ _ _ => Bounded.pure_le _ _) (by omega)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases isS with
        | true => exact Bounded.pure_le _ _
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine Bounded.bind_sub (Counted.table.Stop.at.bounded seen.destination)
            (fun _ _ _ => Bounded.pure_le _ _) (by omega)

/-- Parametric `Table::way` step bound given any bound `Kroute` on `Table::route_for`. -/
theorem table_way_bounded_with {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (from_ : rules.Origin) (is_made : Bool)
    (to_ : fictionet_core.addresses.Address) {U O B N Kroute : Nat}
    (hUni : ∀ a, Bounded (Counted.kinds.is_unicast a) U)
    (hOwns : ∀ (s : Slice (interface.Port D)), s.length = (portsIn t.ports).length →
      ∀ f a, Bounded (Counted.interface.owns s f a) O)
    (hBcast : ∀ (s : Slice (interface.Port D)) p, Bounded (Counted.interface.broadcasts s p to_) B)
    (hNet : ∀ (s : Slice (interface.Port D)) p, Bounded (Counted.interface.network_of s p to_) N)
    (hRoute : Bounded (Counted.table.Table.route_for portRoom routeRoom t to_) Kroute) :
    Bounded (Counted.table.Table.way portRoom routeRoom t from_ is_made to_)
      (14 + Counted.kinds.is_link_local.cost + Counted.kinds.is_v4.cost +
        2 * Counted.kinds.is_group.cost +
        Counted.kinds.is_group_of_link.cost + U +
        Counted.table.out_of.cost +
        fictionet_core.Counted.addresses.Cidr.impl.address.cost +
        fictionet_core.Counted.addresses.Cidr.impl.length.cost +
        2 * O +
        Kroute +
        (portsIn t.ports).length * (1 + B) +
        (portsIn t.ports).length * (1 + N)) := by
  obtain ⟨ports, hall, _, hlen, _⟩ := Room.all_spec hPorts t.ports
  unfold Counted.table.Table.way
  refine Bounded.bind_tick_sub ?_ (by omega)
  have hhere : Bounded (match from_ with
      | .Host => _root_.Counted.C.pure table.Way.Never
      | .Port _ => if is_made then _root_.Counted.C.pure table.Way.Never
          else _root_.Counted.C.pure (table.Way.Hop rules.Hop.Host)) 0 := by
    cases from_ with
    | Host => exact Bounded.pure_le _ _
    | Port _ => cases is_made <;> exact Bounded.pure_le _ _
  refine Bounded.bind_sub hhere (fun _ _ _ => ?_) (by omega)
  refine Bounded.bind_sub (Counted.kinds.is_group.bounded to_) (fun b1 _ _ => ?_) (by omega)
  cases b1 with
  | true =>
    simp only [↓reduceIte]
    refine Bounded.bind_sub hRoute
      (fun o _ _ => ?_) (by omega)
    cases o with
    | none => exact Bounded.pure_le _ _
    | some p =>
      rcases p with ⟨port, route⟩
      dsimp only
      refine Bounded.bind_sub (Counted.kinds.is_group_of_link.bounded to_)
        (fun b2 _ _ => ?_) (by omega)
      refine Bounded.bind_sub (fictionet_core.Counted.addresses.Cidr.impl.address.bounded route.cidr)
        (fun a _ _ => ?_) (by omega)
      refine Bounded.bind_sub (Counted.kinds.is_group.bounded a)
        (fun b3 _ _ => ?_) (by omega)
      by_cases hc : (¬ b2) && b3
      · simp only [hc, ↓reduceIte]
        exact (Counted.table.out_of.bounded port to_).mono (by omega)
      · simp only [hc]
        exact Bounded.pure_le _ _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Bounded.bind_sub (hUni to_) (fun b2 _ _ => ?_) (by omega)
    cases b2 with
    | false => exact Bounded.pure_le _ _
    | true =>
      simp only [↓reduceIte]
      refine Bounded.storage_known_sub hall ?_ (by omega)
      refine Bounded.bind_sub (hOwns ports hlen from_ to_) (fun b3 _ _ => ?_) (by omega)
      cases b3 with
      | true => exact Bounded.pure_le _ _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine Bounded.bind_sub (Counted.kinds.is_link_local.bounded to_) (fun bLL _ _ => ?_) (by omega)
        cases bLL with
        | true =>
          simp only [↓reduceIte]
          cases from_ with
          | Host => exact Bounded.pure_le _ _
          | Port port =>
            refine Bounded.bind_sub (Counted.kinds.is_v4.bounded to_) (fun b4 _ _ => ?_) (by omega)
            by_cases hc : is_made || (¬ b4)
            · simp only [hc, ↓reduceIte]
              exact (Counted.table.out_of.bounded port to_).mono (by omega)
            · simp only [hc]
              exact Bounded.pure_le _ _
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine Bounded.bind_sub hRoute
            (fun route _ _ => ?_) (by omega)
          refine Bounded.bind_sub (table_broadcast_port_bounded hPorts routeRoom t to_ hBcast)
            (fun o _ _ => ?_) (by omega)
          cases o with
          | none =>
            refine Bounded.bind_sub (table_network_for_bounded hPorts routeRoom t to_ hNet)
              (fun o1 _ _ => ?_) (by omega)
            cases o1 with
            | none =>
              cases route with
              | none => exact Bounded.pure_le _ _
              | some p =>
                rcases p with ⟨port, route1⟩
                dsimp only
                refine Bounded.bind_sub (hOwns ports hlen (.Port port) route1.via_router)
                  (fun b4 _ _ => ?_) (by omega)
                cases b4 with
                | true => exact Bounded.pure_le _ _
                | false => exact (Counted.table.out_of.bounded port route1.via_router).mono (by omega)
            | some np =>
              rcases np with ⟨nport, nlen⟩
              dsimp only
              have hcmp : Bounded (match route with
                  | none => _root_.Counted.C.pure (none, false)
                  | some p1 =>
                    let (_, route2) := p1
                    _root_.Counted.C.bind (fictionet_core.Counted.addresses.Cidr.impl.length route2.cidr)
                      fun i => _root_.Counted.C.bind (if i > nlen then _root_.Counted.C.pure true
                        else _root_.Counted.C.pure false) fun b5 => _root_.Counted.C.pure (route, b5))
                  fictionet_core.Counted.addresses.Cidr.impl.length.cost := by
                cases route with
                | none => exact Bounded.pure_le _ _
                | some p1 =>
                  rcases p1 with ⟨_, route2⟩
                  dsimp only
                  refine Bounded.bind_sub
                    (fictionet_core.Counted.addresses.Cidr.impl.length.bounded route2.cidr)
                    (fun i _ _ => ?_) (by omega)
                  have hb : Bounded (if i > nlen then _root_.Counted.C.pure true
                      else _root_.Counted.C.pure false) 0 := by
                    by_cases h : i > nlen <;> simp only [h, ↓reduceIte] <;> exact Bounded.pure_le _ _
                  exact Bounded.bind_sub hb (fun _ _ _ => Bounded.pure_le _ _) (by omega)
              refine Bounded.bind_sub hcmp (fun pr _ _ => ?_) (by omega)
              rcases pr with ⟨route1, b4⟩
              dsimp only
              cases b4 with
              | false => exact (Counted.table.out_of.bounded nport to_).mono (by omega)
              | true =>
                simp only [↓reduceIte]
                cases route1 with
                | none => exact Bounded.pure_le _ _
                | some p1 =>
                  rcases p1 with ⟨port1, route2⟩
                  dsimp only
                  refine Bounded.bind_sub (hOwns ports hlen (.Port port1) route2.via_router)
                    (fun b5 _ _ => ?_) (by omega)
                  cases b5 with
                  | true => exact Bounded.pure_le _ _
                  | false => exact (Counted.table.out_of.bounded port1 route2.via_router).mono (by omega)
          | some network =>
            cases route with
            | none =>
              cases from_ with
              | Host => exact Bounded.pure_le _ _
              | Port port =>
                by_cases h : port = network <;> simp only [h, ↓reduceIte] <;> exact Bounded.pure_le _ _
            | some rp =>
              rcases rp with ⟨rport, rroute⟩
              dsimp only
              refine Bounded.bind_sub
                (fictionet_core.Counted.addresses.Cidr.impl.length.bounded rroute.cidr)
                (fun i _ _ => ?_) (by omega)
              by_cases h32 : i = 32#u8
              · simp only [h32, ↓reduceIte]
                exact (Counted.table.out_of.bounded rport to_).mono (by omega)
              · simp only [h32, ↓reduceIte]
                cases from_ with
                | Host => exact Bounded.pure_le _ _
                | Port port1 =>
                  by_cases h : port1 = network <;> simp only [h, ↓reduceIte] <;> exact Bounded.pure_le _ _

/-- Unconditional `Table::way` step bound using `table_route_for_bounded`. -/
theorem table_way_bounded {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    {routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route)}
    {routesIn : Routes → List (Usize × fictionet_net.iface.types.Route)}
    (hRoutes : Keeps routeRoom routesIn)
    (t : table.Table Ports Routes) (from_ : rules.Origin) (is_made : Bool)
    (to_ : fictionet_core.addresses.Address) {U O B N : Nat}
    (hUni : ∀ a, Bounded (Counted.kinds.is_unicast a) U)
    (hOwns : ∀ (s : Slice (interface.Port D)), s.length = (portsIn t.ports).length →
      ∀ f a, Bounded (Counted.interface.owns s f a) O)
    (hBcast : ∀ (s : Slice (interface.Port D)) p, Bounded (Counted.interface.broadcasts s p to_) B)
    (hNet : ∀ (s : Slice (interface.Port D)) p, Bounded (Counted.interface.network_of s p to_) N) :
    Bounded (Counted.table.Table.way portRoom routeRoom t from_ is_made to_)
      (14 + Counted.kinds.is_link_local.cost + Counted.kinds.is_v4.cost +
        2 * Counted.kinds.is_group.cost +
        Counted.kinds.is_group_of_link.cost + U +
        Counted.table.out_of.cost +
        fictionet_core.Counted.addresses.Cidr.impl.address.cost +
        fictionet_core.Counted.addresses.Cidr.impl.length.cost +
        2 * O +
        (routeForBaseCost + (routesIn t.routes).length * routeForRoundCost) +
        (portsIn t.ports).length * (1 + B) +
        (portsIn t.ports).length * (1 + N)) :=
  table_way_bounded_with hPorts routeRoom t from_ is_made to_ hUni hOwns hBcast hNet
    (table_route_for_bounded portRoom hRoutes t to_)

/-- `Table::still_finds` step bound. -/
theorem table_still_finds_bounded {Ports Routes D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (from_ : rules.Origin) (held : memory.Held) {W : Nat}
    (hWay : Bounded (Counted.table.Table.way portRoom routeRoom t from_ held.is_made held.stop) W) :
    Bounded (Counted.table.Table.still_finds portRoom routeRoom t from_ held)
      (1 + W + Counted.table.is_same_hop.cost) := by
  unfold Counted.table.Table.still_finds
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub hWay (fun w _ _ => ?_) (by omega)
  cases w with
  | Hop hop => exact (Counted.table.is_same_hop.bounded hop held.found).mono (by omega)
  | NoRoute => exact Bounded.pure_le _ _
  | Never => exact Bounded.pure_le _ _

/-- `Table::redirect_source` step bound. -/
theorem table_redirect_source_bounded {Ports Routes D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (from_ : rules.Origin) {L : Nat}
    (hLL : ∀ u : interface.Used D, Bounded (Counted.interface.Used.link_local u) L) :
    Bounded (Counted.table.Table.redirect_source portRoom routeRoom t from_)
      (1 + Counted.table.Table.port.cost + L) := by
  unfold Counted.table.Table.redirect_source
  refine Bounded.bind_tick_sub ?_ (by omega)
  cases from_ with
  | Host => exact Bounded.pure_le _ _
  | Port port =>
    refine Bounded.bind_sub (Counted.table.Table.port.bounded portRoom routeRoom t port)
      (fun o _ _ => ?_) (by omega)
    cases o with
    | none => exact Bounded.pure_le _ _
    | some used => exact (hLL used).mono (by omega)

/-- `Table::teller` step bound. -/
theorem table_teller_bounded {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (from_ : rules.Origin) (hop : rules.Hop)
    (to_ : fictionet_core.addresses.Address) (report : message.Report) {S L : Nat}
    (hSrc : ∀ (s : Slice (interface.Port D)) (p : Usize),
      Bounded (Counted.interface.source_for s p to_) S)
    (hLL : ∀ u : interface.Used D, Bounded (Counted.interface.Used.link_local u) L) :
    Bounded (Counted.table.Table.teller portRoom routeRoom t from_ hop to_ report)
      (3 + S + L + Counted.table.Table.port.cost + (portsIn t.ports).length * (1 + S)) := by
  unfold Counted.table.Table.teller
  refine Bounded.bind_tick_sub ?_ (by omega)
  cases report with
  | Redirect n =>
    rcases n with ⟨addr, _⟩
    cases addr with
    | V4 _ =>
      refine (table_source_towards_bounded hPorts routeRoom t hop to_ hSrc).mono ?_
      omega
    | V6 _ =>
      refine (table_redirect_source_bounded portRoom routeRoom t from_ hLL).mono ?_
      omega
  | _ =>
    refine (table_source_towards_bounded hPorts routeRoom t hop to_ hSrc).mono ?_
    omega

/-- `Table::answerer` step bound. -/
theorem table_answerer_bounded {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (from_ : rules.Origin) (seen : header.Seen) {U O S : Nat}
    (hUni : ∀ (s : Slice (interface.Port D)) a, Bounded (Counted.interface.has_unicast s a) U)
    (hOwns : ∀ (s : Slice (interface.Port D)) a, Bounded (Counted.interface.owns s from_ a) O)
    (hSrc : ∀ (s : Slice (interface.Port D)) (p : Usize),
      Bounded (Counted.interface.source_for s p seen.source) S) :
    Bounded (Counted.table.Table.answerer portRoom routeRoom t from_ seen)
      (4 + U + O + S + Counted.kinds.is_group_of_routers.cost +
        (portsIn t.ports).length * (1 + S)) := by
  obtain ⟨ports, hall, _, _, _⟩ := Room.all_spec hPorts t.ports
  unfold Counted.table.Table.answerer
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.storage_known_sub hall ?_ (by omega)
  refine Bounded.bind_sub (hUni ports seen.destination) (fun b _ _ => ?_) (by omega)
  cases b with
  | true => exact Bounded.pure_le _ _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Bounded.bind_sub (hOwns ports seen.destination) (fun b1 _ _ => ?_) (by omega)
    cases b1 with
    | true =>
      cases from_ with
      | Host =>
        exact (table_source_towards_bounded hPorts routeRoom t .Host seen.source hSrc).mono (by omega)
      | Port port => exact (hSrc ports port).mono (by omega)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine Bounded.bind_sub (Counted.kinds.is_group_of_routers.bounded seen.destination)
        (fun b2 _ _ => ?_) (by omega)
      cases b2 with
      | false => exact Bounded.pure_le _ _
      | true =>
        cases from_ with
        | Host =>
          exact (table_source_towards_bounded hPorts routeRoom t .Host seen.source hSrc).mono (by omega)
        | Port port => exact (hSrc ports port).mono (by omega)

/-- `Table::why_not_for_host` step bound. -/
theorem table_why_not_for_host_bounded {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (from_ : rules.Origin) (is_made : Bool)
    (seen : header.Seen) {E U B A : Nat}
    (hEcho : Bounded (Counted.header.is_echo_request seen) E)
    (hUni : Bounded (Counted.kinds.is_unicast seen.source) U)
    (hBcast : ∀ (s : Slice (interface.Port D)) p, Bounded (Counted.interface.broadcasts s p seen.source) B)
    (hAns : Bounded (Counted.table.Table.answerer portRoom routeRoom t from_ seen) A) :
    Bounded (Counted.table.Table.why_not_for_host portRoom routeRoom t from_ is_made seen)
      (3 + E + U + (portsIn t.ports).length * (1 + B) + A) := by
  unfold Counted.table.Table.why_not_for_host
  refine Bounded.bind_tick_sub ?_ (by omega)
  cases is_made with
  | true => cases t.has_net <;> exact Bounded.pure_le _ _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Bounded.bind_sub hEcho (fun b _ _ => ?_) (by omega)
    cases b with
    | false => cases t.has_net <;> exact Bounded.pure_le _ _
    | true =>
      simp only [↓reduceIte]
      refine Bounded.bind_sub hUni (fun b1 _ _ => ?_) (by omega)
      cases b1 with
      | false => exact Bounded.pure_le _ _
      | true =>
        simp only [↓reduceIte]
        refine Bounded.bind_sub (table_broadcast_port_bounded hPorts routeRoom t seen.source hBcast)
          (fun _ _ _ => ?_) (by omega)
        refine Bounded.ite_same (fun _ => Bounded.pure_le _ _) (fun _ => ?_)
        refine Bounded.bind_sub hAns (fun o _ _ => ?_) (by omega)
        cases o with
        | some _ => exact Bounded.pure_le _ _
        | none => cases t.has_net <;> exact Bounded.pure_le _ _

/-- `Table::why_not_out` step bound. -/
theorem table_why_not_out_bounded {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (arrival : Option Usize)
    (seen : header.Seen) (port : Usize) (address : fictionet_core.addresses.Address) {U B L C : Nat}
    (hUni : ∀ a, Bounded (Counted.kinds.is_unicast a) U)
    (hBcast : ∀ (s : Slice (interface.Port D)) p, Bounded (Counted.interface.broadcasts s p seen.source) B)
    (hSupp : ∀ u : interface.Used D,
      Bounded (fictionet_layer_link.Counted.Link.supports_family
        fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        u.link address) L)
    (hCut : Bounded (Counted.header.may_be_cut seen.octets) C) :
    Bounded (Counted.table.Table.why_not_out portRoom routeRoom t arrival seen port address)
      (4 + Counted.table.Table.port.cost + Counted.kinds.same_family.cost +
        U + Counted.kinds.is_v4.cost +
        2 * Counted.kinds.is_link_local.cost + Counted.interface.Used.mtu.cost +
        L + C + Counted.cuts.have_offsets.cost + (portsIn t.ports).length * (1 + B)) := by
  unfold Counted.table.Table.why_not_out
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (Counted.table.Table.port.bounded portRoom routeRoom t port)
    (fun o _ _ => ?_) (by omega)
  cases o with
  | none => exact Bounded.pure_le _ _
  | some used =>
    refine Bounded.bind_sub (Counted.kinds.same_family.bounded address seen.destination)
      (fun b _ _ => ?_) (by omega)
    cases b with
    | false => exact Bounded.pure_le _ _
    | true =>
      simp only [↓reduceIte]
      cases arrival with
      | none =>
        refine Bounded.bind_sub (hSupp used) (fun b1 _ _ => ?_) (by omega)
        cases b1 with
        | false => exact Bounded.pure_le _ _
        | true =>
          simp only [↓reduceIte]
          refine Bounded.bind_sub (Counted.interface.Used.mtu.bounded used address)
            (fun mtu _ _ => ?_) (by omega)
          refine Bounded.bind_lift fun i1 _ => ?_
          refine Bounded.ite_same (fun _ => ?_) (fun _ => Bounded.pure_le _ _)
          refine Bounded.bind_sub hCut (fun b2 _ _ => ?_) (by omega)
          refine Bounded.ite_same (fun _ => ?_) (fun _ => Bounded.pure_le _ _)
          refine Bounded.bind_sub (Counted.cuts.have_offsets.bounded seen.octets mtu) (fun _ _ _ => ?_) (by omega)
          exact Bounded.ite_same (fun _ => Bounded.pure_le _ _) (fun _ => Bounded.pure_le _ _)
      | some arrival1 =>
        refine Bounded.bind_sub (hUni seen.source) (fun b1 _ _ => ?_) (by omega)
        cases b1 with
        | false => exact Bounded.pure_le _ _
        | true =>
          simp only [↓reduceIte]
          refine Bounded.bind_sub (table_broadcast_port_bounded hPorts routeRoom t seen.source hBcast)
            (fun o1 _ _ => ?_) (by omega)
          refine Bounded.ite_same (fun _ => Bounded.pure_le _ _) (fun _ => ?_)
          refine Bounded.ite_same (fun _ => Bounded.pure_le _ _) (fun _ => ?_)
          refine Bounded.bind_sub (Counted.kinds.is_v4.bounded seen.source)
            (fun b3 _ _ => ?_) (by omega)
          refine Bounded.bind_sub (Counted.kinds.is_link_local.bounded seen.destination)
            (fun b4 _ _ => ?_) (by omega)
          refine Bounded.ite_same (fun _ => Bounded.pure_le _ _) (fun _ => ?_)
          refine Bounded.bind_sub (Counted.kinds.is_link_local.bounded seen.source)
            (fun b5 _ _ => ?_) (by omega)
          refine Bounded.ite_same
            (fun _ => by generalize seen.source = s; cases s <;> exact Bounded.pure_le _ _)
            (fun _ => ?_)
          refine Bounded.bind_sub (hSupp used) (fun b6 _ _ => ?_) (by omega)
          cases b6 with
          | false => exact Bounded.pure_le _ _
          | true =>
            simp only [↓reduceIte]
            refine Bounded.bind_sub (Counted.interface.Used.mtu.bounded used address)
              (fun mtu _ _ => ?_) (by omega)
            refine Bounded.bind_lift fun i1 _ => ?_
            refine Bounded.ite_same (fun _ => ?_) (fun _ => Bounded.pure_le _ _)
            refine Bounded.bind_sub hCut (fun b7 _ _ => ?_) (by omega)
            refine Bounded.ite_same (fun _ => ?_) (fun _ => Bounded.pure_le _ _)
            refine Bounded.bind_sub (Counted.cuts.have_offsets.bounded seen.octets mtu) (fun _ _ _ => ?_) (by omega)
            exact Bounded.ite_same (fun _ => Bounded.pure_le _ _) (fun _ => Bounded.pure_le _ _)

/-- `Table::settle` step bound. -/
theorem table_settle_bounded {Ports Routes D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (from_ : rules.Origin) (is_made : Bool)
    (seen : header.Seen) (found : table.Found) (hop : rules.Hop) {H O : Nat}
    (hHost : Bounded (Counted.table.Table.why_not_for_host portRoom routeRoom t from_ is_made seen) H)
    (hOut : ∀ arr port addr,
      Bounded (Counted.table.Table.why_not_out portRoom routeRoom t arr seen port addr) O) :
    Bounded (Counted.table.Table.settle portRoom routeRoom t from_ is_made seen found hop)
      (1 + max H O) := by
  unfold Counted.table.Table.settle
  refine Bounded.bind_tick_sub ?_ (by omega)
  cases hop with
  | Host =>
    refine Bounded.bind_sub hHost (fun why _ _ => ?_) (by omega)
    cases why <;> exact Bounded.pure_le _ _
  | Port port address =>
    cases from_ with
    | Host =>
      refine Bounded.bind_sub (hOut none port address) (fun why _ _ => ?_) (by omega)
      cases why <;> exact Bounded.pure_le _ _
    | Port arrival =>
      refine Bounded.ite_same (fun _ => ?_) (fun _ => ?_)
      · refine Bounded.bind_sub (hOut none port address) (fun why _ _ => ?_) (by omega)
        cases why <;> exact Bounded.pure_le _ _
      · refine Bounded.bind_sub (hOut (some arrival) port address) (fun why _ _ => ?_) (by omega)
        cases why <;> exact Bounded.pure_le _ _

/-- `Table::find` step bound. -/
theorem table_find_bounded {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (from_ : rules.Origin) (is_made : Bool)
    (seen : header.Seen) {O S W : Nat}
    (hOwns : ∀ (s : Slice (interface.Port D)) a, Bounded (Counted.interface.owns s from_ a) O)
    (hStop : Bounded (Counted.table.Table.stop portRoom routeRoom t from_ seen) S)
    (hWay : ∀ a, Bounded (Counted.table.Table.way portRoom routeRoom t from_ is_made a) W) :
    Bounded (Counted.table.Table.find portRoom routeRoom t from_ is_made seen)
      (2 + O + max Counted.table.Stop.at.cost S + W +
        Counted.table.leads_to.cost + Counted.table.Stop.unreached.cost) := by
  obtain ⟨ports, hall, _, _, _⟩ := Room.all_spec hPorts t.ports
  have htail : ∀ st : table.Stop,
      Bounded (
        _root_.Counted.C.bind (Counted.table.Table.way portRoom routeRoom t from_ is_made st.address) fun w =>
          match w with
          | table.Way.Hop hop =>
            _root_.Counted.C.bind (Counted.table.leads_to hop st.address) fun b =>
              if (st.is_strict && st.is_followed) && (¬ b) then
                _root_.Counted.C.bind (Counted.table.Stop.unreached st) fun f =>
                  _root_.Counted.C.pure (core.result.Result.Err f)
              else _root_.Counted.C.pure (core.result.Result.Ok ({ stop := st.address, hop } : table.Found))
          | table.Way.NoRoute =>
            _root_.Counted.C.bind (Counted.table.Stop.unreached st) fun f =>
              _root_.Counted.C.pure (core.result.Result.Err f)
          | table.Way.Never =>
            _root_.Counted.C.pure (core.result.Result.Err (table.Fate.Drop table.End.Unrouted)))
        (W + Counted.table.leads_to.cost + Counted.table.Stop.unreached.cost) := by
    intro st
    refine Bounded.bind_sub (hWay st.address) (fun w _ _ => ?_) (by omega)
    cases w with
    | Hop hop =>
      refine Bounded.bind_sub (Counted.table.leads_to.bounded hop st.address)
        (fun b _ _ => ?_) (by omega)
      refine Bounded.ite_same (fun _ => ?_) (fun _ => Bounded.pure_le _ _)
      exact Bounded.bind_sub (Counted.table.Stop.unreached.bounded st)
        (fun _ _ _ => Bounded.pure_le _ _) (by omega)
    | NoRoute =>
      exact Bounded.bind_sub (Counted.table.Stop.unreached.bounded st)
        (fun _ _ _ => Bounded.pure_le _ _) (by omega)
    | Never => exact Bounded.pure_le _ _
  unfold Counted.table.Table.find
  refine Bounded.bind_tick_sub ?_ (by omega)
  cases from_ with
  | Host =>
    cases seen.fault with
    | some _ => exact Bounded.pure_le _ _
    | none =>
      refine Bounded.bind_sub (Counted.table.Stop.at.bounded seen.destination)
        (fun st _ _ => (htail st).mono (by omega)) (by omega)
  | Port p =>
    cases is_made with
    | true =>
      simp only [↓reduceIte]
      cases seen.fault with
      | some _ => exact Bounded.pure_le _ _
      | none =>
        refine Bounded.bind_sub (Counted.table.Stop.at.bounded seen.destination)
          (fun st _ _ => (htail st).mono (by omega)) (by omega)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine Bounded.storage_known_sub hall ?_ (by omega)
      refine Bounded.bind_sub (hOwns ports seen.source) (fun b _ _ => ?_) (by omega)
      cases b with
      | true => exact Bounded.pure_le _ _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases seen.fault with
        | some _ => exact Bounded.pure_le _ _
        | none =>
          refine Bounded.bind_sub hStop (fun r _ _ => ?_) (by omega)
          refine Bounded.bind_lift fun cf _ => ?_
          cases cf with
          | Continue val => exact (htail val).mono (by omega)
          | Break _ => exact (Bounded.liftT _).mono (Nat.zero_le _)

/-- `Table::report` step bound. -/
theorem table_report_bounded {Ports Routes D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (from_ : rules.Origin) (seen : header.Seen)
    (report : message.Report) (most : Usize) (out : Array U8 1280#usize) {M W T R : Nat}
    (hMayBe : Bounded (Counted.table.Table.may_be_told portRoom routeRoom t seen) M)
    (hWay : Bounded (Counted.table.Table.way portRoom routeRoom t from_ true seen.source) W)
    (hTell : ∀ hop, Bounded (Counted.table.Table.teller portRoom routeRoom t from_ hop seen.source report) T)
    (hWrite : ∀ src mtu id, Bounded (Counted.message.write seen.octets report (src, seen.source) mtu id out) R) :
    Bounded (Counted.table.Table.report portRoom routeRoom t from_ seen report most out)
      (1 + M + W + T + Counted.table.Table.mtu_by.cost + Counted.table.Table.may_tell.cost + R) := by
  unfold Counted.table.Table.report
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub hMayBe (fun b _ _ => ?_) (by omega)
  cases b with
  | false => exact Bounded.pure_le _ _
  | true =>
    simp only [↓reduceIte]
    refine Bounded.bind_sub hWay (fun w _ _ => ?_) (by omega)
    cases w with
    | NoRoute => exact Bounded.pure_le _ _
    | Never => exact Bounded.pure_le _ _
    | Hop hop =>
      refine Bounded.bind_sub (hTell hop) (fun o _ _ => ?_) (by omega)
      cases o with
      | none => exact Bounded.pure_le _ _
      | some src =>
        refine Bounded.bind_sub (Counted.table.Table.mtu_by.bounded portRoom routeRoom t hop most)
          (fun mtu _ _ => ?_) (by omega)
        refine Bounded.bind_sub (Counted.table.Table.may_tell.bounded portRoom routeRoom t from_)
          (fun pr _ _ => ?_) (by omega)
        rcases pr with ⟨b1, self1⟩
        dsimp only
        cases b1 with
        | false => exact Bounded.pure_le _ _
        | true =>
          simp only [↓reduceIte]
          refine Bounded.bind_lift fun id _ => ?_
          refine Bounded.bind_sub (hWrite src mtu id) (fun wr _ _ => ?_) (by omega)
          rcases wr with ⟨o1, out1⟩
          dsimp only
          cases o1 with
          | none => exact Bounded.pure_le _ _
          | some len =>
            by_cases hle : len <= most <;> simp only [hle, ↓reduceIte] <;> exact Bounded.pure_le _ _

/-- `Table::better_hop` step bound. -/
theorem table_better_hop_bounded {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (from_ : rules.Origin) (seen : header.Seen) (hop : rules.Hop)
    {O Sh H R Hw Nbr Net LL : Nat}
    (hOwns : ∀ (s : Slice (interface.Port D)) a, Bounded (Counted.interface.owns s from_ a) O)
    (hShared : ∀ (u : interface.Used D) a b, Bounded (Counted.interface.Used.is_shared u a b) Sh)
    (hHdr : Bounded (Counted.header.header4 seen.octets) H)
    (hHas : ∀ hdr, Bounded (Counted.options.has_route hdr) R)
    (hHw : ∀ u : interface.Used D,
      Bounded (fictionet_layer_link.Counted.Link.hardware_addr
        fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        u.link) Hw)
    (hNbr : ∀ (u : interface.Used D) a, Bounded (Counted.interface.Used.neighbor u a) Nbr)
    (hNet : ∀ (u : interface.Used D) a, Bounded (Counted.interface.Used.network_of u a) Net)
    (hLLU : ∀ (u : interface.Used D), Bounded (Counted.interface.Used.link_local u) LL) :
    Bounded (Counted.table.Table.better_hop portRoom routeRoom t from_ seen hop)
      (2 + O + Counted.table.Table.port.cost +
        max (Sh + H + R + Hw + Nbr)
            (Net + LL + Counted.kinds.is_link_local.cost + Counted.kinds.same.cost + Hw + Nbr)) := by
  obtain ⟨ports, hall, _, _, _⟩ := Room.all_spec hPorts t.ports
  unfold Counted.table.Table.better_hop
  refine Bounded.bind_tick_sub ?_ (by omega)
  cases from_ with
  | Host => exact Bounded.pure_le _ _
  | Port arrival =>
    cases hop with
    | Host => exact Bounded.pure_le _ _
    | Port port address =>
      refine Bounded.ite_same (fun _ => Bounded.pure_le _ _) (fun _ => ?_)
      refine Bounded.storage_known_sub hall ?_ (by omega)
      refine Bounded.bind_sub (hOwns ports seen.source) (fun b _ _ => ?_) (by omega)
      cases b with
      | true => exact Bounded.pure_le _ _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine Bounded.bind_sub (Counted.table.Table.port.bounded portRoom routeRoom t port)
          (fun o _ _ => ?_) (by omega)
        cases o with
        | none => exact Bounded.pure_le _ _
        | some used =>
          cases address with
          | V4 o4 =>
            refine Bounded.bind_sub (hShared used seen.source (.V4 o4))
              (fun b1 _ _ => ?_) (by omega)
            cases b1 with
            | false => exact Bounded.pure_le _ _
            | true =>
              simp only [↓reduceIte]
              refine Bounded.bind_sub hHdr (fun s1 _ _ => ?_) (by omega)
              refine Bounded.bind_sub (hHas s1) (fun b2 _ _ => ?_) (by omega)
              refine Bounded.ite_same (fun _ => ?_) (fun _ => Bounded.pure_le _ _)
              refine Bounded.bind_sub (hHw used) (fun o1 _ _ => ?_) (by omega)
              refine Bounded.ite_same (fun _ => ?_) (fun _ => Bounded.pure_le _ _)
              exact Bounded.bind_sub (hNbr used (.V4 o4))
                (fun _ _ _ => Bounded.pure_le _ _) (by omega)
          | V6 o6 =>
            refine Bounded.bind_sub (hNet used seen.source) (fun o1 _ _ => ?_) (by omega)
            refine Bounded.ite_same (fun _ => ?_) (fun _ => Bounded.pure_le _ _)
            refine Bounded.bind_sub (hLLU used) (fun o2 _ _ => ?_) (by omega)
            refine Bounded.ite_same (fun _ => ?_) (fun _ => Bounded.pure_le _ _)
            refine Bounded.bind_sub (Counted.kinds.is_link_local.bounded (.V6 o6))
              (fun b3 _ _ => ?_) (by omega)
            cases b3 with
            | true =>
              simp only [↓reduceIte]
              refine Bounded.bind_sub (hHw used) (fun o3 _ _ => ?_) (by omega)
              refine Bounded.ite_same (fun _ => ?_) (fun _ => Bounded.pure_le _ _)
              exact Bounded.bind_sub (hNbr used (.V6 o6))
                (fun _ _ _ => Bounded.pure_le _ _) (by omega)
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              refine Bounded.bind_sub (Counted.kinds.same.bounded (.V6 o6) seen.destination)
                (fun is_b _ _ => ?_) (by omega)
              cases is_b with
              | false => exact Bounded.pure_le _ _
              | true =>
                simp only [↓reduceIte]
                refine Bounded.bind_sub (hHw used) (fun o3 _ _ => ?_) (by omega)
                refine Bounded.ite_same (fun _ => ?_) (fun _ => Bounded.pure_le _ _)
                exact Bounded.bind_sub (hNbr used (.V6 o6))
                  (fun _ _ _ => Bounded.pure_le _ _) (by omega)

/-- `Table::write_options` step bound. -/
theorem table_write_options_bounded {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (header : Slice U8) (from_ : rules.Origin) (hop : rules.Hop)
    {S R F : Nat}
    (hSrc : ∀ (s : Slice (interface.Port D)) (p : Usize) (a : fictionet_core.addresses.Address),
      Bounded (Counted.interface.source_for s p a) S)
    (hRec : ∀ (s : Slice (interface.Port D)) me clk, Bounded (Counted.options.record header s from_ me clk) R)
    (hFol : ∀ h1 (s : Slice (interface.Port D)) me, Bounded (Counted.options.follow_route h1 s from_ me) F) :
    Bounded (Counted.table.Table.write_options portRoom routeRoom t header from_ hop)
      (4 + Counted.table.Table.now_ms.cost +
        S + R + F + (portsIn t.ports).length * (1 + S)) := by
  obtain ⟨ports, hall, _, _, _⟩ := Room.all_spec hPorts t.ports
  unfold Counted.table.Table.write_options
  refine Bounded.bind_tick_sub ?_ (by omega)
  cases hop with
  | Host => exact Bounded.pure_le _ _
  | Port port addr =>
    refine Bounded.bind_sub (table_source_towards_bounded hPorts routeRoom t (.Port port addr) addr
      (fun s p => hSrc s p addr)) (fun o _ _ => ?_) (by omega)
    cases o with
    | none => exact Bounded.pure_le _ _
    | some a1 =>
      cases a1 with
      | V6 _ => exact Bounded.pure_le _ _
      | V4 me =>
        refine Bounded.storage_known_sub hall ?_ (by omega)
        refine Bounded.bind_sub (Counted.table.Table.now_ms.bounded portRoom routeRoom t)
          (fun _ _ _ => ?_) (by omega)
        refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun clk _ => ?_
        refine Bounded.bind_sub (hRec ports me clk) (fun h1 _ _ => ?_) (by omega)
        exact (hFol h1 ports me).mono (by omega)

end RouterProofs.Work
