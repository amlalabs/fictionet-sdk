import RouterProofs.Top.GluePollTableBase

/-! # Family-aware tight `Table` work bounds (settle, redirect, report, options)

Tight step bounds for `Table::{settle, better_hop, report, write_options}`
separated by IPv4 vs IPv6 and `Port` vs `Host` outcomes so `Router::pass`,
`Router::take`, and `Router::fail` fit cleanly inside `RouterAccept.stepsOf`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.interface RouterAccept
open Counted (Bounded)

open RouterProofs.Effect.Places (placesMem)

set_option autoImplicit false

namespace RouterProofs.Top

section GlueTableBounds

variable {D Ports Routes : Type}
  (portRoom : room.Room Ports (interface.Port D))
  (routeRoom : room.Room Routes RouteBy)
  (portsIn : Ports → List (interface.Port D))
  (routesIn : Routes → List RouteBy)

private theorem glue_why_not_out_work (hPorts : Keeps portRoom portsIn)
    (t : table.Table Ports Routes) (arr : Option Usize) (seen : header.Seen)
    (port : Usize) (addr : fictionet_core.addresses.Address) :
    Bounded (Counted.table.Table.why_not_out portRoom routeRoom t arr seen port addr)
      (60 + 46 * (portsIn t.ports).length) := by
  have hb := glue_broadcasts_le
  have hc : 4 + Counted.table.Table.port.cost + Counted.kinds.same_family.cost +
      Work.Kinds.isUnicastCost + Counted.kinds.is_v4.cost +
      2 * Counted.kinds.is_link_local.cost + Counted.interface.Used.mtu.cost +
      fictionet_layer_link.Counted.Link.supports_family.cost +
      Counted.header.may_be_cut.cost ≤ 60 := by
    unfold Work.Kinds.isUnicastCost; cost_norm; omega
  exact (Work.table_why_not_out_bounded hPorts routeRoom t arr seen port addr
    Work.Kinds.is_unicast_work
    (fun s p => (Work.Interface.broadcasts_work s p seen.source).mono hb)
    (fun u => fictionet_layer_link.Counted.Link.supports_family.bounded placesMem u.link addr)
    (Counted.header.may_be_cut.bounded seen.octets)).mono (by omega)

theorem glue_table_settle_made_work (hPorts : Keeps portRoom portsIn)
    (t : table.Table Ports Routes) (from_ : rules.Origin) (seen : header.Seen)
    (found : table.Found) (hop : rules.Hop) :
    Bounded (Counted.table.Table.settle portRoom routeRoom t from_ true seen found hop)
      (80 + 46 * (portsIn t.ports).length) := by
  have hhost : Bounded (Counted.table.Table.why_not_for_host portRoom routeRoom t from_ true seen) 2 := by
    unfold Counted.table.Table.why_not_for_host
    refine Bounded.bind_tick_sub ?_ (by omega)
    cases t.has_net <;> exact Bounded.pure_le _ _
  exact (Work.table_settle_bounded portRoom routeRoom t from_ true seen found hop hhost
    (fun arr p a => glue_why_not_out_work portRoom routeRoom portsIn hPorts t arr seen p a)).mono (by omega)

theorem glue_table_settle_port_work (hPorts : Keeps portRoom portsIn)
    (t : table.Table Ports Routes) (from_ : rules.Origin) (isMade : Bool) (seen : header.Seen)
    (found : table.Found) (port : Usize) (addr : fictionet_core.addresses.Address) :
    Bounded (Counted.table.Table.settle portRoom routeRoom t from_ isMade seen found (.Port port addr))
      (80 + 46 * (portsIn t.ports).length) := by
  unfold Counted.table.Table.settle
  refine Bounded.bind_tick_sub ?_ (by omega)
  cases from_ with
  | Host =>
    exact Bounded.bind_sub (glue_why_not_out_work portRoom routeRoom portsIn hPorts t none seen port addr)
      (fun why _ _ => by cases why <;> exact Bounded.pure_le _ _) (by omega)
  | Port arrival =>
    refine Bounded.ite_same (fun _ => ?_) (fun _ => ?_)
    · exact Bounded.bind_sub (glue_why_not_out_work portRoom routeRoom portsIn hPorts t none seen port addr)
        (fun why _ _ => by cases why <;> exact Bounded.pure_le _ _) (by omega)
    · exact Bounded.bind_sub (glue_why_not_out_work portRoom routeRoom portsIn hPorts t (some arrival) seen port addr)
        (fun why _ _ => by cases why <;> exact Bounded.pure_le _ _) (by omega)

theorem glue_table_settle_v4_work (hPorts : Keeps portRoom portsIn)
    (t : table.Table Ports Routes) (from_ : rules.Origin) (seen : header.Seen)
    (found : table.Found) (hop : rules.Hop) (a4 : Array U8 4#usize) (hsrc : seen.source = .V4 a4) :
    Bounded (Counted.table.Table.settle portRoom routeRoom t from_ false seen found hop)
      (450 + seen.octets.length + 260 * (portsIn t.ports).length) := by
  obtain ⟨ports, hall, _, hplen, _⟩ := Room.all_spec hPorts t.ports
  have hcA : 4 + 1 + 90 + 64 + Counted.kinds.is_group_of_routers.cost +
      fictionet_proto_ip.Counted.icmp.read.cost + 180 + 2 ≤ 450 := by cost_norm; omega
  have hans : Bounded (Counted.table.Table.answerer portRoom routeRoom t from_ seen)
      (4 + (1 + 29 * (portsIn t.ports).length) + (90 + 89 * (portsIn t.ports).length) +
        64 + Counted.kinds.is_group_of_routers.cost + (portsIn t.ports).length * 65) := by
    have hsrc4 : ∀ (s : Slice (interface.Port D)) p, Bounded (Counted.interface.source_for s p seen.source) 64 :=
      fun s p => hsrc ▸ source_for_v4_tight s p a4
    unfold Counted.table.Table.answerer
    refine Bounded.bind_tick_sub ?_ (by omega)
    refine Bounded.storage_known_sub hall ?_ (by omega)
    refine Bounded.bind_sub (hplen ▸ glue_has_unicast_le ports seen.destination)
      (fun b _ _ => ?_) (by omega)
    cases b with
    | true => exact Bounded.pure_le _ _
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine Bounded.bind_sub (hplen ▸ glue_owns_le ports from_ seen.destination)
        (fun b1 _ _ => ?_) (by omega)
      cases b1 with
      | true =>
        cases from_ with
        | Host => exact (Work.table_source_towards_bounded hPorts routeRoom t .Host seen.source hsrc4).mono (by omega)
        | Port p => exact (hsrc4 ports p).mono (by omega)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine Bounded.bind_sub (Counted.kinds.is_group_of_routers.bounded seen.destination)
          (fun b2 _ _ => ?_) (by omega)
        cases b2 with
        | false => exact Bounded.pure_le _ _
        | true =>
          cases from_ with
          | Host => exact (Work.table_source_towards_bounded hPorts routeRoom t .Host seen.source hsrc4).mono (by omega)
          | Port p => exact (hsrc4 ports p).mono (by omega)
  have hhost := Work.table_why_not_for_host_bounded portRoom routeRoom t from_ false seen
    (Work.Header.is_echo_request_work seen) hans
  exact (Work.table_settle_bounded portRoom routeRoom t from_ false seen found hop hhost
    (fun arr p a => glue_why_not_out_work portRoom routeRoom portsIn hPorts t arr seen p a)).mono (by omega)

theorem glue_table_settle_any_work (hPorts : Keeps portRoom portsIn)
    (t : table.Table Ports Routes) (from_ : rules.Origin) (seen : header.Seen)
    (found : table.Found) (hop : rules.Hop) :
    Bounded (Counted.table.Table.settle portRoom routeRoom t from_ false seen found hop)
      (2600 + seen.octets.length + 2374 * (portsIn t.ports).length) := by
  obtain ⟨ports, hall, _, hplen, _⟩ := Room.all_spec hPorts t.ports
  have hcA : 4 + 1 + 90 + 2180 + Counted.kinds.is_group_of_routers.cost +
      fictionet_proto_ip.Counted.icmp.read.cost + 180 + 2 ≤ 2600 := by cost_norm; omega
  have hans : Bounded (Counted.table.Table.answerer portRoom routeRoom t from_ seen)
      (4 + (1 + 29 * (portsIn t.ports).length) + (90 + 89 * (portsIn t.ports).length) +
        2180 + Counted.kinds.is_group_of_routers.cost + (portsIn t.ports).length * 2181) := by
    have hsrcA : ∀ (s : Slice (interface.Port D)) p, Bounded (Counted.interface.source_for s p seen.source) 2180 :=
      fun s p => source_for_any_tight s p seen.source
    unfold Counted.table.Table.answerer
    refine Bounded.bind_tick_sub ?_ (by omega)
    refine Bounded.storage_known_sub hall ?_ (by omega)
    refine Bounded.bind_sub (hplen ▸ glue_has_unicast_le ports seen.destination)
      (fun b _ _ => ?_) (by omega)
    cases b with
    | true => exact Bounded.pure_le _ _
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine Bounded.bind_sub (hplen ▸ glue_owns_le ports from_ seen.destination)
        (fun b1 _ _ => ?_) (by omega)
      cases b1 with
      | true =>
        cases from_ with
        | Host => exact (Work.table_source_towards_bounded hPorts routeRoom t .Host seen.source hsrcA).mono (by omega)
        | Port p => exact (hsrcA ports p).mono (by omega)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine Bounded.bind_sub (Counted.kinds.is_group_of_routers.bounded seen.destination)
          (fun b2 _ _ => ?_) (by omega)
        cases b2 with
        | false => exact Bounded.pure_le _ _
        | true =>
          cases from_ with
          | Host => exact (Work.table_source_towards_bounded hPorts routeRoom t .Host seen.source hsrcA).mono (by omega)
          | Port p => exact (hsrcA ports p).mono (by omega)
  have hhost := Work.table_why_not_for_host_bounded portRoom routeRoom t from_ false seen
    (Work.Header.is_echo_request_work seen) hans
  exact (Work.table_settle_bounded portRoom routeRoom t from_ false seen found hop hhost
    (fun arr p a => glue_why_not_out_work portRoom routeRoom portsIn hPorts t arr seen p a)).mono (by omega)

theorem glue_table_better_hop_work (hPorts : Keeps portRoom portsIn)
    (t : table.Table Ports Routes) (from_ : rules.Origin) (seen : header.Seen) (hop : rules.Hop) :
    Bounded (Counted.table.Table.better_hop portRoom routeRoom t from_ seen hop)
      (500 + 89 * (portsIn t.ports).length) := by
  obtain ⟨ports, hall, _, hplen, _⟩ := Room.all_spec hPorts t.ports
  have his := glue_usedIsShared_le
  have hll := glue_usedLinkLocal_le
  have hnet := usedNetworkOfCost_tight
  have hc : 2 + 90 + Counted.table.Table.port.cost +
      max (80 + Counted.header.header4.cost + 302 +
            fictionet_layer_link.Counted.Link.hardware_addr.cost + 14)
          (27 + 40 + Counted.kinds.is_link_local.cost + Counted.kinds.same.cost +
            fictionet_layer_link.Counted.Link.hardware_addr.cost + 14) ≤ 500 := by cost_norm; omega
  unfold Counted.table.Table.better_hop
  refine Bounded.bind_tick_sub ?_ (by omega)
  cases from_ with
  | Host => exact Bounded.pure_le _ _
  | Port arrival =>
    cases hop with
    | Host => exact Bounded.pure_le _ _
    | Port port addr =>
      refine Bounded.ite_same (fun _ => Bounded.pure_le _ _) (fun _ => ?_)
      refine Bounded.storage_known_sub hall ?_ (by omega)
      refine Bounded.bind_sub (hplen ▸ glue_owns_le ports (.Port arrival) seen.source)
        (fun b _ _ => ?_) (by omega)
      cases b with
      | true => exact Bounded.pure_le _ _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine Bounded.bind_sub (Counted.table.Table.port.bounded portRoom routeRoom t port)
          (fun o _ _ => ?_) (by omega)
        cases o with
        | none => exact Bounded.pure_le _ _
        | some used =>
          cases addr with
          | V4 o4 =>
            refine Bounded.bind_sub ((Work.Interface.used_is_shared_work used seen.source (.V4 o4)).mono his)
              (fun b1 _ _ => ?_) (by omega)
            cases b1 with
            | false => exact Bounded.pure_le _ _
            | true =>
              simp only [↓reduceIte]
              refine Bounded.bind_sub (Counted.header.header4.bounded seen.octets) (fun hdr ch hhdr => ?_) (by omega)
              have h60 : hdr.length ≤ 60 := by
                have hnat := (Counted.header.header4.erase seen.octets hdr).mpr ⟨ch, hhdr⟩
                unfold header.header4 at hnat
                obtain ⟨hl, hhl, hidx⟩ := Library.bind_ok_inv hnat
                have hhl60 : hl.val ≤ 60 := by
                  unfold header.ipv4_header_len at hhl
                  obtain ⟨b0, _, h1⟩ := Library.bind_ok_inv hhl
                  simp only [Std.lift, Std.bind_ok] at h1
                  have hm := Library.mul_val h1
                  have hand : (b0 &&& 15#u8).val ≤ 15 := by
                    rw [UScalar.val_and, show (15#u8 : U8).val = 2 ^ 4 - 1 by rfl,
                      Nat.and_two_pow_sub_one_eq_mod]; omega
                  have h4 : (4#usize : Usize).val = 4 := by decide
                  rw [hm, U8.cast_Usize_val_eq, h4]; omega
                have hlen : hdr.length = hl.val := (_root_.Counted.len_index_range_to hidx).1
                omega
              have hhas : Bounded (Counted.options.has_route hdr) 302 :=
                (Work.Options.has_route_work hdr).mono
                  ((Nat.add_le_add_left (Nat.mul_le_mul_right _ h60) 2).trans (by cost_norm; omega))
              refine Bounded.bind_sub hhas (fun _ _ _ => ?_) (by omega)
              refine Bounded.ite_same (fun _ => ?_) (fun _ => Bounded.pure_le _ _)
              refine Bounded.bind_sub (fictionet_layer_link.Counted.Link.hardware_addr.bounded placesMem used.link)
                (fun _ _ _ => ?_) (by omega)
              refine Bounded.ite_same (fun _ => ?_) (fun _ => Bounded.pure_le _ _)
              exact Bounded.bind_sub (Work.Interface.used_neighbor_work used (.V4 o4))
                (fun _ _ _ => Bounded.pure_le _ _) (by omega)
          | V6 o6 =>
            refine Bounded.bind_sub ((Work.Interface.used_network_of_work used seen.source).mono hnet)
              (fun _ _ _ => ?_) (by omega)
            refine Bounded.ite_same (fun _ => ?_) (fun _ => Bounded.pure_le _ _)
            refine Bounded.bind_sub ((Work.Interface.used_link_local_work used).mono hll)
              (fun _ _ _ => ?_) (by omega)
            refine Bounded.ite_same (fun _ => ?_) (fun _ => Bounded.pure_le _ _)
            refine Bounded.bind_sub (Counted.kinds.is_link_local.bounded (.V6 o6)) (fun b3 _ _ => ?_) (by omega)
            cases b3 with
            | true =>
              simp only [↓reduceIte]
              refine Bounded.bind_sub (fictionet_layer_link.Counted.Link.hardware_addr.bounded placesMem used.link)
                (fun _ _ _ => ?_) (by omega)
              refine Bounded.ite_same (fun _ => ?_) (fun _ => Bounded.pure_le _ _)
              exact Bounded.bind_sub (Work.Interface.used_neighbor_work used (.V6 o6))
                (fun _ _ _ => Bounded.pure_le _ _) (by omega)
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              refine Bounded.bind_sub (Counted.kinds.same.bounded (.V6 o6) seen.destination)
                (fun isb _ _ => ?_) (by omega)
              cases isb with
              | false => exact Bounded.pure_le _ _
              | true =>
                simp only [↓reduceIte]
                refine Bounded.bind_sub (fictionet_layer_link.Counted.Link.hardware_addr.bounded placesMem used.link)
                  (fun _ _ _ => ?_) (by omega)
                refine Bounded.ite_same (fun _ => ?_) (fun _ => Bounded.pure_le _ _)
                exact Bounded.bind_sub (Work.Interface.used_neighbor_work used (.V6 o6))
                  (fun _ _ _ => Bounded.pure_le _ _) (by omega)

theorem glue_table_report_v4_work (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn)
    (t : table.Table Ports Routes) (from_ : rules.Origin) (seen : header.Seen)
    (rep : message.Report) (most : Usize) (out : Array U8 1280#usize)
    (a4 : Array U8 4#usize) (hsrc : seen.source = .V4 a4) :
    Bounded (Counted.table.Table.report portRoom routeRoom t from_ seen rep most out)
      (1950 + 435 * (portsIn t.ports).length + 32 * (routesIn t.routes).length) := by
  have hll := glue_usedLinkLocal_le
  have hc : 1 + 140 + 226 + (3 + 64 + 40 + Counted.table.Table.port.cost) +
      Counted.table.Table.mtu_by.cost + Counted.table.Table.may_tell.cost + 1350 ≤ 1950 := by
    cost_norm; omega
  exact (Work.table_report_bounded portRoom routeRoom t from_ seen rep most out
    (glue_table_may_be_told_v4_work portRoom routeRoom portsIn hPorts t seen a4 hsrc)
    ((table_way_work hPorts hRoutes t from_ true seen.source).mono
      (wayBound_tight (portsIn t.ports).length (routesIn t.routes).length))
    (fun hop => Work.table_teller_bounded hPorts routeRoom t from_ hop seen.source rep
      (fun s p => hsrc ▸ source_for_v4_tight s p a4)
      (fun u => (Work.Interface.used_link_local_work u).mono hll))
    (fun src mtu id => hsrc ▸ message_write_v4_work seen.octets rep src a4 mtu id out)).mono (by omega)

private theorem report_v6_redirect_arith (p m t L P R : Nat)
    (hc : 1 + 140 + 226 + (2 + p + 40) + m + t + 3800 ≤ 4300) :
    1 + (140 + 2 * L + 92 * P) + (226 + 32 * R + 254 * P) +
      (2 + p + 40) + m + t + (30 * L + 3800) ≤
    4300 + 32 * L + 346 * P + 32 * R := by
  have h346 : 92 + 254 = 346 := by decide
  have h32 : 2 + 30 = 32 := by decide
  have hP : 92 * P + 254 * P = 346 * P := by rw [← Nat.add_mul, h346]
  have hL : 2 * L + 30 * L = 32 * L := by rw [← Nat.add_mul, h32]
  have hEq : 1 + (140 + 2 * L + 92 * P) + (226 + 32 * R + 254 * P) +
      (2 + p + 40) + m + t + (30 * L + 3800) =
      (1 + 140 + 226 + (2 + p + 40) + m + t + 3800) +
      ((2 * L + 30 * L) + (92 * P + 254 * P) + 32 * R) := by ac_rfl
  have hRhs : 4300 + 32 * L + 346 * P + 32 * R =
      4300 + (32 * L + 346 * P + 32 * R) := by ac_rfl
  rw [hEq, hL, hP, hRhs]
  exact Nat.add_le_add_right hc _

theorem glue_table_report_v6_redirect_work (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn)
    (t : table.Table Ports Routes) (from_ : rules.Origin) (seen : header.Seen)
    (better : message.Neighbor) (most : Usize) (out : Array U8 1280#usize)
    (b6 : Array U8 16#usize) (hb : better.address = .V6 b6) :
    Bounded (Counted.table.Table.report portRoom routeRoom t from_ seen (.Redirect better) most out)
      (4300 + 32 * seen.octets.length + 346 * (portsIn t.ports).length + 32 * (routesIn t.routes).length) := by
  have hll := glue_usedLinkLocal_le
  have htell : ∀ hop, Bounded (Counted.table.Table.teller portRoom routeRoom t from_ hop seen.source (.Redirect better))
      (2 + Counted.table.Table.port.cost + 40) := by
    intro hop
    unfold Counted.table.Table.teller
    refine Bounded.bind_tick_sub ?_ (by omega)
    rcases better with ⟨addr, hw⟩
    dsimp only at hb; subst hb
    exact (Work.table_redirect_source_bounded portRoom routeRoom t from_
      (fun u => (Work.Interface.used_link_local_work u).mono hll)).mono (by omega)
  have hc : 1 + 140 + 226 + (2 + Counted.table.Table.port.cost + 40) +
      Counted.table.Table.mtu_by.cost + Counted.table.Table.may_tell.cost + 3800 ≤ 4300 := by
    cost_norm; omega
  exact (Work.table_report_bounded portRoom routeRoom t from_ seen (.Redirect better) most out
    (glue_table_may_be_told_any_work portRoom routeRoom portsIn hPorts t seen)
    ((table_way_work hPorts hRoutes t from_ true seen.source).mono
      (wayBound_tight (portsIn t.ports).length (routesIn t.routes).length))
    htell
    (fun src mtu id => message_write_v6_le_work seen.octets (.Redirect better) (src, seen.source) mtu id out)).mono
    (report_v6_redirect_arith _ _ _ _ _ _ hc)

private theorem report_v6_noAnswer_arith (p m t L P R : Nat)
    (hc : 1 + 140 + 226 + (3 + 2180 + 40 + p) + m + t + 2400 ≤ 5150) :
    1 + (140 + 2 * L + 92 * P) + (226 + 32 * R + 254 * P) +
      (3 + 2180 + 40 + p + P * (1 + 2180)) + m + t + 2400 ≤
    5150 + 2 * L + 2549 * P + 32 * R := by
  have h2181 : 1 + 2180 = 2181 := by decide
  have h2527 : 92 + 254 + 2181 = 2527 := by decide
  have hP : 92 * P + 254 * P + P * (1 + 2180) = 2527 * P := by
    rw [h2181, Nat.mul_comm P 2181, ← Nat.add_mul, ← Nat.add_mul, h2527]
  have hPle : 2527 * P ≤ 2549 * P := Nat.mul_le_mul_right P (by decide)
  have hEq : 1 + (140 + 2 * L + 92 * P) + (226 + 32 * R + 254 * P) +
      (3 + 2180 + 40 + p + P * (1 + 2180)) + m + t + 2400 =
      (1 + 140 + 226 + (3 + 2180 + 40 + p) + m + t + 2400) +
      (2 * L + (92 * P + 254 * P + P * (1 + 2180)) + 32 * R) := by ac_rfl
  rw [hEq, hP]; omega

theorem glue_table_report_v6_noAnswer_work (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn)
    (t : table.Table Ports Routes) (from_ : rules.Origin) (seen : header.Seen)
    (most : Usize) (out : Array U8 1280#usize) :
    Bounded (Counted.table.Table.report portRoom routeRoom t from_ seen .NoAnswer most out)
      (5150 + 2 * seen.octets.length + 2549 * (portsIn t.ports).length + 32 * (routesIn t.routes).length) := by
  have hll := glue_usedLinkLocal_le
  have hc : 1 + 140 + 226 + (3 + 2180 + 40 + Counted.table.Table.port.cost) +
      Counted.table.Table.mtu_by.cost + Counted.table.Table.may_tell.cost + 2400 ≤ 5150 := by
    cost_norm; omega
  exact (Work.table_report_bounded portRoom routeRoom t from_ seen .NoAnswer most out
    (glue_table_may_be_told_any_work portRoom routeRoom portsIn hPorts t seen)
    ((table_way_work hPorts hRoutes t from_ true seen.source).mono
      (wayBound_tight (portsIn t.ports).length (routesIn t.routes).length))
    (fun hop => Work.table_teller_bounded hPorts routeRoom t from_ hop seen.source .NoAnswer
      (fun s p => source_for_any_tight s p seen.source)
      (fun u => (Work.Interface.used_link_local_work u).mono hll))
    (fun src mtu id => message_write_noAnswer_work seen.octets (src, seen.source) mtu id out)).mono
    (report_v6_noAnswer_arith _ _ _ _ _ _ hc)

private theorem report_v6_any_arith (p m t L P R : Nat)
    (hc : 1 + 140 + 226 + (3 + 2180 + 40 + p) + m + t + 3800 ≤ 6550) :
    1 + (140 + 2 * L + 92 * P) + (226 + 32 * R + 254 * P) +
      (3 + 2180 + 40 + p + P * (1 + 2180)) + m + t + (30 * L + 3800) ≤
    6550 + 32 * L + 2549 * P + 32 * R := by
  have h2181 : 1 + 2180 = 2181 := by decide
  have h2527 : 92 + 254 + 2181 = 2527 := by decide
  have h32 : 2 + 30 = 32 := by decide
  have hP : 92 * P + 254 * P + P * (1 + 2180) = 2527 * P := by
    rw [h2181, Nat.mul_comm P 2181, ← Nat.add_mul, ← Nat.add_mul, h2527]
  have hPle : 2527 * P ≤ 2549 * P := Nat.mul_le_mul_right P (by decide)
  have hL : 2 * L + 30 * L = 32 * L := by rw [← Nat.add_mul, h32]
  have hEq : 1 + (140 + 2 * L + 92 * P) + (226 + 32 * R + 254 * P) +
      (3 + 2180 + 40 + p + P * (1 + 2180)) + m + t + (30 * L + 3800) =
      (1 + 140 + 226 + (3 + 2180 + 40 + p) + m + t + 3800) +
      ((2 * L + 30 * L) + (92 * P + 254 * P + P * (1 + 2180)) + 32 * R) := by ac_rfl
  rw [hEq, hL, hP]; omega

theorem glue_table_report_v6_any_work (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn)
    (t : table.Table Ports Routes) (from_ : rules.Origin) (seen : header.Seen)
    (rep : message.Report) (most : Usize) (out : Array U8 1280#usize) :
    Bounded (Counted.table.Table.report portRoom routeRoom t from_ seen rep most out)
      (6550 + 32 * seen.octets.length + 2549 * (portsIn t.ports).length + 32 * (routesIn t.routes).length) := by
  have hll := glue_usedLinkLocal_le
  have hc : 1 + 140 + 226 + (3 + 2180 + 40 + Counted.table.Table.port.cost) +
      Counted.table.Table.mtu_by.cost + Counted.table.Table.may_tell.cost + 3800 ≤ 6550 := by
    cost_norm; omega
  exact (Work.table_report_bounded portRoom routeRoom t from_ seen rep most out
    (glue_table_may_be_told_any_work portRoom routeRoom portsIn hPorts t seen)
    ((table_way_work hPorts hRoutes t from_ true seen.source).mono
      (wayBound_tight (portsIn t.ports).length (routesIn t.routes).length))
    (fun hop => Work.table_teller_bounded hPorts routeRoom t from_ hop seen.source rep
      (fun s p => source_for_any_tight s p seen.source)
      (fun u => (Work.Interface.used_link_local_work u).mono hll))
    (fun src mtu id => message_write_v6_le_work seen.octets rep (src, seen.source) mtu id out)).mono
    (report_v6_any_arith _ _ _ _ _ _ hc)

private theorem glue_table_write_options_aux {D Ports Routes : Type}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes RouteBy)
    (portsIn : Ports → List (interface.Port D))
    (hPorts : Keeps portRoom portsIn)
    (t : table.Table Ports Routes) (header : Slice U8) (from_ : rules.Origin) (hop : rules.Hop)
    (hok : Effect.Options.OptionsOk header)
    (hhop4 : hop = .Host ∨ ∃ p a4, hop = .Port p (.V4 a4))
    {S N R F : Nat}
    (hSrc : ∀ p a4,
      Bounded (Counted.table.Table.source_towards portRoom routeRoom t (.Port p (.V4 a4)) (.V4 a4)) S)
    (hNow : Bounded (Counted.table.Table.now_ms portRoom routeRoom t) N)
    (hRec : ∀ (ports : Slice (interface.Port D)) me clk, ports.length = (portsIn t.ports).length →
      Bounded (Counted.options.record header ports from_ me clk) R)
    (hFol : ∀ (ports : Slice (interface.Port D)) (h1 : Slice U8) me,
      ports.length = (portsIn t.ports).length → h1.length ≤ 60 → Effect.Options.SourceRoutesOk h1 →
      Bounded (Counted.options.follow_route h1 ports from_ me) F) :
    Bounded (Counted.table.Table.write_options portRoom routeRoom t header from_ hop)
      (2 + S + N + R + F) := by
  obtain ⟨ports, hall, _, hplen, _⟩ := Room.all_spec hPorts t.ports
  have hOwnsT : Effect.Options.OwnsTotal D := fun s f a =>
    Effect.Interface.owns_ok Effect.Interface.kindsTotal s f a
  unfold Counted.table.Table.write_options
  refine Bounded.bind_tick_sub ?_ (by omega)
  cases hhop4 with
  | inl hH => subst hH; exact Bounded.pure_le _ _
  | inr hP =>
    obtain ⟨port, a4, rfl⟩ := hP
    refine Bounded.bind_sub (hSrc port a4) (fun o _ _ => ?_) (by omega)
    cases o with
    | none => exact Bounded.pure_le _ _
    | some a1 =>
      cases a1 with
      | V6 _ => exact Bounded.pure_le _ _
      | V4 me =>
        refine Bounded.storage_known_sub hall ?_ (by omega)
        refine Bounded.bind_sub hNow (fun _ _ _ => ?_) (by omega)
        refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun clk _ => ?_
        refine Bounded.bind_sub (hRec ports me clk hplen) (fun h1 ch1 hh1 => ?_) (by omega)
        have hh1Nat := (Counted.options.record.erase header ports from_ me clk h1).mpr ⟨ch1, hh1⟩
        obtain ⟨h1', hh1', h1len, h1sr⟩ := Library.ok_of_spec
          (Effect.Options.record_spec hOwnsT header ports from_ me clk hok)
        obtain rfl := Library.ok_inj (hh1Nat.symm.trans hh1')
        have h1_60 : h1.length ≤ 60 := by rw [h1len]; exact hok.2.1
        exact (hFol ports h1 me hplen h1_60 h1sr).mono (by omega)

private theorem write_options_arith (n q e P : Nat)
    (hc : 4 + n + 64 +
      (3 * (90 + q + 20) + 40 * (e + 10) + 1) +
      (1 + (1 + 60 * (e + 4)) + (9 * (90 + q * 2 + 25) + 25)) ≤ 2880) :
    2 + (2 + 64 + P * (1 + 64)) + n +
      (3 * (90 + 89 * P + q + 20) + 40 * (e + 10) + 1) +
      (1 + (1 + 60 * (e + 4)) + (9 * (90 + 89 * P + q * 2 + 25) + 25)) ≤
    2880 + 1496 * P := by
  have h65 : 1 + 64 = 65 := by decide
  have h267 : 3 * 89 = 267 := by decide
  have h801 : 9 * 89 = 801 := by decide
  have h1133 : 65 + 267 + 801 = 1133 := by decide
  have hR : 3 * (90 + 89 * P + q + 20) = 3 * (90 + q + 20) + 267 * P := by
    have hs : 90 + 89 * P + q + 20 = (90 + q + 20) + 89 * P := by ac_rfl
    rw [hs, Nat.mul_add, ← Nat.mul_assoc, h267]
  have hF : 9 * (90 + 89 * P + q * 2 + 25) = 9 * (90 + q * 2 + 25) + 801 * P := by
    have hs : 90 + 89 * P + q * 2 + 25 = (90 + q * 2 + 25) + 89 * P := by ac_rfl
    rw [hs, Nat.mul_add, ← Nat.mul_assoc, h801]
  have hP : P * (1 + 64) + 267 * P + 801 * P = 1133 * P := by
    rw [h65, Nat.mul_comm P 65, ← Nat.add_mul, ← Nat.add_mul, h1133]
  have hPle : 1133 * P ≤ 1496 * P := Nat.mul_le_mul_right P (by decide)
  have h4 : 2 + 2 = 4 := by decide
  rw [hR, hF]
  have hEq : 2 + (2 + 64 + P * (1 + 64)) + n +
      (3 * (90 + q + 20) + 267 * P + 40 * (e + 10) + 1) +
      (1 + (1 + 60 * (e + 4)) + (9 * (90 + q * 2 + 25) + 801 * P + 25)) =
      ((2 + 2) + n + 64 +
        (3 * (90 + q + 20) + 40 * (e + 10) + 1) +
        (1 + (1 + 60 * (e + 4)) + (9 * (90 + q * 2 + 25) + 25))) +
      (P * (1 + 64) + 267 * P + 801 * P) := by ac_rfl
  rw [hEq, h4, hP]
  exact Nat.add_le_add hc hPle

theorem glue_table_write_options_work (hPorts : Keeps portRoom portsIn)
    (t : table.Table Ports Routes) (header : Slice U8) (from_ : rules.Origin) (hop : rules.Hop)
    (hok : Effect.Options.OptionsOk header)
    (hhop4 : hop = .Host ∨ ∃ p a4, hop = .Port p (.V4 a4)) :
    Bounded (Counted.table.Table.write_options portRoom routeRoom t header from_ hop)
      (2880 + 1496 * (portsIn t.ports).length) := by
  have hc : 4 + Counted.table.Table.now_ms.cost + 64 +
      (3 * (90 + Counted.options.quad.cost + 20) + 40 * (Counted.options.end_of.cost + 10) + 1) +
      (1 + (1 + 60 * (Counted.options.end_of.cost + 4)) +
        (9 * (90 + Counted.options.quad.cost * 2 + 25) + 25)) ≤ 2880 := by cost_norm; omega
  exact (glue_table_write_options_aux portRoom routeRoom portsIn hPorts t header from_ hop hok hhop4
    (fun p a4 => Work.table_source_towards_bounded hPorts routeRoom t (.Port p (.V4 a4)) (.V4 a4)
      (fun s q => source_for_v4_tight s q a4))
    (Counted.table.Table.now_ms.bounded portRoom routeRoom t)
    (fun ports me clk hpl => options_record_tight_work header ports from_ me clk
      (fun a => hpl ▸ glue_owns_le ports from_ a) hok.1 hok.2.1 hok.2.2)
    (fun ports h1 me hpl h1_60 h1sr =>
      (glue_follow_route_ports_work ports from_ (fun a => hpl ▸ glue_owns_le ports from_ a) h1 me h1sr).mono
        (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_left
          (Nat.mul_le_mul_right _ h1_60) 1) 1) _))).mono
    (write_options_arith _ _ _ _ hc)

private theorem glue_stop_unreached_not_pass_ans (st : table.Stop) (f : table.Fate)
    (h : table.Stop.unreached st = ok f) : (∀ held, f ≠ .Pass held) ∧ (∀ me, f ≠ .Answer me) := by
  unfold table.Stop.unreached at h
  split at h <;> (obtain rfl := Library.ok_inj h; exact ⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc)⟩)

private theorem glue_stop_err_not_pass_ans {t : table.Table Ports Routes}
    {from_ : rules.Origin} {seen : header.Seen} {f : table.Fate}
    (h : table.Table.stop portRoom routeRoom t from_ seen = ok (.Err f)) :
    (∀ held, f ≠ .Pass held) ∧ (∀ me, f ≠ .Answer me) := by
  unfold table.Table.stop at h
  obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h
  cases hp : seen.is_plain with
  | true =>
    rw [hp] at h1
    simp only [↓reduceIte] at h1
    obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
    cases Library.ok_inj h2
  | false =>
    rw [hp] at h1
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨b, _, h3⟩ := Library.bind_ok_inv h2
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h3
      obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3; cases Library.ok_inj h4
    | true =>
      simp only [↓reduceIte] at h3
      obtain ⟨isS, _, h4⟩ := Library.bind_ok_inv h3
      obtain ⟨own, _, h5⟩ := Library.bind_ok_inv h4
      cases own with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h5
        cases isS with
        | true =>
          simp only [↓reduceIte] at h5; cases Library.ok_inj h5
          exact ⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc)⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h5
          obtain ⟨_, _, h6⟩ := Library.bind_ok_inv h5; cases Library.ok_inj h6
      | true =>
        simp only [↓reduceIte] at h5
        obtain ⟨_, _, h6⟩ := Library.bind_ok_inv h5
        obtain ⟨_, _, h7⟩ := Library.bind_ok_inv h6
        cases Library.ok_inj h7

theorem glue_find_err_not_pass_ans {t : table.Table Ports Routes}
    {from_ : rules.Origin} {isMade : Bool} {seen : header.Seen} {f : table.Fate}
    (h : table.Table.find portRoom routeRoom t from_ isMade seen = ok (.Err f)) :
    (∀ held, f ≠ .Pass held) ∧ (∀ me, f ≠ .Answer me) := by
  have hway : ∀ (st : table.Stop),
      (do
        let w ← table.Table.way portRoom routeRoom t from_ isMade st.address
        match w with
        | table.Way.Hop hop =>
          let b ← table.leads_to hop st.address
          if (st.is_strict && st.is_followed) && (¬ b) then do
            let f1 ← table.Stop.unreached st; ok (core.result.Result.Err f1)
          else ok (core.result.Result.Ok ({ stop := st.address, hop } : table.Found))
        | table.Way.NoRoute => do let f1 ← table.Stop.unreached st; ok (core.result.Result.Err f1)
        | table.Way.Never => ok (core.result.Result.Err (table.Fate.Drop table.End.Unrouted))) = ok (.Err f) →
      (∀ held, f ≠ .Pass held) ∧ (∀ me, f ≠ .Answer me) := by
    intro st hw
    obtain ⟨w, _, h1⟩ := Library.bind_ok_inv hw
    cases w with
    | Never => cases Library.ok_inj h1; exact ⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc)⟩
    | NoRoute =>
      obtain ⟨f1, hf1, h2⟩ := Library.bind_ok_inv h1
      obtain rfl := core.result.Result.Err.inj (Library.ok_inj h2)
      exact glue_stop_unreached_not_pass_ans st f1 hf1
    | Hop _ =>
      obtain ⟨b, _, h2⟩ := Library.bind_ok_inv h1
      split at h2
      · obtain ⟨f1, hf1, h3⟩ := Library.bind_ok_inv h2
        obtain rfl := core.result.Result.Err.inj (Library.ok_inj h3)
        exact glue_stop_unreached_not_pass_ans st f1 hf1
      · cases Library.ok_inj h2
  have htail :
      (match seen.fault with
        | none =>
          if isMade then do
            let stop ← table.Stop.at seen.destination
            let w ← table.Table.way portRoom routeRoom t from_ isMade stop.address
            match w with
            | table.Way.Hop hop =>
              let b ← table.leads_to hop stop.address
              if (stop.is_strict && stop.is_followed) && (¬ b) then do
                let f1 ← table.Stop.unreached stop; ok (core.result.Result.Err f1)
              else ok (core.result.Result.Ok ({ stop := stop.address, hop } : table.Found))
            | table.Way.NoRoute => do let f1 ← table.Stop.unreached stop; ok (core.result.Result.Err f1)
            | table.Way.Never => ok (core.result.Result.Err (table.Fate.Drop table.End.Unrouted))
          else do
            let r ← table.Table.stop portRoom routeRoom t from_ seen
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf with
            | core.ops.control_flow.ControlFlow.Continue val =>
              let w ← table.Table.way portRoom routeRoom t from_ isMade val.address
              match w with
              | table.Way.Hop hop =>
                let b ← table.leads_to hop val.address
                if (val.is_strict && val.is_followed) && (¬ b) then do
                  let f1 ← table.Stop.unreached val; ok (core.result.Result.Err f1)
                else ok (core.result.Result.Ok ({ stop := val.address, hop } : table.Found))
              | table.Way.NoRoute => do let f1 ← table.Stop.unreached val; ok (core.result.Result.Err f1)
              | table.Way.Never => ok (core.result.Result.Err (table.Fate.Drop table.End.Unrouted))
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                table.Found (core.convert.FromSame table.Fate) residual
        | some octet => ok (core.result.Result.Err (table.Fate.Tell table.End.Malformed (message.Report.Wrong octet)))) =
      ok (.Err f) → (∀ held, f ≠ .Pass held) ∧ (∀ me, f ≠ .Answer me) := by
    intro h0
    cases hf : seen.fault with
    | some _ => rw [hf] at h0; cases Library.ok_inj h0; exact ⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc)⟩
    | none =>
      rw [hf] at h0
      cases isMade with
      | true =>
        simp only [↓reduceIte] at h0
        obtain ⟨st, _, h1⟩ := Library.bind_ok_inv h0; exact hway st h1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h0
        obtain ⟨r, hr, h1⟩ := Library.bind_ok_inv h0
        cases r with
        | Ok val =>
          obtain ⟨_, hbr, h1a⟩ := Library.bind_ok_inv h1
          unfold core.result.Result.Insts.CoreOpsTry.branch at hbr
          obtain rfl := Library.ok_inj hbr
          exact hway val h1a
        | Err f1 =>
          obtain ⟨_, hbr, h1a⟩ := Library.bind_ok_inv h1
          unfold core.result.Result.Insts.CoreOpsTry.branch at hbr
          obtain rfl := Library.ok_inj hbr
          simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_tc_ok] at h1a
          obtain rfl := core.result.Result.Err.inj (Library.ok_inj h1a)
          exact glue_stop_err_not_pass_ans portRoom routeRoom hr
  unfold table.Table.find at h
  cases from_ with
  | Host =>
    cases hf : seen.fault with
    | some _ => rw [hf] at h; cases Library.ok_inj h; exact ⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc)⟩
    | none => rw [hf] at h; obtain ⟨st, _, h1⟩ := Library.bind_ok_inv h; exact hway st h1
  | Port _ =>
    cases isMade with
    | true => simp only [↓reduceIte] at h; exact htail h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h
      obtain ⟨b, _, h2⟩ := Library.bind_ok_inv h1
      cases b with
      | true =>
        simp only [↓reduceIte] at h2; cases Library.ok_inj h2
        exact ⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc)⟩
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at h2; exact htail h2

private theorem glue_why_not_out_not_answer {t : table.Table Ports Routes}
    {arr : Option Usize} {seen : header.Seen} {port : Usize} {addr : fictionet_core.addresses.Address}
    {me : fictionet_core.addresses.Address}
    (h : table.Table.why_not_out portRoom routeRoom t arr seen port addr = ok (some (.Answer me))) :
    False := by
  unfold table.Table.why_not_out at h
  obtain ⟨op, _, h1⟩ := Library.bind_ok_inv h
  cases op with
  | none => cases Library.ok_inj h1
  | some used =>
    obtain ⟨b, _, h2⟩ := Library.bind_ok_inv h1
    cases b with
    | false => simp only [Bool.false_eq_true, ↓reduceIte] at h2; cases Library.ok_inj h2
    | true =>
      simp only [↓reduceIte] at h2
      have hsupTail : ∀ (ht : (do
          let b1 ← fictionet_layer_link.Link.supports_family placesMem used.link addr
          if b1 then do
            let mtu ← interface.Used.mtu used addr
            let i := Slice.len seen.octets
            let i1 ← Std.lift (UScalar.cast .Usize mtu)
            let b2 ← header.may_be_cut seen.octets
            if (i > i1) && (¬ b2) then ok (some (table.Fate.Tell table.End.TooBig (message.Report.TooBig mtu)))
            else ok none
          else ok (some (table.Fate.Tell table.End.Unrouted message.Report.NoRoute))) = ok (some (.Answer me))),
          False := by
        intro ht
        obtain ⟨b1, _, t1⟩ := Library.bind_ok_inv ht
        cases b1 with
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at t1; cases Library.ok_inj t1
        | true =>
          simp only [↓reduceIte] at t1
          obtain ⟨_, _, t2⟩ := Library.bind_ok_inv t1
          simp only [Std.lift, Std.bind_ok] at t2
          obtain ⟨_, _, t3⟩ := Library.bind_ok_inv t2
          split at t3 <;> cases Library.ok_inj t3
      cases arr with
      | none => exact hsupTail h2
      | some arrival1 =>
        obtain ⟨b1, _, h3⟩ := Library.bind_ok_inv h2
        cases b1 with
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at h3; cases Library.ok_inj h3
        | true =>
          simp only [↓reduceIte] at h3
          obtain ⟨o1, _, h4⟩ := Library.bind_ok_inv h3
          split at h4
          · cases Library.ok_inj h4
          · split at h4
            · cases Library.ok_inj h4
            · obtain ⟨_, _, h5⟩ := Library.bind_ok_inv h4
              obtain ⟨_, _, h6⟩ := Library.bind_ok_inv h5
              split at h6
              · cases Library.ok_inj h6
              · obtain ⟨_, _, h7⟩ := Library.bind_ok_inv h6
                split at h7
                · cases hsrc : seen.source <;> (rw [hsrc] at h7; cases Library.ok_inj h7)
                · exact hsupTail h7

theorem glue_settle_answer_family {t : table.Table Ports Routes}
    {from_ : rules.Origin} {isMade : Bool} {seen : header.Seen} {found : table.Found}
    {hop : rules.Hop} {me : fictionet_core.addresses.Address}
    (hvs : Effect.Header.ValidSeen seen)
    (hs : table.Table.settle portRoom routeRoom t from_ isMade seen found hop = ok (.Answer me)) :
    Flows.SameFamily me seen.source := by
  unfold table.Table.settle at hs
  cases hop with
  | Port p a =>
    have hport : ∀ (arr : Option Usize),
        (do
          let why ← table.Table.why_not_out portRoom routeRoom t arr seen p a
          match why with
          | none =>
            ok (table.Fate.Pass
              { is_made := isMade, stop := found.stop, found := found.hop, hop := .Port p a,
                sent := 0#usize, is_asked := false })
          | some fate => ok fate) = ok (.Answer me) →
        Flows.SameFamily me seen.source := by
      intro arr h0
      obtain ⟨ow, hwo, w2⟩ := Library.bind_ok_inv h0
      cases ow with
      | none => cases Library.ok_inj w2
      | some wf =>
        obtain rfl := Library.ok_inj w2
        exact False.elim (glue_why_not_out_not_answer portRoom routeRoom hwo)
    cases from_ with
    | Host => exact hport none hs
    | Port arrival =>
      cases isMade with
      | true => exact hport none hs
      | false => exact hport (some arrival) hs
  | Host =>
    obtain ⟨ow, hwh, w1⟩ := Library.bind_ok_inv hs
    cases ow with
    | none => cases Library.ok_inj w1
    | some wf =>
      obtain rfl := Library.ok_inj w1
      unfold table.Table.why_not_for_host at hwh
      cases isMade with
      | true => cases hhn : t.has_net <;> simp [hhn] at hwh
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hwh
        obtain ⟨b, _, wh1⟩ := Library.bind_ok_inv hwh
        cases b with
        | false => cases hhn : t.has_net <;> simp [hhn] at wh1
        | true =>
          simp only [↓reduceIte] at wh1
          obtain ⟨oa, hoa, wh2⟩ := Library.bind_ok_inv wh1
          cases oa with
          | none => cases hhn : t.has_net <;> simp [hhn] at wh2
          | some me' =>
            have hEq := Option.some.inj (Library.ok_inj wh2)
            cases hEq
            exact answerer_same_family portRoom routeRoom t from_ seen me hvs hoa

end GlueTableBounds

end RouterProofs.Top
