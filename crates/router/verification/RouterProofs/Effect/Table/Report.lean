import FictionetRouter.Groups.table_Table_better_hop
import FictionetRouter.Groups.table_Table_report
import FictionetRouter.Groups.table_Table_write_options
import RouterProofs.Effect.Table.Clock
import RouterProofs.Effect.Table.Port
import RouterProofs.Effect.Table.SourceTowards
import RouterProofs.Effect.Table.MtuBy

/-! # Effect of `Table::better_hop`, `Table::report`, and `Table::write_options`

This is the only file that unfolds `table.Table.better_hop`,
`table.Table.report`, and `table.Table.write_options`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Table

/-- `Table::better_hop` always returns an optional `Neighbor` whenever its
`interface`, `header`, `options`, `Link`, and `kinds` helpers are total. -/
theorem better_hop_ok {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (from_ : rules.Origin)
    (seen : header.Seen) (hop : rules.Hop)
    (hOwns : ∀ (s : Slice (interface.Port D)) a, ∃ b : Bool, interface.owns s from_ a = ok b)
    (hAt : ∀ (s : Slice (interface.Port D)) (p : Usize),
      ∃ o : Option (interface.Used D), interface.at s p = ok o)
    (hShared : ∀ (u : interface.Used D) a b, ∃ r : Bool, interface.Used.is_shared u a b = ok r)
    (hHdr : ∀ (u : interface.Used D) a b, interface.Used.is_shared u a b = ok true →
      ∃ hdr : Slice U8, header.header4 seen.octets = ok hdr)
    (hHas : ∀ hdr, ∃ b : Bool, options.has_route hdr = ok b)
    (hHw : ∀ u : interface.Used D,
      ∃ o : Option (Array U8 6#usize),
        fictionet_layer_link.Link.hardware_addr
          fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
          u.link = ok o)
    (hNbr : ∀ (u : interface.Used D) a, ∃ n : message.Neighbor, interface.Used.neighbor u a = ok n)
    (hNet : ∀ (u : interface.Used D) a, ∃ o : Option U8, interface.Used.network_of u a = ok o)
    (hLLU : ∀ (u : interface.Used D), ∃ o : Option fictionet_core.addresses.Address, interface.Used.link_local u = ok o)
    (hLL : ∀ a, ∃ r : Bool, kinds.is_link_local a = ok r)
    (hSame : ∀ a b, ∃ r : Bool, kinds.same a b = ok r) :
    ∃ out : Option message.Neighbor,
      table.Table.better_hop portRoom routeRoom t from_ seen hop = ok out := by
  unfold table.Table.better_hop
  cases from_ with
  | Host => exact ⟨none, rfl⟩
  | Port arrival =>
    cases hop with
    | Host => exact ⟨none, rfl⟩
    | Port port address =>
      dsimp only
      by_cases hne : arrival != port
      · exact ⟨none, by rw [ite_eq_left hne]⟩
      · rw [ite_eq_right hne]
        obtain ⟨s, hall, _, _, _⟩ := Room.all_spec hPorts t.ports
        obtain ⟨owns, howns⟩ := hOwns s seen.source
        rw [hall, bind_ok, howns, bind_ok]
        cases owns with
        | true => exact ⟨none, rfl⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨s', _, _, hport⟩ := port_spec hPorts routeRoom t port
          obtain ⟨o, ho⟩ := hAt s' port
          rw [hport, ho, bind_ok]
          cases o with
          | none => exact ⟨none, rfl⟩
          | some used =>
            dsimp only
            cases address with
            | V4 o4 =>
              obtain ⟨b1, hb1⟩ := hShared used seen.source (.V4 o4)
              dsimp only
              rw [hb1, bind_ok]
              cases b1 with
              | false => exact ⟨none, rfl⟩
              | true =>
                simp only [↓reduceIte]
                obtain ⟨hdr, hhdr⟩ := hHdr used seen.source (.V4 o4) hb1
                obtain ⟨b2, hb2⟩ := hHas hdr
                rw [hhdr, bind_ok, hb2, bind_ok]
                cases b2 with
                | true => exact ⟨none, rfl⟩
                | false =>
                  simp only [Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
                  obtain ⟨o1, ho1⟩ := hHw used
                  rw [ho1, bind_ok]
                  by_cases hb3 : core.option.Option.is_some o1
                  · rw [ite_eq_left hb3]
                    obtain ⟨n, hn⟩ := hNbr used (.V4 o4)
                    exact ⟨some n, by rw [hn, bind_ok]⟩
                  · exact ⟨none, by rw [ite_eq_right hb3]⟩
            | V6 o6 =>
              obtain ⟨o1, ho1⟩ := hNet used seen.source
              dsimp only
              rw [ho1, bind_ok]
              by_cases hb1 : core.option.Option.is_some o1
              · rw [ite_eq_left hb1]
                obtain ⟨o2, ho2⟩ := hLLU used
                rw [ho2, bind_ok]
                by_cases hb2 : core.option.Option.is_some o2
                · rw [ite_eq_left hb2]
                  obtain ⟨b3, hb3⟩ := hLL (.V6 o6)
                  rw [hb3, bind_ok]
                  cases b3 with
                  | true =>
                    simp only [↓reduceIte]
                    obtain ⟨o3, ho3⟩ := hHw used
                    rw [ho3, bind_ok]
                    by_cases hb4 : core.option.Option.is_some o3
                    · rw [ite_eq_left hb4]
                      obtain ⟨n, hn⟩ := hNbr used (.V6 o6)
                      exact ⟨some n, by rw [hn, bind_ok]⟩
                    · exact ⟨none, by rw [ite_eq_right hb4]⟩
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    obtain ⟨b4, hb4⟩ := hSame (.V6 o6) seen.destination
                    rw [hb4, bind_ok]
                    cases b4 with
                    | false => exact ⟨none, rfl⟩
                    | true =>
                      simp only [↓reduceIte]
                      obtain ⟨o3, ho3⟩ := hHw used
                      rw [ho3, bind_ok]
                      by_cases hb5 : core.option.Option.is_some o3
                      · rw [ite_eq_left hb5]
                        obtain ⟨n, hn⟩ := hNbr used (.V6 o6)
                        exact ⟨some n, by rw [hn, bind_ok]⟩
                      · exact ⟨none, by rw [ite_eq_right hb5]⟩
                · exact ⟨none, by rw [ite_eq_right hb2]⟩
              · exact ⟨none, by rw [ite_eq_right hb1]⟩

/-- `Table::report` always succeeds, returns an optional length `≤ most`, and
preserves `ports.length`, `routes`, `now`, `expiry`, `has_net`, and `waiting`. -/
theorem report_spec {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (from_ : rules.Origin)
    (seen : header.Seen) (report : message.Report) (most : Usize)
    (out : Array U8 1280#usize)
    (hMayBe : ∃ b : Bool, table.Table.may_be_told portRoom routeRoom t seen = ok b)
    (hWay : ∃ w : table.Way, table.Table.way portRoom routeRoom t from_ true seen.source = ok w)
    (hTell : ∀ hop, ∃ o : Option fictionet_core.addresses.Address,
      table.Table.teller portRoom routeRoom t from_ hop seen.source report = ok o)
    (hMtu : ∀ hop, ∃ m : Usize, table.Table.mtu_by portRoom routeRoom t hop most = ok m)
    (hAt : ∀ (s : Slice (interface.Port D)) (p : Usize),
      ∃ (o : Option (interface.Used D)) (at_back : Option (interface.Used D) → Slice (interface.Port D)),
        interface.at_mut s p = ok (o, at_back) ∧
        ∀ o', (at_back o').length = s.length)
    (hLim : ∀ (lim : fictionet_layer_ip.icmp.Limit) (ms : U64),
      ∃ b lim', fictionet_layer_ip.icmp.Limit.take lim ms = ok (b, lim'))
    (hWrite : ∀ src mtu id,
      ∃ (o : Option Usize) (buf : Array U8 1280#usize),
        message.write seen.octets report (src, seen.source) mtu id out = ok (o, buf)) :
    ∃ (res : Option Usize) (t' : table.Table Ports Routes) (out' : Array U8 1280#usize),
      table.Table.report portRoom routeRoom t from_ seen report most out = ok (res, t', out') ∧
      (∀ len, res = some len → len ≤ most) ∧
      (portsIn t'.ports).length = (portsIn t.ports).length ∧
      t'.routes = t.routes ∧ t'.now = t.now ∧ t'.expiry = t.expiry ∧
      t'.has_net = t.has_net ∧ t'.waiting = t.waiting := by
  obtain ⟨b, hb⟩ := hMayBe
  unfold table.Table.report
  rw [hb, bind_ok]
  cases b with
  | false => exact ⟨none, t, out, rfl, (fun _ h => nomatch h), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | true =>
    simp only [↓reduceIte]
    obtain ⟨w, hw⟩ := hWay
    rw [hw, bind_ok]
    cases w with
    | NoRoute => exact ⟨none, t, out, rfl, (fun _ h => nomatch h), rfl, rfl, rfl, rfl, rfl, rfl⟩
    | Never => exact ⟨none, t, out, rfl, (fun _ h => nomatch h), rfl, rfl, rfl, rfl, rfl, rfl⟩
    | Hop hop =>
      obtain ⟨o, ho⟩ := hTell hop
      simp only [ho, bind_ok]
      cases o with
      | none => exact ⟨none, t, out, rfl, (fun _ h => nomatch h), rfl, rfl, rfl, rfl, rfl, rfl⟩
      | some src =>
        obtain ⟨mtu, hmtu⟩ := hMtu hop
        obtain ⟨b1, t1, hmt, hplen, hroutes, hnow, hexp, hnet, hwait, _⟩ :=
          may_tell_spec hPorts routeRoom t from_ hAt hLim
        simp only [hmtu, bind_ok, hmt, uncurry_apply_pair]
        cases b1 with
        | false =>
          exact ⟨none, t1, out, rfl, (fun _ h => nomatch h), hplen, hroutes, hnow, hexp, hnet, hwait⟩
        | true =>
          simp only [↓reduceIte]
          obtain ⟨o1, out1, hwr⟩ :=
            hWrite src mtu (core.num.U16.wrapping_add t1.identification 1#u16)
          cases o1 with
          | none =>
            simp only [lift, bind_ok, hwr, uncurry_apply_pair]
            exact ⟨none,
              { t1 with identification := core.num.U16.wrapping_add t1.identification 1#u16 },
              out1, rfl, (fun _ h => nomatch h), hplen, hroutes, hnow, hexp, hnet, hwait⟩
          | some len =>
            simp only [lift, bind_ok, hwr, uncurry_apply_pair]
            by_cases hle : len <= most
            · exact ⟨some len,
                { t1 with identification := core.num.U16.wrapping_add t1.identification 1#u16 },
                out1, by rw [ite_eq_left hle], (fun l hl => by cases hl; exact hle),
                hplen, hroutes, hnow, hexp, hnet, hwait⟩
            · exact ⟨none,
                { t1 with identification := core.num.U16.wrapping_add t1.identification 1#u16 },
                out1, by rw [ite_eq_right hle], (fun _ h => nomatch h),
                hplen, hroutes, hnow, hexp, hnet, hwait⟩

/-- `Table::report` with full element-wise port frame: updates at most `limit`
on port `from_` (via `Table::may_tell`) and `identification`, preserving
`device`, `link`, `device_mtu`, `own`, `wake`, `has_more` on every port. -/
theorem report_frame {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (from_ : rules.Origin)
    (seen : header.Seen) (report : message.Report) (most : Usize)
    (out : Array U8 1280#usize)
    (hMayBe : ∃ b : Bool, table.Table.may_be_told portRoom routeRoom t seen = ok b)
    (hWay : ∃ w : table.Way, table.Table.way portRoom routeRoom t from_ true seen.source = ok w)
    (hTell : ∀ hop, ∃ o : Option fictionet_core.addresses.Address,
      table.Table.teller portRoom routeRoom t from_ hop seen.source report = ok o)
    (hMtu : ∀ hop, ∃ m : Usize, table.Table.mtu_by portRoom routeRoom t hop most = ok m)
    (hAt : ∀ (s : Slice (interface.Port D)) (p : Usize),
      ∃ (o : Option (interface.Used D)) (at_back : Option (interface.Used D) → Slice (interface.Port D)),
        interface.at_mut s p = ok (o, at_back) ∧ AtMutFrame s p o at_back)
    (hLim : ∀ (lim : fictionet_layer_ip.icmp.Limit) (ms : U64),
      ∃ b lim', fictionet_layer_ip.icmp.Limit.take lim ms = ok (b, lim'))
    (hWrite : ∀ src mtu id,
      ∃ (o : Option Usize) (buf : Array U8 1280#usize),
        message.write seen.octets report (src, seen.source) mtu id out = ok (o, buf)) :
    ∃ (res : Option Usize) (t' : table.Table Ports Routes) (out' : Array U8 1280#usize),
      table.Table.report portRoom routeRoom t from_ seen report most out = ok (res, t', out') ∧
      (∀ len, res = some len → len ≤ most) ∧
      PortsOnlyMeta (portsIn t.ports) (portsIn t'.ports) ∧
      t'.routes = t.routes ∧ t'.now = t.now ∧ t'.expiry = t.expiry ∧
      t'.has_net = t.has_net ∧ t'.waiting = t.waiting := by
  obtain ⟨b, hb⟩ := hMayBe
  unfold table.Table.report
  rw [hb, bind_ok]
  cases b with
  | false =>
    exact ⟨none, t, out, rfl, (fun _ h => nomatch h), portsOnlyMeta_refl _, rfl, rfl, rfl, rfl, rfl⟩
  | true =>
    simp only [↓reduceIte]
    obtain ⟨w, hw⟩ := hWay
    rw [hw, bind_ok]
    cases w with
    | NoRoute =>
      exact ⟨none, t, out, rfl, (fun _ h => nomatch h), portsOnlyMeta_refl _, rfl, rfl, rfl, rfl, rfl⟩
    | Never =>
      exact ⟨none, t, out, rfl, (fun _ h => nomatch h), portsOnlyMeta_refl _, rfl, rfl, rfl, rfl, rfl⟩
    | Hop hop =>
      obtain ⟨o, ho⟩ := hTell hop
      simp only [ho, bind_ok]
      cases o with
      | none =>
        exact ⟨none, t, out, rfl, (fun _ h => nomatch h), portsOnlyMeta_refl _, rfl, rfl, rfl, rfl, rfl⟩
      | some src =>
        obtain ⟨mtu, hmtu⟩ := hMtu hop
        obtain ⟨b1, t1, hmt, hmeta, hroutes, hnow, hexp, hnet, hwait, _⟩ :=
          may_tell_frame hPorts routeRoom t from_ hAt hLim
        simp only [hmtu, bind_ok, hmt, uncurry_apply_pair]
        cases b1 with
        | false =>
          exact ⟨none, t1, out, rfl, (fun _ h => nomatch h), hmeta, hroutes, hnow, hexp, hnet, hwait⟩
        | true =>
          simp only [↓reduceIte]
          obtain ⟨o1, out1, hwr⟩ :=
            hWrite src mtu (core.num.U16.wrapping_add t1.identification 1#u16)
          cases o1 with
          | none =>
            simp only [lift, bind_ok, hwr, uncurry_apply_pair]
            exact ⟨none,
              { t1 with identification := core.num.U16.wrapping_add t1.identification 1#u16 },
              out1, rfl, (fun _ h => nomatch h), hmeta, hroutes, hnow, hexp, hnet, hwait⟩
          | some len =>
            simp only [lift, bind_ok, hwr, uncurry_apply_pair]
            by_cases hle : len <= most
            · exact ⟨some len,
                { t1 with identification := core.num.U16.wrapping_add t1.identification 1#u16 },
                out1, by rw [ite_eq_left hle], (fun l hl => by cases hl; exact hle),
                hmeta, hroutes, hnow, hexp, hnet, hwait⟩
            · exact ⟨none,
                { t1 with identification := core.num.U16.wrapping_add t1.identification 1#u16 },
                out1, by rw [ite_eq_right hle], (fun _ h => nomatch h),
                hmeta, hroutes, hnow, hexp, hnet, hwait⟩

/-- `Table::write_options` always returns a header slice whenever
`Table::source_towards`, `options.record`, and `options.follow_route` are
total. -/
theorem write_options_ok {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (header : Slice U8)
    (from_ : rules.Origin) (hop : rules.Hop)
    (hSrc : ∀ (s : Slice (interface.Port D)) (p : Usize) (a : fictionet_core.addresses.Address),
      ∃ o : Option fictionet_core.addresses.Address, interface.source_for s p a = ok o)
    (hRec : ∀ (s : Slice (interface.Port D)) (me : Array U8 4#usize) (clk : U32),
      ∃ h1 : Slice U8, options.record header s from_ me clk = ok h1 ∧ h1.length = header.length)
    (hFol : ∀ (h1 : Slice U8) (s : Slice (interface.Port D)) (me : Array U8 4#usize),
      h1.length = header.length →
      ∃ h2 : Slice U8, options.follow_route h1 s from_ me = ok h2 ∧ h2.length = h1.length) :
    ∃ out : Slice U8,
      table.Table.write_options portRoom routeRoom t header from_ hop = ok out ∧
      out.length = header.length := by
  unfold table.Table.write_options
  cases hop with
  | Host => exact ⟨header, rfl, rfl⟩
  | Port port addr =>
    obtain ⟨o, ho⟩ := source_towards_ok hPorts routeRoom t (.Port port addr) addr
      (fun s p => hSrc s p addr)
    simp only [ho, bind_ok]
    cases o with
    | none => exact ⟨header, rfl, rfl⟩
    | some a1 =>
      cases a1 with
      | V6 _ => exact ⟨header, rfl, rfl⟩
      | V4 me =>
        obtain ⟨ports, hall, _, _, _⟩ := Room.all_spec hPorts t.ports
        obtain ⟨ms, hms, _⟩ := now_ms_spec portRoom routeRoom t
        obtain ⟨h1, hh1, hh1len⟩ := hRec ports me (UScalar.cast .U32 ms ||| 2147483648#u32)
        obtain ⟨h2, hh2, hh2len⟩ := hFol h1 ports me hh1len
        exact ⟨h2, by simp only [hall, bind_ok, hms, lift, hh1, hh2], hh2len.trans hh1len⟩

end RouterProofs.Table
