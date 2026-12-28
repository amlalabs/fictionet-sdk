import RouterProofs.Top.BridgePollInvTable

/-! # Remaining table adapters and queue-step contract for `PollInv`

Proves `PollInv`-preserving totality for `Table::{better_hop,may_tell,report,
write_options,count,one_waits,one_goes}`, builds `pollQueueStepContract`, and
proves `drop_changed_poll_ok`, `advance_poll_ok`, and `free_read_poll_ok`. -/

open Aeneas Aeneas.Std Result Counted fictionet_router fictionet_router.interface RouterAccept

open RouterProofs.Effect.Places (placesMem)

open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Top

private theorem queue_usize_max_ge_316 : 316 ≤ Usize.max := by scalar_tac

section PollQueue

variable {D R Ports Routes Slots : Type} {MTU : Usize}
  (driver : fictionet_stack.device.Device D)
  (portRoom : room.Room Ports (Port (Recorded D)))
  (routeRoom : room.Room Routes RouteBy)
  (slotRoom : room.Room Slots (memory.Slot MTU))
  (portsIn : Ports → List (Port (Recorded D)))
  (routesIn : Routes → List RouteBy)
  (slotsIn : Slots → List (memory.Slot MTU))
  (slots : Slots)
  (rule : rules.Rule R)

theorem table_better_hop_poll_ok (hPorts : Keeps portRoom portsIn) (hPlaces : PollPlacesContract)
    (t : table.Table Ports Routes) (from_ : rules.Origin) (seen : header.Seen) (hop : rules.Hop)
    (hportsInv : ∀ p ∈ portsIn t.ports, PortInv MTU p)
    (hvalid : Effect.Header.ValidSeen seen) :
    ∃ o, table.Table.better_hop portRoom routeRoom t from_ seen hop = ok o := by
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
        obtain ⟨owns, howns⟩ := Effect.Interface.owns_ok Effect.Interface.kindsTotal s (.Port arrival) seen.source
        rw [hall, Std.bind_ok, howns, Std.bind_ok]
        cases owns with
        | true => exact ⟨none, rfl⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨s', _, hs'val, hport⟩ := Table.port_spec hPorts routeRoom t port
          rw [hport, Effect.Interface.at_ok, hs'val, Std.bind_ok]
          cases hu : (portsIn t.ports)[port.val]?.bind (·.used) with
          | none => exact ⟨none, rfl⟩
          | some used =>
            dsimp only
            have hlinkInv : PlacesLinkInv used.link := by
              cases hg : (portsIn t.ports)[port.val]? with
              | none => rw [hg] at hu; cases hu
              | some prt => rw [hg, Option.bind_some] at hu; exact (hportsInv prt (List.mem_of_getElem? hg) used hu).2
            have hhw : ∃ o, fictionet_layer_link.Link.hardware_addr placesMem used.link = ok o := by
              unfold fictionet_layer_link.Link.hardware_addr; cases used.link.medium <;> exact ⟨_, rfl⟩
            have hnbr : ∀ addr, ∃ n, interface.Used.neighbor used addr = ok n := fun addr =>
              let ⟨n, hn, _⟩ := Effect.Interface.used_neighbor_ok used addr (fun a => hPlaces.nd_resolved_ok used.link a hlinkInv)
              ⟨n, hn⟩
            cases address with
            | V4 o4 =>
              dsimp only
              obtain ⟨b1, hb1⟩ := Effect.Interface.used_is_shared_ok Effect.Interface.kindsTotal used seen.source (.V4 o4)
              rw [hb1, Std.bind_ok]
              cases b1 with
              | false => exact ⟨none, rfl⟩
              | true =>
                simp only [↓reduceIte]
                obtain ⟨_, hv4src⟩ := is_shared_v4_forces_v4 used seen.source o4 hb1
                rcases hvalid with ⟨_, _, _, _, h20, _, _, hihl_le, _, _⟩ | ⟨_, _, hs6, _⟩
                · obtain ⟨hdr, hhdr, _, hhdr60, _⟩ :=
                    Library.ok_of_spec (Effect.Header.header4_spec seen.octets (by omega) hihl_le)
                  have hfit : hdr.length + 256 ≤ Usize.max := by
                    have hmax : 316 ≤ Usize.max := queue_usize_max_ge_316
                    omega
                  obtain ⟨b2, hb2⟩ := Effect.Options.has_route_total hdr hfit
                  rw [hhdr, Std.bind_ok, hb2, Std.bind_ok]
                  cases b2 with
                  | true => exact ⟨none, rfl⟩
                  | false =>
                    obtain ⟨o1, ho1⟩ := hhw
                    simp only [Bool.false_eq_true, not_false_eq_true, ↓reduceIte, ho1, Std.bind_ok]
                    by_cases hb3 : core.option.Option.is_some o1
                    · obtain ⟨n, hn⟩ := hnbr (.V4 o4); exact ⟨some n, by rw [ite_eq_left hb3, hn, Std.bind_ok]⟩
                    · exact ⟨none, by rw [ite_eq_right hb3]⟩
                · rw [hv4src] at hs6; cases hs6
            | V6 o6 =>
              dsimp only
              obtain ⟨o1, ho1⟩ := Effect.Interface.used_network_of_ok Effect.Interface.kindsTotal used seen.source
              rw [ho1, Std.bind_ok]
              by_cases hb1 : core.option.Option.is_some o1
              · rw [ite_eq_left hb1]
                obtain ⟨o2, ho2⟩ := Effect.Interface.used_link_local_ok Effect.Interface.kindsTotal used
                rw [ho2, Std.bind_ok]
                by_cases hb2 : core.option.Option.is_some o2
                · rw [ite_eq_left hb2]
                  obtain ⟨b3, hb3⟩ := Effect.Kinds.is_link_local_ok (.V6 o6)
                  rw [hb3, Std.bind_ok]
                  cases b3 with
                  | true =>
                    obtain ⟨o3, ho3⟩ := hhw
                    simp only [↓reduceIte, ho3, Std.bind_ok]
                    by_cases hb4 : core.option.Option.is_some o3
                    · obtain ⟨n, hn⟩ := hnbr (.V6 o6); exact ⟨some n, by rw [ite_eq_left hb4, hn, Std.bind_ok]⟩
                    · exact ⟨none, by rw [ite_eq_right hb4]⟩
                  | false =>
                    obtain ⟨b4, hb4⟩ := Effect.Kinds.same_ok (.V6 o6) seen.destination
                    simp only [Bool.false_eq_true, ↓reduceIte, hb4, Std.bind_ok]
                    cases b4 with
                    | false => exact ⟨none, rfl⟩
                    | true =>
                      obtain ⟨o3, ho3⟩ := hhw
                      simp only [↓reduceIte, ho3, Std.bind_ok]
                      by_cases hb5 : core.option.Option.is_some o3
                      · obtain ⟨n, hn⟩ := hnbr (.V6 o6); exact ⟨some n, by rw [ite_eq_left hb5, hn, Std.bind_ok]⟩
                      · exact ⟨none, by rw [ite_eq_right hb5]⟩
                · exact ⟨none, by rw [ite_eq_right hb2]⟩
              · exact ⟨none, by rw [ite_eq_right hb1]⟩

theorem table_may_tell_poll_ok {numPorts : Nat} {routes : Routes}
    (hPorts : Keeps portRoom portsIn)
    {s : router.Router Ports Routes Slots R} (from_ : rules.Origin)
    (hs : PollInv portsIn slotsIn slots numPorts routes s) :
    ∃ b t', table.Table.may_tell portRoom routeRoom s.table from_ = ok (b, t') ∧
      PollInv portsIn slotsIn slots numPorts routes { s with table := t' } := by
  obtain ⟨ms, hms, _⟩ := Table.now_ms_spec portRoom routeRoom s.table
  unfold table.Table.may_tell
  rw [hms, Std.bind_ok]
  cases from_ with
  | Host =>
    obtain ⟨b, l', hl, hltok⟩ := IpLayerQueue.limit_take_ok s.table.limit ms hs.reach.host_limit_le
    refine ⟨b, { s.table with limit := l' }, by simp [hl], ?_⟩
    exact pollInv_with_ports_only_meta portsIn slotsIn slots hs (Table.portsOnlyMeta_refl _) rfl rfl hltok
      hs.reach.port_limit_le
  | Port port =>
    dsimp only
    obtain ⟨o, back, hpm, hnone, hsome⟩ := pollInv_port_mut_update portRoom routeRoom portsIn slotsIn slots hPorts port hs
    rw [hpm, Std.bind_ok]; simp only [Std.uncurry_apply_pair]
    cases o with
    | none => exact ⟨false, back none, rfl, hnone rfl⟩
    | some used =>
      obtain ⟨hmtu, hlink, hextra, hnow, hlim, hupd⟩ := hsome used rfl
      obtain ⟨b, l', hl, hltok⟩ := IpLayerQueue.limit_take_ok used.limit ms hlim
      exact ⟨b, back (some { used with limit := l' }), by simp only [hl, Std.bind_ok, Std.uncurry_apply_pair],
        hupd { used with limit := l' } hmtu hlink hextra hnow hltok⟩

theorem table_report_poll_ok {numPorts : Nat} {routes : Routes}
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn)
    {s : router.Router Ports Routes Slots R} (from_ : rules.Origin) (seen : header.Seen)
    (rep : message.Report) (out : Array U8 1280#usize)
    (hs : PollInv portsIn slotsIn slots numPorts routes s)
    (hvalid : Effect.Header.ValidSeen seen) :
    ∃ o t' out', table.Table.report portRoom routeRoom s.table from_ seen rep MTU out = ok (o, t', out') ∧
      (∀ len, o = some len → len.val ≤ 1280 ∧ len.val ≤ MTU.val) ∧
      PollInv portsIn slotsIn slots numPorts routes { s with table := t' } := by
  have hkPred : Effect.Header.KindsPredTotal :=
    ⟨Effect.Kinds.is_unicast_ok, Effect.Kinds.is_v4_ok, Effect.Kinds.is_link_local_ok⟩
  obtain ⟨bm, hbm⟩ := Table.may_be_told_ok hPorts routeRoom s.table seen
    (let ⟨b, hb, _⟩ := Library.ok_of_spec (Effect.Header.may_be_told_spec hkPred seen hvalid); ⟨b, hb⟩)
    (fun s' p a => Effect.Interface.broadcasts_ok Effect.Interface.kindsTotal s' p a)
  unfold table.Table.report
  rw [hbm, Std.bind_ok]
  cases bm with
  | false => exact ⟨none, s.table, out, rfl, (fun _ h => nomatch h), hs⟩
  | true =>
    simp only [↓reduceIte]
    obtain ⟨w, hw⟩ := table_way_poll_ok portRoom routeRoom portsIn routesIn hPorts hRoutes s.table from_ true seen.source
    rw [hw, Std.bind_ok]
    cases w with
    | NoRoute | Never => exact ⟨none, s.table, out, rfl, (fun _ h => nomatch h), hs⟩
    | Hop hop =>
      dsimp only
      obtain ⟨osrc, hosrc⟩ := Table.teller_ok hPorts routeRoom s.table from_ hop seen.source rep
        (fun s' p => Effect.Interface.source_for_ok s' p seen.source)
        (fun s' p => ⟨_, Effect.Interface.at_ok s' p⟩)
        (fun u => Effect.Interface.used_link_local_ok Effect.Interface.kindsTotal u)
      rw [hosrc, Std.bind_ok]
      cases osrc with
      | none => exact ⟨none, s.table, out, rfl, (fun _ h => nomatch h), hs⟩
      | some src =>
        dsimp only
        obtain ⟨mtu, hmtu⟩ := Table.mtu_by_ok hPorts routeRoom s.table hop MTU
          (fun s' p => ⟨_, Effect.Interface.at_ok s' p⟩) (fun u a => ⟨_, Effect.Interface.mtu_ok u a⟩)
        obtain ⟨b1, t1, hmt, hs1⟩ := table_may_tell_poll_ok portRoom routeRoom portsIn slotsIn slots hPorts from_ hs
        simp only [hmtu, hmt, Std.bind_ok, Std.uncurry_apply_pair]
        cases b1 with
        | false => exact ⟨none, t1, out, rfl, (fun _ h => nomatch h), hs1⟩
        | true =>
          simp only [↓reduceIte]
          let id := core.num.U16.wrapping_add t1.identification 1#u16
          have h20 := Effect.Header.validSeen_len_ge20 hvalid
          obtain ⟨⟨o1, out1⟩, hwr, hwrBound⟩ := Library.ok_of_spec
            (Effect.Message.write_spec seen.octets rep (src, seen.source) mtu id out (by omega))
          have hs2 : PollInv portsIn slotsIn slots numPorts routes
              { s with table := { t1 with identification := id } } :=
            pollInv_with_ports_only_meta portsIn slotsIn slots (s := { s with table := t1 }) hs1
              (Table.portsOnlyMeta_refl _) rfl rfl hs1.reach.host_limit_le hs1.reach.port_limit_le
          simp only [Std.lift, Std.bind_ok]
          dsimp only [id] at hwr
          rw [hwr, Std.bind_ok]; simp only [Std.uncurry_apply_pair]
          cases o1 with
          | none => exact ⟨none, { t1 with identification := id }, out1, rfl, (fun _ h => nomatch h), hs2⟩
          | some len =>
            dsimp only
            by_cases hle : len <= MTU
            · exact ⟨some len, { t1 with identification := id }, out1, by rw [ite_eq_left hle],
                fun l hl => (by obtain rfl := Option.some.inj hl; exact ⟨hwrBound len rfl, by scalar_tac⟩), hs2⟩
            · exact ⟨none, { t1 with identification := id }, out1, by rw [ite_eq_right hle],
                (fun _ h => nomatch h), hs2⟩

theorem table_write_options_poll_ok (hPorts : Keeps portRoom portsIn)
    (t : table.Table Ports Routes) (hdr : Slice U8) (from_ : rules.Origin) (hop : rules.Hop)
    (hok : Effect.Options.OptionsOk hdr) :
    ∃ out, table.Table.write_options portRoom routeRoom t hdr from_ hop = ok out ∧
      out.length = hdr.length := by
  have hOwns : Effect.Options.OwnsTotal (Recorded D) := fun s f a =>
    Effect.Interface.owns_ok Effect.Interface.kindsTotal s f a
  have hrec : ∀ (s : Slice (Port (Recorded D))) (me : Array U8 4#usize) (clk : U32),
      ∃ h1, options.record hdr s from_ me clk = ok h1 ∧ h1.length = hdr.length ∧
        Effect.Options.SourceRoutesOk h1 := fun s me clk => by
    obtain ⟨h1, hh1, hlen, hsr⟩ := Library.ok_of_spec (Effect.Options.record_spec hOwns hdr s from_ me clk hok)
    exact ⟨h1, hh1, hlen, hsr⟩
  unfold table.Table.write_options
  cases hop with
  | Host => exact ⟨hdr, rfl, rfl⟩
  | Port port addr =>
    dsimp only
    obtain ⟨o, ho⟩ := Table.source_towards_ok hPorts routeRoom t (.Port port addr) addr
      (fun s p => Effect.Interface.source_for_ok s p addr)
    rw [ho, Std.bind_ok]
    cases o with
    | none => exact ⟨hdr, rfl, rfl⟩
    | some a1 =>
      cases a1 with
      | V6 _ => exact ⟨hdr, rfl, rfl⟩
      | V4 me =>
        dsimp only
        obtain ⟨ports, hall, _, _, _⟩ := Room.all_spec hPorts t.ports
        obtain ⟨ms, hms, _⟩ := Table.now_ms_spec portRoom routeRoom t
        let clk : U32 := UScalar.cast .U32 ms ||| 2147483648#u32
        obtain ⟨h1, hh1, hh1len, hsr1⟩ := hrec ports me clk
        obtain ⟨h2, hh2, hh2len⟩ := Library.ok_of_spec (Effect.Options.follow_route_spec hOwns h1 ports from_ me hsr1)
        exact ⟨h2, by rw [hall, Std.bind_ok, hms, Std.bind_ok, Std.lift, Std.bind_ok, Std.lift, Std.bind_ok,
          hh1, Std.bind_ok, hh2], hh2len.trans hh1len⟩

theorem table_count_poll_ok {numPorts : Nat} {routes : Routes}
    (hPorts : Keeps portRoom portsIn)
    {s : router.Router Ports Routes Slots R} (from_ : rules.Origin) (end_ : table.End)
    (hs : PollInv portsIn slotsIn slots numPorts routes s) :
    ∃ t', table.Table.count portRoom routeRoom s.table from_ end_ = ok t' ∧
      PollInv portsIn slotsIn slots numPorts routes { s with table := t' } := by
  unfold table.Table.count
  cases from_ with
  | Host => exact ⟨s.table, rfl, hs⟩
  | Port port =>
    dsimp only
    obtain ⟨o, back, hpm, hnone, hsome⟩ := pollInv_port_mut_update portRoom routeRoom portsIn slotsIn slots hPorts port hs
    rw [hpm, Std.bind_ok]; simp only [Std.uncurry_apply_pair]
    cases o with
    | none => exact ⟨back none, rfl, hnone rfl⟩
    | some used =>
      obtain ⟨hmtu, hlink, hextra, hnow, hlim, hupd⟩ := hsome used rfl
      cases end_ <;>
        (dsimp only
         simp only [Std.bind_ok, Std.uncurry_apply_pair]
         obtain ⟨nxt, hadd, _⟩ := Table.add_one_spec _
         rw [hadd, Std.bind_ok]
         exact ⟨_, rfl, hupd _ hmtu hlink hextra hnow hlim⟩)

theorem table_one_waits_poll_ok {numPorts : Nat} {routes : Routes}
    (hPorts : Keeps portRoom portsIn)
    {s : router.Router Ports Routes Slots R} (from_ : rules.Origin)
    (hs : PollInv portsIn slotsIn slots numPorts routes s) :
    ∃ t', table.Table.one_waits portRoom routeRoom s.table from_ = ok t' ∧
      PollInv portsIn slotsIn slots numPorts routes { s with table := t' } := by
  obtain ⟨n, hn⟩ := Table.waiting_spec hPorts routeRoom s.table from_
    (fun sl p => let ⟨m, hm, _⟩ := Effect.Interface.waiting_ok sl p; ⟨m, hm⟩)
  unfold table.Table.one_waits table.Table.set_waiting
  rw [hn, Std.bind_ok, Std.lift, Std.bind_ok]
  cases from_ with
  | Host =>
    exact ⟨_, rfl, pollInv_with_ports_only_meta portsIn slotsIn slots hs (Table.portsOnlyMeta_refl _) rfl rfl
      hs.reach.host_limit_le hs.reach.port_limit_le⟩
  | Port port =>
    dsimp only
    obtain ⟨o, back, hpm, hnone, hsome⟩ := pollInv_port_mut_update portRoom routeRoom portsIn slotsIn slots hPorts port hs
    rw [hpm, Std.bind_ok]; simp only [Std.uncurry_apply_pair]
    cases o with
    | none => exact ⟨back none, rfl, hnone rfl⟩
    | some used =>
      obtain ⟨hmtu, hlink, hextra, hnow, hlim, hupd⟩ := hsome used rfl
      exact ⟨_, rfl, hupd _ hmtu hlink hextra hnow hlim⟩

theorem table_one_goes_poll_ok {numPorts : Nat} {routes : Routes}
    (hPorts : Keeps portRoom portsIn)
    {s : router.Router Ports Routes Slots R} (from_ : rules.Origin)
    (hs : PollInv portsIn slotsIn slots numPorts routes s) :
    ∃ t', table.Table.one_goes portRoom routeRoom s.table from_ = ok t' ∧
      PollInv portsIn slotsIn slots numPorts routes { s with table := t' } := by
  obtain ⟨n, hn⟩ := Table.waiting_spec hPorts routeRoom s.table from_
    (fun sl p => let ⟨m, hm, _⟩ := Effect.Interface.waiting_ok sl p; ⟨m, hm⟩)
  unfold table.Table.one_goes table.Table.set_waiting
  rw [hn, Std.bind_ok, Std.lift, Std.bind_ok]
  cases from_ with
  | Host =>
    exact ⟨_, rfl, pollInv_with_ports_only_meta portsIn slotsIn slots hs (Table.portsOnlyMeta_refl _) rfl rfl
      hs.reach.host_limit_le hs.reach.port_limit_le⟩
  | Port port =>
    dsimp only
    obtain ⟨o, back, hpm, hnone, hsome⟩ := pollInv_port_mut_update portRoom routeRoom portsIn slotsIn slots hPorts port hs
    rw [hpm, Std.bind_ok]; simp only [Std.uncurry_apply_pair]
    cases o with
    | none => exact ⟨back none, rfl, hnone rfl⟩
    | some used =>
      obtain ⟨hmtu, hlink, hextra, hnow, hlim, hupd⟩ := hsome used rfl
      exact ⟨_, rfl, hupd _ hmtu hlink hextra hnow hlim⟩

/-! ## 3. `QueueStepContract` for `PollInv`, plus `drop_changed`, `advance`, `free_read` -/

theorem pollQueueStepContract
    (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    {numPorts : Nat} {routes : Routes} {nSlots : Usize}
    (hn : nSlots.val = (slotsIn slots).length) :
    Effect.Router.QueueStepContract portRoom routeRoom slotRoom rule (recording driver)
      (PollInv portsIn slotsIn slots numPorts routes) (ValidPlace slotsIn) nSlots where
  len s hs := by
    obtain ⟨m, hm, hmv⟩ := Queue.len_spec hSlots s.queue
    have heq : m = nSlots := UScalar.eq_of_val_eq (by rw [hmv, hs.reach.base.slots_len, hn])
    rwa [heq] at hm
  first s hs := by
    obtain ⟨waiting, free, hv, _⟩ := hs.reach.base.queue_valid
    rw [Queue.first_spec hSlots s.queue]
    refine ⟨_, rfl, fun p hp => ?_⟩
    by_cases hlt : s.queue.first.val < (slotsIn s.queue.slots).length
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at hp; subst hp
      obtain ⟨suf, hwait, _⟩ := poll_chain_cons_of_lt hv.wait_chain hlt
      have hend : (slotsIn s.queue.slots).length ≤ queue.END.val := by
        have hmax := Room.length_le_max hSlots s.queue.slots
        have hE : queue.END.val = Usize.max := by unfold queue.END core.num.Usize.MAX; rfl
        omega
      exact ⟨waiting, free, suf, hv,
        by rw [hwait]; exact Queue.PlaceIn.head (place := ⟨queue.END, s.queue.first⟩) (suf := suf) hend⟩
    · simp only [hlt, ↓reduceIte] at hp; cases hp
  slot s place _ hvp := by
    obtain ⟨waiting, _, _, hv, hpin⟩ := hvp
    exact ⟨_, Queue.slot_spec hSlots s.queue place.at (Queue.chain_lt hv.wait_chain _ (poll_placeIn_at_mem hpin))⟩
  after s place _ hvp := by
    obtain ⟨waiting, free, waiting', hv, hpin⟩ := hvp
    have hat := Queue.chain_lt hv.wait_chain _ (poll_placeIn_at_mem hpin)
    rw [Queue.after_spec hSlots s.queue place hat]
    refine ⟨_, rfl, fun p hp => ?_⟩
    set nxt := ((slotsIn s.queue.slots)[place.at.val]'hat).next
    by_cases hlt : nxt.val < (slotsIn s.queue.slots).length
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at hp; subst hp
      cases hpin with
      | head _ =>
        have ⟨_, hcn⟩ := poll_chain_split_after (pre := []) (a := place.at.val) hv.wait_chain
        obtain ⟨suf2, hsuf, _⟩ := poll_chain_cons_of_lt hcn hlt
        exact ⟨place.at.val :: waiting', free, [] ++ place.at.val :: suf2, hv,
          by rw [hsuf]; exact Queue.PlaceIn.after (pre := []) (suf := suf2) (place := ⟨place.at, nxt⟩) hat rfl⟩
      | @after pre suf _ _ _ =>
        have hrew : pre ++ place.before.val :: place.at.val :: suf =
            (pre ++ [place.before.val]) ++ place.at.val :: suf := by simp [List.append_assoc]
        have ⟨_, hcn⟩ := poll_chain_split_after (hrew ▸ hv.wait_chain)
        obtain ⟨suf2, hsuf, _⟩ := poll_chain_cons_of_lt hcn hlt
        exact ⟨pre ++ place.before.val :: place.at.val :: suf, free,
          (pre ++ [place.before.val]) ++ place.at.val :: suf2, hv,
          by rw [hrew, hsuf]; exact Queue.PlaceIn.after (pre := pre ++ [place.before.val]) (suf := suf2) (place := ⟨place.at, nxt⟩) hat rfl⟩
    · simp only [hlt, ↓reduceIte] at hp; cases hp
  drop_for s place end_ hs hvp := by
    obtain ⟨waiting, free, hv, hfit⟩ := hs.reach.base.queue_valid
    obtain ⟨w2, f2, waiting', hv2, hpin2⟩ := hvp
    have hat_mem2 := poll_placeIn_at_mem hpin2
    have hat_lt := Queue.chain_lt hv2.wait_chain _ hat_mem2
    have hslot := Queue.slot_spec hSlots s.queue place.at hat_lt
    set sl := (slotsIn s.queue.slots)[place.at.val]'hat_lt
    obtain ⟨t0, ht0_eq, hs0⟩ : ∃ t0,
        (if sl.held.is_made then ok s.table
         else table.Table.count portRoom routeRoom s.table sl.origin end_) = ok t0 ∧
        PollInv portsIn slotsIn slots numPorts routes { s with table := t0 } := by
      cases sl.held.is_made with
      | true => exact ⟨s.table, by simp, hs⟩
      | false =>
        obtain ⟨t0, hc, hs0⟩ := table_count_poll_ok portRoom routeRoom portsIn slotsIn slots hPorts sl.origin end_ hs
        exact ⟨t0, by simp [hc], hs0⟩
    obtain ⟨t1, hgoes, hs1⟩ := table_one_goes_poll_ok portRoom routeRoom portsIn slotsIn slots hPorts sl.origin hs0
    obtain ⟨out, q1, q2, hrem, hgb, hlen2, hv_after⟩ :=
      Queue.valid_remove_give_back hSlots s.queue s.read_by_net hv2 place waiting' hpin2
    obtain ⟨outR, q1R, hremR, houtR, _, hah1R, _, hlt_bef, hge_bef⟩ :=
      Queue.remove_spec hSlots s.queue place hat_lt
    obtain ⟨hout_eq, hq1_eq⟩ := Library.ok_pair_inj (hrem.symm.trans hremR)
    have hlen1 : (slotsIn q1.slots).length = (slotsIn s.queue.slots).length := by
      rw [hq1_eq]
      by_cases hb : place.before.val < (slotsIn s.queue.slots).length
      · rw [(hlt_bef hb).2, List.length_set]
      · rw [(hge_bef (by omega)).2]
    obtain ⟨q2G, hgbG, hslots2G, hfirst2G, _, _, hah2G⟩ :=
      Queue.give_back_spec hSlots q1 place.at (by omega)
    have hq2_eq : q2 = q2G := Library.ok_inj (hgb.symm.trans hgbG)
    have hdrop : router.Router.drop_for portRoom routeRoom slotRoom rule (recording driver)
        s place end_ = ok (out, { s with table := t1, queue := q2 }) := by
      unfold router.Router.drop_for; rw [hslot, Std.bind_ok, ht0_eq, Std.bind_ok]
      exact Effect.Router.drop_packet_ok portRoom routeRoom slotRoom rule (recording driver)
        { s with table := t0 } place hslot hgoes hrem hgb
    have hsub := poll_placeIn_sub hpin2
    have hfit2 : LiveSlotsFit slotsIn q2 s.is_lent s.read_by_net waiting' := by
      have hfit0 : LiveSlotsFit slotsIn s.queue s.is_lent s.read_by_net w2 :=
        poll_chain_det hv2.wait_chain hv.wait_chain ▸ hfit
      have hfit1 : LiveSlotsFit slotsIn q1 s.is_lent s.read_by_net waiting' := by
        rw [hq1_eq]
        by_cases hb : place.before.val < (slotsIn s.queue.slots).length
        · exact RouterInv.liveSlotsFit_set_same_len hb hfit0 (hlt_bef hb).2 hah1R rfl hsub
        · have hsl := (hge_bef (by omega)).2
          exact
            { waiting_fit := fun i hi hl => by simpa only [hsl] using hfit0.waiting_fit i (hsub i hi) (by rwa [hsl] at hl)
              read_fit := fun r hr hl => by simpa only [hsl] using hfit0.read_fit r hr (by rwa [hsl] at hl)
              lent_fit := fun hlt hl => by simpa only [hah1R, hsl] using hfit0.lent_fit hlt (by rw [hah1R, hsl] at hl; exact hl) }
      refine RouterInv.liveSlotsFit_set_outside hfit1
        (by rw [hq2_eq]; exact hslots2G) (by rw [hq2_eq]; exact hah2G)
        (fun hm => hv_after.disjoint_wf _ hm (List.mem_cons_self ..))
        (fun r hr heq => hv2.read_not_wait r hr (by rw [heq]; exact hat_mem2))
        (fun _ heq => hv2.at_hand_not_wait (by rw [hq1_eq, hah1R] at heq; rw [heq]; exact hat_mem2))
    have hwval2 : ∀ w3 f3, Queue.Valid slotsIn q2 s.read_by_net w3 f3 →
        ∀ i ∈ w3, ∀ (hi : i < (slotsIn q2.slots).length), WaitingSlotValid ((slotsIn q2.slots)[i]'hi) := by
      intro w3 f3 hv3 i hi hlt
      have hw3eq : w3 = waiting' := poll_chain_det hv3.wait_chain hv_after.wait_chain
      subst hw3eq
      have hne_at : place.at.val ≠ i := fun eq => hv_after.disjoint_wf i hi (eq ▸ List.mem_cons_self ..)
      have hget2 : (slotsIn q2.slots)[i]'hlt = (slotsIn q1.slots)[i]'(by omega) := by
        simp only [hq2_eq, hslots2G]; exact List.getElem_set_ne hne_at (by simpa only [hq2_eq, hslots2G] using hlt)
      rw [hget2]
      have horig := hs.reach.waiting_valid w2 f2 hv2 i (hsub i hi) (by omega)
      by_cases hb : place.before.val < (slotsIn s.queue.slots).length
      · have hsl1 := hq1_eq.symm ▸ (hlt_bef hb).2
        by_cases heq : place.before.val = i
        · subst i
          have hget1 : (slotsIn q1.slots)[place.before.val]'(by omega) =
              { (slotsIn s.queue.slots)[place.before.val]'hb with
                next := ((slotsIn s.queue.slots)[place.at.val]'hat_lt).next } := by
            simp only [hsl1]; exact List.getElem_set_self (by rw [List.length_set]; exact hb)
          rw [hget1]
          exact ⟨horig.len_pos, horig.len_le_max, horig.v4_valid, horig.v4_hop_v4, horig.non4_sent⟩
        · have hget1 : (slotsIn q1.slots)[i]'(by omega) = (slotsIn s.queue.slots)[i]'(by omega) := by
            simp only [hsl1]; exact List.getElem_set_ne heq (by simpa only [hsl1] using (by omega : i < (slotsIn q1.slots).length))
          rw [hget1]; exact horig
      · have hsl1 := hq1_eq.symm ▸ (hge_bef (by omega)).2
        simpa only [hsl1] using horig
    have hsAfter : PollInv portsIn slotsIn slots numPorts routes { s with table := t1, queue := q2 } :=
      { reach :=
        { base :=
          { slots_len := hlen2.trans hs.reach.base.slots_len
            ports_inv := hs1.reach.base.ports_inv
            queue_valid := ⟨waiting', place.at.val :: f2, hv_after, hfit2⟩ }
          waiting_valid := hwval2
          link_now_le := hs1.reach.link_now_le
          host_limit_le := hs1.reach.host_limit_le
          port_limit_le := hs1.reach.port_limit_le
          extra_link := hs1.reach.extra_link }
        ports_len := hs1.ports_len
        routes_eq := hs1.routes_eq }
    refine ⟨out, { s with table := t1, queue := q2 }, hdrop, hsAfter, fun p hp => ?_⟩
    rw [hout_eq, houtR] at hp
    set nxt := ((slotsIn s.queue.slots)[place.at.val]'hat_lt).next
    by_cases hlt : nxt.val < (slotsIn s.queue.slots).length
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at hp; subst hp
      have hlt2 : nxt.val < (slotsIn q2.slots).length := by omega
      cases hpin2 with
      | head hbef =>
        have hfirst2 : q2.first = nxt := by rw [hq2_eq, hfirst2G, hq1_eq, (hge_bef hbef).1]
        obtain ⟨suf2, hsuf, _⟩ := poll_chain_cons_of_lt (hfirst2 ▸ hv_after.wait_chain) hlt2
        refine ⟨waiting', place.at.val :: f2, suf2, hv_after, ?_⟩
        dsimp only; rw [hsuf]
        exact Queue.PlaceIn.head (place := ⟨place.before, nxt⟩) (suf := suf2)
          (by show (slotsIn q2.slots).length ≤ place.before.val; omega)
      | @after pre suf _ hbef _ =>
        have hbef1 : place.before.val < (slotsIn q1.slots).length := by omega
        have hbef2 : place.before.val < (slotsIn q2.slots).length := by omega
        have hne : place.at.val ≠ place.before.val := fun eq =>
          hv_after.disjoint_wf place.before.val (by simp) (eq ▸ List.mem_cons_self ..)
        have hlink1 : ((slotsIn q1.slots)[place.before.val]'hbef1).next = nxt := by
          have hsl1 := hq1_eq.symm ▸ (hlt_bef hbef).2
          have hget : (slotsIn q1.slots)[place.before.val]'hbef1 =
              { (slotsIn s.queue.slots)[place.before.val] with next := nxt } := by
            simp only [hsl1]; exact List.getElem_set_self (by rw [List.length_set]; exact hbef)
          rw [hget]
        have hlink2 : ((slotsIn q2.slots)[place.before.val]'hbef2).next = nxt := by
          have hsl2 := hq2_eq.symm ▸ hslots2G
          have hget : (slotsIn q2.slots)[place.before.val]'hbef2 =
              (slotsIn q1.slots)[place.before.val]'hbef1 := by
            simp only [hsl2]; exact List.getElem_set_ne hne (by simpa only [hsl2] using hbef2)
          rw [hget, hlink1]
        have ⟨_, hcn⟩ := poll_chain_split_after hv_after.wait_chain
        rw [hlink2] at hcn
        obtain ⟨suf2, hsuf, _⟩ := poll_chain_cons_of_lt hcn hlt2
        refine ⟨pre ++ place.before.val :: suf, place.at.val :: f2,
          pre ++ place.before.val :: suf2, hv_after, ?_⟩
        dsimp only; rw [hsuf]
        exact Queue.PlaceIn.after (pre := pre) (suf := suf2) (place := ⟨place.before, nxt⟩) hbef2 hlink2
    · simp only [hlt, ↓reduceIte] at hp; cases hp

theorem drop_changed_poll_ok {numPorts : Nat} {routes : Routes}
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    {s : router.Router Ports Routes Slots R}
    (hs : PollInv portsIn slotsIn slots numPorts routes s) :
    ∃ after, router.Router.drop_changed portRoom routeRoom slotRoom rule (recording driver) s = ok after ∧
      PollInv portsIn slotsIn slots numPorts routes after := by
  obtain ⟨_, _, _, _, hlen0⟩ := Room.all_spec hSlots slots
  exact Effect.Router.drop_changed_ok portRoom routeRoom slotRoom rule (recording driver)
    (pollQueueStepContract driver portRoom routeRoom slotRoom portsIn slotsIn slots rule hPorts hSlots hlen0)
    (fun s' sl _ => Table.still_finds_ok portRoom routeRoom s'.table sl.origin sl.held
      (table_way_poll_ok portRoom routeRoom portsIn routesIn hPorts hRoutes s'.table sl.origin sl.held.is_made sl.held.stop)
      Effect.Kinds.same_ok)
    s hs

theorem advance_poll_ok {numPorts : Nat} {routes : Routes}
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    {s : router.Router Ports Routes Slots R} (now : Instant)
    (hs : PollInv portsIn slotsIn slots numPorts routes s) :
    ∃ after, router.Router.advance portRoom routeRoom slotRoom rule (recording driver) s now = ok after ∧
      PollInv portsIn slotsIn slots numPorts routes after := by
  unfold router.Router.advance
  have hadv := Table.advance_spec portRoom routeRoom s.table now
  obtain ⟨_, _, _, _, _, _, _, _, hnowLe⟩ := Table.advance_frame portRoom routeRoom s.table now hadv
  rw [hadv, Std.bind_ok]
  set nextNow := if now.micros > s.table.now.micros then now else s.table.now
  have hmid : PollInv portsIn slotsIn slots numPorts routes
      { s with table := { s.table with now := nextNow } } :=
    { reach :=
      { base :=
        { slots_len := hs.reach.base.slots_len
          ports_inv := hs.reach.base.ports_inv
          queue_valid := hs.reach.base.queue_valid }
        waiting_valid := hs.reach.waiting_valid
        link_now_le := fun p hp u hu => Nat.le_trans (hs.reach.link_now_le p hp u hu) hnowLe
        host_limit_le := hs.reach.host_limit_le
        port_limit_le := hs.reach.port_limit_le
        extra_link := hs.reach.extra_link }
      ports_len := hs.ports_len
      routes_eq := hs.routes_eq }
  by_cases hexp : s.table.expiry < nextNow.micros
  · obtain ⟨first, hfe⟩ := Table.find_expiry_spec portRoom hRoutes { s.table with now := nextNow }
    have hmid2 : PollInv portsIn slotsIn slots numPorts routes
        { s with table := { s.table with now := nextNow, expiry := first } } :=
      { reach :=
        { base :=
          { slots_len := hmid.reach.base.slots_len
            ports_inv := hmid.reach.base.ports_inv
            queue_valid := hmid.reach.base.queue_valid }
          waiting_valid := hmid.reach.waiting_valid
          link_now_le := hmid.reach.link_now_le
          host_limit_le := hmid.reach.host_limit_le
          port_limit_le := hmid.reach.port_limit_le
          extra_link := hmid.reach.extra_link }
        ports_len := hmid.ports_len
        routes_eq := hmid.routes_eq }
    obtain ⟨after, hdc, hafter⟩ := drop_changed_poll_ok driver portRoom routeRoom slotRoom portsIn
      routesIn slotsIn slots rule hPorts hRoutes hSlots hmid2
    exact ⟨after, by simp [hexp, hfe, hdc], hafter⟩
  · exact ⟨_, by simp [hexp], hmid⟩

theorem free_read_poll_ok {numPorts : Nat} {routes : Routes}
    (hSlots : Keeps slotRoom slotsIn)
    {s : router.Router Ports Routes Slots R}
    (hs : PollInv portsIn slotsIn slots numPorts routes s) :
    ∃ after, router.Router.free_read portRoom routeRoom slotRoom rule (recording driver) s = ok after ∧
      PollInv portsIn slotsIn slots numPorts routes after := by
  obtain ⟨waiting, free, hv, hfit⟩ := hs.reach.base.queue_valid
  cases hread : s.read_by_net with
  | none =>
    obtain ⟨q1, hfr, hnone, _⟩ := Effect.Router.free_read_ok portRoom routeRoom slotRoom rule
      (recording driver) s (fun _ hc => by rw [hread] at hc; cases hc)
    rw [hnone hread] at hfr
    have heq : ({ s with queue := s.queue, read_by_net := none } : router.Router Ports Routes Slots R) = s := by
      cases s; simp only [router.Router.mk.injEq, true_and] at hread ⊢; exact hread.symm
    exact ⟨s, by rwa [heq] at hfr, hs⟩
  | some r =>
    have hv' : Queue.Valid slotsIn s.queue (some r) waiting free := hread ▸ hv
    have hfit' : LiveSlotsFit slotsIn s.queue s.is_lent (some r) waiting := hread ▸ hfit
    obtain ⟨q', hgb, hlen', hv_after⟩ := Queue.valid_free_read hSlots s.queue r hv'
    obtain ⟨q1, hgb1, hslots1, _, _, _, hah1⟩ := Queue.give_back_spec hSlots s.queue r (hv'.read_lt r rfl)
    have hq1 : q' = q1 := Library.ok_inj (hgb.symm.trans hgb1)
    obtain ⟨q2, hfr, _, hsome⟩ := Effect.Router.free_read_ok portRoom routeRoom slotRoom rule
      (recording driver) s (fun at_ hc => by rw [hread] at hc; obtain rfl := Option.some.inj hc; exact ⟨q', hgb⟩)
    have hq2 : q2 = q' := Library.ok_inj ((hsome r hread).symm.trans hgb)
    refine ⟨{ s with queue := q', read_by_net := none }, by rwa [hq2] at hfr,
      { reach :=
        { base :=
          { slots_len := hlen'.trans hs.reach.base.slots_len
            ports_inv := hs.reach.base.ports_inv
            queue_valid := ⟨waiting, r.val :: free, hv_after,
              RouterInv.liveSlotsFit_give_back_read hv' hfit'
                (by rw [hq1]; exact hslots1) (by rw [hq1]; exact hah1)⟩ }
          waiting_valid := fun w2 f2 hv2 i hi hlt => by
            dsimp only at hlt
            have hw2eq : w2 = waiting := poll_chain_det hv2.wait_chain hv_after.wait_chain
            subst w2
            have hne : r.val ≠ i := fun eq => hv'.read_not_wait r rfl (eq ▸ hi)
            have hget : (slotsIn q'.slots)[i]'hlt = (slotsIn s.queue.slots)[i]'(by omega) := by
              simp only [hq1, hslots1]; exact List.getElem_set_ne hne (by simpa only [hq1, hslots1] using hlt)
            rw [hget]; exact hs.reach.waiting_valid waiting free hv i hi (by omega)
          link_now_le := hs.reach.link_now_le
          host_limit_le := hs.reach.host_limit_le
          port_limit_le := hs.reach.port_limit_le
          extra_link := hs.reach.extra_link }
        ports_len := hs.ports_len
        routes_eq := hs.routes_eq }⟩

end PollQueue

end RouterProofs.Top
