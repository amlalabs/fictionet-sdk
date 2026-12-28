import RouterProofs.Top.BridgePollInvBase

/-! # Table and queue-step `PollInv` adapters for `Router::poll` and `Device::send`

Proves `PollInv` preservation helpers for port/slot updates, total and
`PollInv`-preserving `Table` adapters (`way`, `is_for_many`, `stop`, `find`,
`settle`, `better_hop`, `may_tell`, `report`, `write_options`, `count`,
`one_waits`, `one_goes`), and the `PollInv` `QueueStepContract` together with
`drop_changed`, `advance`, and `free_read`. -/

open Aeneas Aeneas.Std Result Counted fictionet_router fictionet_router.interface RouterAccept

open RouterProofs.Effect.Places (placesMem)

open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Top

private theorem usize_max_ge_316 : 316 ≤ Usize.max := by scalar_tac

section PollTable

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

/-! ## 1. `PollInv` frame helpers -/

theorem poll_chain_det {slotsL : List (memory.Slot MTU)} {head : Usize}
    {xs ys : List Nat} (h1 : Queue.Chain slotsL head xs) (h2 : Queue.Chain slotsL head ys) :
    xs = ys := by
  induction h1 generalizing ys with
  | nil _ => cases h2 with | nil _ => rfl | cons _ _ => omega
  | cons _ _ ih => cases h2 with | nil _ => omega | cons _ t2 => exact congrArg _ (ih t2)

theorem poll_chain_split_after :
    ∀ {slotsL : List (memory.Slot MTU)} {head : Usize} {pre suf : List Nat} {a : Nat},
      Queue.Chain slotsL head (pre ++ a :: suf) →
      ∃ ha : a < slotsL.length, Queue.Chain slotsL (slotsL[a]'ha).next suf
  | _, _, [], _, _, hc => by
    simp only [List.nil_append] at hc
    generalize hxs : _ :: _ = xs at hc
    cases hc with
    | nil _ => cases hxs
    | cons lt tail => obtain ⟨rfl, rfl⟩ := List.cons.inj hxs; exact ⟨lt, tail⟩
  | _, _, _ :: _, _, _, hc => by
    simp only [List.cons_append] at hc
    generalize hxs : _ :: _ = xs at hc
    cases hc with
    | nil _ => cases hxs
    | cons _ tail => obtain ⟨_, rfl⟩ := List.cons.inj hxs; exact poll_chain_split_after tail

theorem poll_chain_cons_of_lt {slotsL : List (memory.Slot MTU)}
    {head : Usize} {xs : List Nat}
    (hc : Queue.Chain slotsL head xs) (hlt : head.val < slotsL.length) :
    ∃ suf, xs = head.val :: suf ∧ Queue.Chain slotsL (slotsL[head.val]'hlt).next suf := by
  cases hc with | nil _ => omega | cons _ tail => exact ⟨_, rfl, tail⟩

theorem poll_placeIn_sub {xs ys : List Nat} {sl : List (memory.Slot MTU)} {place : queue.Place}
    (h : Queue.PlaceIn sl xs place ys) : ∀ i ∈ ys, i ∈ xs := by
  cases h with
  | head _ => intro i hi; exact List.mem_cons_of_mem _ hi
  | after _ _ =>
    intro i hi; simp only [List.mem_append, List.mem_cons] at hi ⊢
    rcases hi with hp | rfl | hs
    · exact Or.inl hp
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr hs))

theorem poll_placeIn_at_mem {xs ys : List Nat} {sl : List (memory.Slot MTU)} {place : queue.Place}
    (h : Queue.PlaceIn sl xs place ys) : place.at.val ∈ xs := by
  cases h with | head _ => exact List.mem_cons_self .. | after _ _ => simp

theorem pollInv_with_ports_only_meta {numPorts : Nat} {routes : Routes}
    {s : router.Router Ports Routes Slots R} {t' : table.Table Ports Routes}
    (hs : PollInv portsIn slotsIn slots numPorts routes s)
    (hmeta : Table.PortsOnlyMeta (portsIn s.table.ports) (portsIn t'.ports))
    (hroutes : t'.routes = s.table.routes)
    (hnow : t'.now = s.table.now)
    (hhostLim : t'.limit.tokens.val ≤ 10)
    (hportLim : ∀ p ∈ portsIn t'.ports, ∀ used, p.used = some used → used.limit.tokens.val ≤ 10) :
    PollInv portsIn slotsIn slots numPorts routes { s with table := t' } := by
  have hmem : ∀ p2 ∈ portsIn t'.ports, ∀ u2, p2.used = some u2 →
      ∃ p1 ∈ portsIn s.table.ports, ∃ u1, p1.used = some u1 ∧ Table.UsedOnlyMeta u1 u2 := by
    intro p2 hp2 u2 hu2
    obtain ⟨j, hj2⟩ := List.mem_iff_getElem?.mp hp2
    have hspec := hmeta.2 j
    rw [hj2] at hspec
    cases hj1 : (portsIn s.table.ports)[j]? with
    | none => rw [hj1] at hspec; cases hspec
    | some p1 =>
      rw [hj1] at hspec; dsimp only at hspec
      cases hu1 : p1.used with
      | none => rw [hu1, hu2] at hspec; dsimp only at hspec; cases hspec
      | some u1 =>
        rw [hu1, hu2] at hspec; dsimp only at hspec
        exact ⟨p1, List.mem_of_getElem? hj1, u1, hu1, hspec⟩
  refine
    { reach :=
      { base :=
        { slots_len := hs.reach.base.slots_len
          ports_inv := fun p2 hp2 u2 hu2 => by
            obtain ⟨p1, hp1, u1, hu1, hm⟩ := hmem p2 hp2 u2 hu2
            have hi1 := hs.reach.base.ports_inv p1 hp1 u1 hu1
            exact ⟨hm.2.2.1 ▸ hi1.1, hm.2.1 ▸ hi1.2⟩
          queue_valid := hs.reach.base.queue_valid }
        waiting_valid := hs.reach.waiting_valid
        link_now_le := fun p2 hp2 u2 hu2 => by
          obtain ⟨p1, hp1, u1, hu1, hm⟩ := hmem p2 hp2 u2 hu2
          rw [hm.2.1, hnow]
          exact hs.reach.link_now_le p1 hp1 u1 hu1
        host_limit_le := hhostLim
        port_limit_le := hportLim
        extra_link := fun p2 hp2 u2 hu2 => by
          obtain ⟨p1, hp1, u1, hu1, hm⟩ := hmem p2 hp2 u2 hu2
          exact hm.2.1 ▸ hs.reach.extra_link p1 hp1 u1 hu1 }
      ports_len := hmeta.1.trans hs.ports_len
      routes_eq := hroutes.trans hs.routes_eq }

theorem pollInv_with_port_mut {numPorts : Nat} {routes : Routes}
    {s : router.Router Ports Routes Slots R} {port : Usize}
    {ports' : Ports}
    (hs : PollInv portsIn slotsIn slots numPorts routes s)
    (hlen : (portsIn ports').length = (portsIn s.table.ports).length)
    (hother : ∀ j, j ≠ port.val → (portsIn ports')[j]? = (portsIn s.table.ports)[j]?)
    (hat : ∀ p, (portsIn ports')[port.val]? = some p →
      PortInv MTU p ∧
      (∀ u, p.used = some u → u.link.now.val ≤ s.table.now.micros.val.toNat / 1000) ∧
      (∀ u, p.used = some u → u.limit.tokens.val ≤ 10) ∧
      (∀ u, p.used = some u → ExtraSettleInv u.link)) :
    PollInv portsIn slotsIn slots numPorts routes
      { s with table := { s.table with ports := ports' } } := by
  have hcheck : ∀ p ∈ portsIn ports',
      PortInv MTU p ∧
      (∀ u, p.used = some u → u.link.now.val ≤ s.table.now.micros.val.toNat / 1000) ∧
      (∀ u, p.used = some u → u.limit.tokens.val ≤ 10) ∧
      (∀ u, p.used = some u → ExtraSettleInv u.link) := by
    intro p hp
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hp
    by_cases heq : j = port.val
    · subst heq; exact hat p hj
    · rw [hother j heq] at hj
      have hmem := List.mem_of_getElem? hj
      exact ⟨hs.reach.base.ports_inv p hmem, hs.reach.link_now_le p hmem,
        hs.reach.port_limit_le p hmem, hs.reach.extra_link p hmem⟩
  exact
    { reach :=
      { base :=
        { slots_len := hs.reach.base.slots_len
          ports_inv := fun p hp => (hcheck p hp).1
          queue_valid := hs.reach.base.queue_valid }
        waiting_valid := hs.reach.waiting_valid
        link_now_le := fun p hp => (hcheck p hp).2.1
        host_limit_le := hs.reach.host_limit_le
        port_limit_le := fun p hp => (hcheck p hp).2.2.1
        extra_link := fun p hp => (hcheck p hp).2.2.2 }
      ports_len := hlen.trans hs.ports_len
      routes_eq := hs.routes_eq }

theorem pollInv_port_mut_update {numPorts : Nat} {routes : Routes}
    (hPorts : Keeps portRoom portsIn)
    {s : router.Router Ports Routes Slots R} (port : Usize)
    (hs : PollInv portsIn slotsIn slots numPorts routes s) :
    ∃ (o : Option (interface.Used (Recorded D)))
      (back : Option (interface.Used (Recorded D)) → table.Table Ports Routes),
      table.Table.port_mut portRoom routeRoom s.table port = ok (o, back) ∧
      (o = none → PollInv portsIn slotsIn slots numPorts routes { s with table := back none }) ∧
      (∀ u, o = some u →
        u.device_mtu.val ≤ MTU.val ∧ PlacesLinkInv u.link ∧ ExtraSettleInv u.link ∧
        u.link.now.val ≤ s.table.now.micros.val.toNat / 1000 ∧
        u.limit.tokens.val ≤ 10 ∧
        ∀ u' : interface.Used (Recorded D),
          u'.device_mtu.val ≤ MTU.val → PlacesLinkInv u'.link → ExtraSettleInv u'.link →
          u'.link.now.val ≤ s.table.now.micros.val.toNat / 1000 →
          u'.limit.tokens.val ≤ 10 →
          PollInv portsIn slotsIn slots numPorts routes { s with table := back (some u') }) := by
  obtain ⟨sl, all_back, o, at_back, _, _, _, ho, hpm, hback⟩ :=
    Table.port_mut_frame hPorts routeRoom s.table port (fun sl' => poll_at_mut_frame_ok sl' port)
  refine ⟨o, fun o' => { s.table with ports := all_back (at_back o') }, hpm, ?_, ?_⟩
  · intro hnone
    obtain ⟨_, hlen, hne, heq⟩ := hback none
    refine pollInv_with_port_mut portsIn slotsIn slots hs hlen hne fun p hp => ?_
    rw [heq] at hp
    cases horig : (portsIn s.table.ports)[port.val]? with
    | none => rw [horig] at hp; cases hp
    | some orig =>
      rw [horig, Option.map_some] at hp
      cases hu : orig.used with
      | none =>
        rw [hu] at hp; dsimp only at hp; obtain rfl := Option.some.inj hp
        refine ⟨portInv_none MTU, ?_, ?_, ?_⟩ <;> (intro _ h; cases h)
      | some u0 =>
        rw [horig, Option.bind_some, hu] at ho
        rw [hnone] at ho; cases ho
  · intro u hsome
    rw [hsome] at ho
    cases horig : (portsIn s.table.ports)[port.val]? with
    | none => rw [horig] at ho; cases ho
    | some orig =>
      rw [horig, Option.bind_some] at ho
      have hmem := List.mem_of_getElem? horig
      have hpi := hs.reach.base.ports_inv orig hmem u ho.symm
      have hex := hs.reach.extra_link orig hmem u ho.symm
      have hnl := hs.reach.link_now_le orig hmem u ho.symm
      have hll := hs.reach.port_limit_le orig hmem u ho.symm
      refine ⟨hpi.1, hpi.2, hex, hnl, hll, fun u' hmtu hlink hextra hnow hlim => ?_⟩
      obtain ⟨_, hlen, hne, heq⟩ := hback (some u')
      refine pollInv_with_port_mut portsIn slotsIn slots hs hlen hne fun p hp => ?_
      rw [heq, horig, Option.map_some, ho.symm] at hp
      obtain rfl := Option.some.inj hp
      refine ⟨fun u1 hu1 => by obtain rfl := Option.some.inj hu1; exact ⟨hmtu, hlink⟩,
        fun u1 hu1 => by obtain rfl := Option.some.inj hu1; exact hnow,
        fun u1 hu1 => by obtain rfl := Option.some.inj hu1; exact hlim,
        fun u1 hu1 => by obtain rfl := Option.some.inj hu1; exact hextra⟩

theorem pollInv_at_hand_mut {numPorts : Nat} {routes : Routes}
    (hSlots : Keeps slotRoom slotsIn)
    {s : router.Router Ports Routes Slots R}
    (hs : PollInv portsIn slotsIn slots numPorts routes s) :
    ∃ (sl : memory.Slot MTU) (back : memory.Slot MTU → queue.Queue Slots),
      queue.Queue.at_hand_mut slotRoom s.queue = ok (sl, back) ∧
      (s.is_lent = true → sl.len.val ≤ MTU.val) ∧
      ∀ v : memory.Slot MTU,
        (s.is_lent = true → v.len.val ≤ MTU.val) →
        slotsIn (back v).slots = (slotsIn s.queue.slots).set s.queue.at_hand.val v ∧
        (back v).at_hand = s.queue.at_hand ∧
        queue.Queue.impl.at_hand slotRoom (back v) = ok v ∧
        PollInv portsIn slotsIn slots numPorts routes { s with queue := back v } := by
  obtain ⟨waiting, free, hv, hfit⟩ := hs.reach.base.queue_valid
  obtain ⟨back, hmut, hval⟩ := Queue.valid_at_hand_mut hSlots s.queue s.read_by_net hv
  obtain ⟨back2, hmut2, hspec2⟩ := Queue.at_hand_mut_spec hSlots s.queue hv.at_hand_lt
  obtain ⟨_, hbeq⟩ := Library.ok_pair_inj (hmut.symm.trans hmut2)
  refine ⟨(slotsIn s.queue.slots)[s.queue.at_hand.val]'hv.at_hand_lt, back, hmut,
    fun hl => hfit.lent_fit hl hv.at_hand_lt, fun v hvlen => ?_⟩
  obtain ⟨hslots, hv'⟩ := hval v
  have hspec := hbeq ▸ hspec2 v
  have hlen : (slotsIn (back v).slots).length = (slotsIn s.queue.slots).length := by
    rw [hslots, List.length_set]
  have hat_lt' : (back v).at_hand.val < (slotsIn (back v).slots).length := by
    rw [hspec.2.2.2.2, hlen]; exact hv.at_hand_lt
  have hathand_ok : queue.Queue.impl.at_hand slotRoom (back v) = ok v := by
    rw [Queue.at_hand_spec hSlots (back v) hat_lt']
    congr 1
    simp only [hspec.2.2.2.2, hslots]
    exact List.getElem_set_self (by rw [List.length_set]; exact hv.at_hand_lt)
  have hfit' : LiveSlotsFit slotsIn (back v) s.is_lent s.read_by_net waiting := by
    refine
      { waiting_fit := fun i hi hlt => ?_
        read_fit := fun r hr hlt => ?_
        lent_fit := fun hl hlt => ?_ }
    · have hne : s.queue.at_hand.val ≠ i := fun eq => hv.at_hand_not_wait (eq ▸ hi)
      have hget : (slotsIn (back v).slots)[i]'hlt = (slotsIn s.queue.slots)[i]'(by omega) := by
        simp only [hslots]; exact List.getElem_set_ne hne (by simpa only [hslots] using hlt)
      rw [hget]; exact hfit.waiting_fit i hi (by omega)
    · have hne : s.queue.at_hand.val ≠ r.val := (hv.read_ne_at_hand r hr).symm
      have hget : (slotsIn (back v).slots)[r.val]'hlt = (slotsIn s.queue.slots)[r.val]'(by omega) := by
        simp only [hslots]; exact List.getElem_set_ne hne (by simpa only [hslots] using hlt)
      rw [hget]; exact hfit.read_fit r hr (by omega)
    · have hget : (slotsIn (back v).slots)[(back v).at_hand.val]'hlt = v := by
        simp only [hspec.2.2.2.2, hslots]
        exact List.getElem_set_self (by rw [List.length_set]; exact hv.at_hand_lt)
      rw [hget]; exact hvlen hl
  refine ⟨hslots, hspec.2.2.2.2, hathand_ok,
    { reach :=
      { base :=
        { slots_len := hlen.trans hs.reach.base.slots_len
          ports_inv := hs.reach.base.ports_inv
          queue_valid := ⟨waiting, free, hv', hfit'⟩ }
        waiting_valid := fun w2 f2 hv2 i hi hlt => by
          dsimp only at hlt
          have hw_eq : w2 = waiting := poll_chain_det hv2.wait_chain hv'.wait_chain
          subst w2
          have hne : s.queue.at_hand.val ≠ i := fun eq => hv.at_hand_not_wait (eq ▸ hi)
          have hget : (slotsIn (back v).slots)[i]'hlt = (slotsIn s.queue.slots)[i]'(by omega) := by
            simp only [hslots]; exact List.getElem_set_ne hne (by simpa only [hslots] using hlt)
          rw [hget]; exact hs.reach.waiting_valid waiting free hv i hi (by omega)
        link_now_le := hs.reach.link_now_le
        host_limit_le := hs.reach.host_limit_le
        port_limit_le := hs.reach.port_limit_le
        extra_link := hs.reach.extra_link }
      ports_len := hs.ports_len
      routes_eq := hs.routes_eq }⟩

/-! ## 2. `PollInv`-preserving Table totality adapters -/

theorem table_way_poll_ok (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn)
    (t : table.Table Ports Routes) (from_ : rules.Origin) (isMade : Bool)
    (to_ : fictionet_core.addresses.Address) :
    ∃ w, table.Table.way portRoom routeRoom t from_ isMade to_ = ok w :=
  Table.way_ok hPorts hRoutes t from_ isMade to_
    Effect.Kinds.is_link_local_ok Effect.Kinds.is_v4_ok Effect.Kinds.is_group_ok
    Effect.Kinds.is_group_of_link_ok Effect.Kinds.is_unicast_ok
    (fun s f a => Effect.Interface.owns_ok Effect.Interface.kindsTotal s f a)
    (fun p r => Table.leads_ok hPorts routeRoom t p r to_
      Effect.Kinds.same_family_ok (fun s q => ⟨_, Effect.Interface.at_ok s q⟩))
    (fun s p => Effect.Interface.broadcasts_ok Effect.Interface.kindsTotal s p to_)
    (fun s p => Effect.Interface.network_of_ok Effect.Interface.kindsTotal s p to_)

theorem table_is_for_many_poll_ok (hPorts : Keeps portRoom portsIn)
    (t : table.Table Ports Routes) (seen : header.Seen) :
    ∃ b, table.Table.is_for_many portRoom routeRoom t seen = ok b :=
  Table.is_for_many_ok hPorts routeRoom t seen
    (Effect.Kinds.is_group_ok seen.destination)
    (fun s p => Effect.Interface.broadcasts_ok Effect.Interface.kindsTotal s p seen.destination)

theorem table_stop_poll_ok (hPorts : Keeps portRoom portsIn)
    (t : table.Table Ports Routes) (from_ : rules.Origin) (seen : header.Seen)
    (hvalid : Effect.Header.ValidSeen seen) (hfault : seen.fault = none) :
    ∃ res, table.Table.stop portRoom routeRoom t from_ seen = ok res := by
  obtain ⟨ports, hall, _, _, _⟩ := Room.all_spec hPorts t.ports
  unfold table.Table.stop
  rw [hall, Std.bind_ok]
  cases hp : seen.is_plain with
  | true => exact ⟨.Ok { address := seen.destination, is_strict := false, is_followed := false }, by simp [Table.stop_at_eq]⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rcases hvalid with ⟨a, b, _, _, h20, _, hihl20, hihl_le, _, hopts⟩ | ⟨_, _, _, _, _, _, hpl, _⟩
    · obtain ⟨hdr, hhdr, hhdrLen, hhdr60, _⟩ :=
        Library.ok_of_spec (Effect.Header.header4_spec seen.octets (by omega) hihl_le)
      have hok : Effect.Options.OptionsOk hdr := hopts hfault hdr hhdr
      have hfit : hdr.length + 256 ≤ Usize.max := by
        have hmax : 316 ≤ Usize.max := usize_max_ge_316
        omega
      obtain ⟨hasR, hhas⟩ := Effect.Options.has_route_total hdr hfit
      rw [hhdr, Std.bind_ok, hhas, Std.bind_ok]
      cases hasR with
      | false => exact ⟨.Ok { address := seen.destination, is_strict := false, is_followed := false }, by simp [Table.stop_at_eq]⟩
      | true =>
        simp only [↓reduceIte]
        obtain ⟨isS, hstr⟩ := Effect.Options.is_strict_total hdr hfit
        obtain ⟨owns, howns⟩ := Effect.Interface.owns_ok Effect.Interface.kindsTotal ports from_ seen.destination
        rw [hstr, Std.bind_ok, howns, Std.bind_ok]
        cases owns with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases isS with
          | true => exact ⟨.Err (.Tell .Unrouted .OffRoute), rfl⟩
          | false => exact ⟨.Ok { address := seen.destination, is_strict := false, is_followed := false }, by simp [Table.stop_at_eq]⟩
        | true =>
          simp only [↓reduceIte]
          have hns : ∃ addr, table.next_stop ports from_ seen.octets = ok addr := by
            unfold table.next_stop
            rw [hhdr, Std.bind_ok]
            have h60 : (60#usize).val = 60 := by decide
            have hcopy_to : ∀ (c : Array U8 60#usize),
                ∃ sub bk, core.array.Array.index_mut (core.ops.index.IndexMutSlice
                  (core.slice.index.SliceIndexRangeToUsizeSlice U8)) c { «end» := Slice.len hdr } = ok (sub, bk) ∧
                sub.length = hdr.length ∧ sub.val = c.val.take hdr.length ∧
                ∀ sub' : Slice U8, sub'.length = hdr.length → (bk sub').val.take hdr.length = sub'.val := by
              intro c
              have hl : (Slice.len hdr).val ≤ c.to_slice.length := by
                simp only [Slice.length, Array.val_to_slice, Slice.len_val, c.property, h60]
                simpa only [Slice.length] using hhdr60
              simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
                core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
                hl, ↓reduceIte, bind_tc_ok]
              refine ⟨_, _, rfl, ?_, ?_, fun sub' hs' => ?_⟩
              · simp only [Slice.length, Slice.from_val, Array.val_to_slice, List.slice,
                  List.drop_zero, Nat.sub_zero, Slice.len_val, List.length_take, c.property, h60]
                exact Nat.min_eq_left (by simpa only [Slice.length] using hhdr60)
              · simp only [Slice.from_val, Array.val_to_slice, List.slice, List.drop_zero,
                  Nat.sub_zero, Slice.len_val]
              · rw [Array.from_slice_val]
                · simp only [Slice.from_val, Array.val_to_slice, List.setSlice!, List.take_zero, List.nil_append,
                    Nat.sub_zero, Nat.zero_add, c.property, h60]
                  have hmin : min sub'.val.length 60 = hdr.length := by
                    have : sub'.val.length = hdr.length := hs'; omega
                  rw [hmin, List.take_append_of_le_length (by rw [List.length_take]; omega),
                    List.take_take, Nat.min_self, List.take_of_length_le (by have : sub'.val.length = hdr.length := hs'; omega)]
                · simp only [Slice.from_val, Array.val_to_slice, List.setSlice!, List.take_zero, List.nil_append,
                    List.length_append, List.length_take, List.length_drop, Nat.sub_zero, Nat.zero_add, c.property, h60]
                  have : sub'.val.length = hdr.length := hs'; omega
            obtain ⟨s0, bk0, hm0, hs0l, _, hbk0⟩ := hcopy_to (Array.repeat 60#usize 0#u8)
            obtain ⟨s1, hcp, hcpv⟩ := Library.ok_of_spec
              (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s0 hdr hs0l)
            have hs1l : s1.length = hdr.length := congrArg Slice.length hcpv
            obtain ⟨s2, bk1, hm1, hs2l, hs2v, _⟩ := hcopy_to (bk0 s1)
            have hs2eq : s2 = hdr := slice_eq (by rw [hs2v, hbk0 s1 hs1l, hcpv])
            obtain ⟨s3, hfol, _⟩ := Library.ok_of_spec
              (Effect.Options.follow_route_spec (fun s f x => Effect.Interface.owns_ok Effect.Interface.kindsTotal s f x)
                s2 ports from_ (Array.repeat 4#usize 0#u8) (hs2eq ▸ Effect.Options.optionsOk_to_sourceRoutesOk hdr hok))
            obtain ⟨b16, hb16, _⟩ := Library.ok_of_spec (Array.index_usize_spec (bk1 s3) 16#usize (by scalar_tac))
            obtain ⟨b17, hb17, _⟩ := Library.ok_of_spec (Array.index_usize_spec (bk1 s3) 17#usize (by scalar_tac))
            obtain ⟨b18, hb18, _⟩ := Library.ok_of_spec (Array.index_usize_spec (bk1 s3) 18#usize (by scalar_tac))
            obtain ⟨b19, hb19, _⟩ := Library.ok_of_spec (Array.index_usize_spec (bk1 s3) 19#usize (by scalar_tac))
            refine ⟨fictionet_core.addresses.Address.V4 (Array.make 4#usize [b16, b17, b18, b19]), ?_⟩
            dsimp only
            rw [hm0, Std.bind_ok]; simp only [Std.uncurry_apply_pair]
            rw [hcp, Std.bind_ok, hm1, Std.bind_ok]; simp only [Std.uncurry_apply_pair]
            rw [hfol, Std.bind_ok, hb16, Std.bind_ok, hb17, Std.bind_ok, hb18, Std.bind_ok, hb19, Std.bind_ok]
          obtain ⟨addr, hnsEq⟩ := hns
          obtain ⟨eq, heq⟩ := Effect.Kinds.same_ok addr seen.destination
          exact ⟨.Ok { address := addr, is_strict := isS, is_followed := !eq }, by simp [hnsEq, heq]⟩
    · rw [hpl] at hp; cases hp

theorem table_find_poll_ok (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn)
    (t : table.Table Ports Routes) (from_ : rules.Origin) (isMade : Bool) (seen : header.Seen)
    (hvalid : Effect.Header.ValidSeen seen) :
    ∃ res, table.Table.find portRoom routeRoom t from_ isMade seen = ok res ∧
      ∀ found, res = .Ok found → seen.fault = none := by
  obtain ⟨res, hres⟩ := Table.find_ok hPorts routeRoom t from_ isMade seen
    (fun s a => Effect.Interface.owns_ok Effect.Interface.kindsTotal s from_ a)
    (fun hf _ => table_stop_poll_ok portRoom routeRoom portsIn hPorts t from_ seen hvalid hf)
    (fun a => table_way_poll_ok portRoom routeRoom portsIn routesIn hPorts hRoutes t from_ isMade a)
    Effect.Kinds.same_ok
  refine ⟨res, hres, fun found hfound => ?_⟩
  subst hfound
  cases hf : seen.fault with
  | none => rfl
  | some oct =>
    exfalso
    unfold table.Table.find at hres
    cases from_ with
    | Host => rw [hf] at hres; cases Library.ok_inj hres
    | Port p =>
      cases isMade with
      | true => simp only [↓reduceIte, hf] at hres; cases Library.ok_inj hres
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hres
        obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hres
        obtain ⟨owns, _, h2⟩ := Library.bind_ok_inv h1
        cases owns with
        | true => simp only [↓reduceIte] at h2; cases Library.ok_inj h2
        | false => simp only [Bool.false_eq_true, ↓reduceIte, hf] at h2; cases Library.ok_inj h2

theorem table_settle_poll_ok (hPorts : Keeps portRoom portsIn) (hPlaces : PollPlacesContract)
    (t : table.Table Ports Routes) (from_ : rules.Origin) (isMade : Bool)
    (seen : header.Seen) (found : table.Found) (hop : rules.Hop)
    (hportsInv : ∀ p ∈ portsIn t.ports, PortInv MTU p)
    (hvalid : Effect.Header.ValidSeen seen) :
    ∃ fate, table.Table.settle portRoom routeRoom t from_ isMade seen found hop = ok fate ∧
      (∀ held, fate = .Pass held →
        held.sent = 0#usize ∧
        ((∃ a, seen.destination = .V4 a) →
          ∀ port addr, held.hop = .Port port addr → ∃ x, addr = .V4 x)) ∧
      (∀ me, fate = .Answer me →
        ((∃ a, me = .V4 a) → 28 ≤ seen.octets.length) ∧
        ((∃ a, me = .V6 a) → 48 ≤ seen.octets.length)) := by
  have h20 : 20 ≤ seen.octets.length := Effect.Header.validSeen_len_ge20 hvalid
  have hhost : ∃ o, table.Table.why_not_for_host portRoom routeRoom t from_ isMade seen = ok o ∧
      ∀ me, o = some (.Answer me) →
        ((∃ a, me = .V4 a) → 28 ≤ seen.octets.length) ∧
        ((∃ a, me = .V6 a) → 48 ≤ seen.octets.length) := by
    obtain ⟨o, ho⟩ := Table.why_not_for_host_ok portRoom routeRoom t from_ isMade seen
      (let ⟨b, hb, _⟩ := Library.ok_of_spec (Effect.Header.is_echo_request_spec seen hvalid); ⟨b, hb⟩)
      (Table.answerer_ok hPorts routeRoom t from_ seen
        (fun s a => Effect.Interface.has_unicast_ok s a)
        (fun s a => Effect.Interface.owns_ok Effect.Interface.kindsTotal s from_ a)
        Effect.Kinds.is_group_of_routers_ok
        (fun s p => Effect.Interface.source_for_ok s p seen.source))
    refine ⟨o, ho, fun me hme => ?_⟩
    unfold table.Table.why_not_for_host at ho
    rw [hme] at ho
    cases isMade with
    | true =>
      simp only [↓reduceIte] at ho; split at ho <;> cases Library.ok_inj ho
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at ho
      obtain ⟨b, hb, ho1⟩ := Library.bind_ok_inv ho
      obtain ⟨b', hb', hecho⟩ := Library.ok_of_spec (Effect.Header.is_echo_request_spec seen hvalid)
      obtain rfl := Library.ok_inj (hb.symm.trans hb')
      cases b with
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at ho1; split at ho1 <;> cases Library.ok_inj ho1
      | true =>
        simp only [↓reduceIte] at ho1
        obtain ⟨oa, hoa, ho2⟩ := Library.bind_ok_inv ho1
        cases oa with
        | none => dsimp only at ho2; split at ho2 <;> cases Library.ok_inj ho2
        | some me' =>
          dsimp only at ho2
          have hmeq : me' = me := by
            have := Option.some.inj (Library.ok_inj ho2); cases this; rfl
          subst hmeq
          have hfam := answerer_same_family portRoom routeRoom t from_ seen me' hvalid hoa
          obtain ⟨h4, h6⟩ := hecho rfl
          constructor
          · intro ⟨a, ha⟩; rcases hfam with ⟨_, y, _, hy⟩ | ⟨_, _, hc, _⟩
            · exact h4 ⟨y, hy⟩
            · rw [ha] at hc; cases hc
          · intro ⟨a, ha⟩; rcases hfam with ⟨_, _, hc, _⟩ | ⟨_, y, _, hy⟩
            · rw [ha] at hc; cases hc
            · exact h6 ⟨y, hy⟩
  have hout : ∀ arr port addr, ∃ o, table.Table.why_not_out portRoom routeRoom t arr seen port addr = ok o ∧
      (o = none → (∃ a, seen.destination = .V4 a) → ∃ x, addr = .V4 x) := by
    intro arr port addr
    obtain ⟨s, hall, hsval, hport⟩ := Table.port_spec hPorts routeRoom t port
    have hAt : table.Table.port portRoom routeRoom t port = ok ((portsIn t.ports)[port.val]?.bind (·.used)) := by
      rw [hport, Effect.Interface.at_ok, hsval]
    unfold table.Table.why_not_out
    rw [hAt, Std.bind_ok]
    cases hu : (portsIn t.ports)[port.val]?.bind (·.used) with
    | none => exact ⟨some (.Drop .NoPort), rfl, fun h => by cases h⟩
    | some used =>
      dsimp only
      have hlinkInv : PlacesLinkInv used.link := by
        cases hg : (portsIn t.ports)[port.val]? with
        | none => rw [hg] at hu; cases hu
        | some prt =>
          rw [hg, Option.bind_some] at hu
          exact (hportsInv prt (List.mem_of_getElem? hg) used hu).2
      obtain ⟨b, hb⟩ := Effect.Kinds.same_family_ok addr seen.destination
      rw [hb, Std.bind_ok]
      cases b with
      | false => exact ⟨some (.Drop .NoPort), rfl, fun h => by cases h⟩
      | true =>
        have haddrV4 : (∃ a, seen.destination = .V4 a) → ∃ x, addr = .V4 x := by
          intro ⟨a, ha⟩
          cases addr with
          | V4 x => exact ⟨x, rfl⟩
          | V6 _ => rw [ha] at hb; unfold kinds.same_family at hb; cases Library.ok_inj hb
        simp only [↓reduceIte]
        have htail : ∃ o,
            (do
              let b1 ← fictionet_layer_link.Link.supports_family placesMem used.link addr
              if b1 then do
                let mtu ← interface.Used.mtu used addr
                let i := Slice.len seen.octets
                let i1 ← Std.lift (UScalar.cast .Usize mtu)
                let b2 ← header.may_be_cut seen.octets
                if (i > i1) && (¬ b2) then ok (some (table.Fate.Tell table.End.TooBig (message.Report.TooBig mtu)))
                else ok none
              else ok (some (table.Fate.Tell table.End.Unrouted message.Report.NoRoute))) = ok o := by
          obtain ⟨b1, hb1⟩ := hPlaces.supports_family_ok used.link addr hlinkInv
          rw [hb1, Std.bind_ok]
          cases b1 with
          | false => exact ⟨_, rfl⟩
          | true =>
            obtain ⟨b2, hb2, _⟩ := Library.ok_of_spec (Effect.Header.may_be_cut_spec seen.octets (by omega))
            simp only [↓reduceIte, Effect.Interface.mtu_ok, Std.lift, hb2, Std.bind_ok]
            split <;> split <;> exact ⟨_, rfl⟩
        cases arr with
        | none => obtain ⟨o, ho⟩ := htail; exact ⟨o, ho, fun _ => haddrV4⟩
        | some arrival1 =>
          dsimp only
          obtain ⟨b1, hb1⟩ := Effect.Kinds.is_unicast_ok seen.source
          rw [hb1, Std.bind_ok]
          cases b1 with
          | false => exact ⟨some (.Drop .Unrouted), rfl, fun h => by cases h⟩
          | true =>
            simp only [↓reduceIte]
            obtain ⟨o1, ho1⟩ := Table.broadcast_port_ok hPorts routeRoom t seen.source
              (fun s' p' => Effect.Interface.broadcasts_ok Effect.Interface.kindsTotal s' p' seen.source)
            rw [ho1, Std.bind_ok]
            by_cases hb2 : core.option.Option.is_some o1
            · exact ⟨some (.Drop .Unrouted), by simp only [hb2, ↓reduceIte], fun h => by cases h⟩
            · simp only [hb2]
              by_cases hhops : seen.hops <= 1#u8
              · exact ⟨some (.Tell .Expired .OutOfHops), by simp [hhops], fun h => by cases h⟩
              · simp only [hhops, ↓reduceIte]
                obtain ⟨b3, hb3⟩ := Effect.Kinds.is_v4_ok seen.source
                obtain ⟨b4, hb4⟩ := Effect.Kinds.is_link_local_ok seen.destination
                rw [hb3, Std.bind_ok, hb4, Std.bind_ok]
                by_cases hc1 : ((arrival1 != port) || b3) && b4
                · exact ⟨some (.Drop .Unrouted), by simp [hc1], fun h => by cases h⟩
                · simp only [hc1]
                  obtain ⟨b5, hb5⟩ := Effect.Kinds.is_link_local_ok seen.source
                  rw [hb5, Std.bind_ok]
                  by_cases hc2 : ((arrival1 != port) || b3) && b5
                  · simp only [hc2, ↓reduceIte]
                    cases _hsrc : seen.source with
                    | V4 _ => exact ⟨some (.Drop .Unrouted), rfl, fun h => nomatch h⟩
                    | V6 _ => exact ⟨some (.Tell .Unrouted .StaysOnLink), rfl, fun h => nomatch h⟩
                  · simp only [hc2]
                    obtain ⟨o, ho⟩ := htail; exact ⟨o, ho, fun _ => haddrV4⟩
  unfold table.Table.settle
  cases hop with
  | Host =>
    obtain ⟨why, hwhy, hwhyAns⟩ := hhost
    rw [hwhy, Std.bind_ok]
    cases why with
    | none =>
      exact ⟨_, rfl, ⟨fun h heq => by cases heq; exact ⟨rfl, fun _ _ _ hc => by cases hc⟩, fun _ hc => by cases hc⟩⟩
    | some fate =>
      refine ⟨fate, rfl, ⟨fun h heq => ?_, fun me hme => hwhyAns me (by rw [hme])⟩⟩
      subst heq; exfalso
      unfold table.Table.why_not_for_host at hwhy
      cases isMade <;> simp only [↓reduceIte, Bool.false_eq_true] at hwhy
      · obtain ⟨b, _, h1⟩ := Library.bind_ok_inv hwhy
        cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at h1
        · split at h1 <;> cases Library.ok_inj h1
        · obtain ⟨oa, _, h2⟩ := Library.bind_ok_inv h1
          cases oa with
          | none => dsimp only at h2; split at h2 <;> cases Library.ok_inj h2
          | some _ => dsimp only at h2; cases Library.ok_inj h2
      · split at hwhy <;> cases Library.ok_inj hwhy
  | Port port a =>
    have hbranch : ∀ arr, ∃ fate,
        (do
          let why ← table.Table.why_not_out portRoom routeRoom t arr seen port a
          match why with
          | none =>
            ok (table.Fate.Pass
              { is_made := isMade, stop := found.stop, found := found.hop,
                hop := rules.Hop.Port port a, sent := 0#usize, is_asked := false })
          | some fate => ok fate) = ok fate ∧
        (∀ held, fate = .Pass held →
          held.sent = 0#usize ∧
          ((∃ x, seen.destination = .V4 x) →
            ∀ p' addr', held.hop = .Port p' addr' → ∃ y, addr' = .V4 y)) ∧
        (∀ me, fate = .Answer me → False) := by
      intro arr
      obtain ⟨why, hwhy, hwhyNone⟩ := hout arr port a
      rw [hwhy, Std.bind_ok]
      cases why with
      | none =>
        refine ⟨_, rfl, ⟨fun held heq => by
          cases heq
          refine ⟨rfl, fun hv4 p' addr' hhop => ?_⟩
          cases hhop
          exact hwhyNone rfl hv4, fun _ hc => by cases hc⟩⟩
      | some fate =>
        have hnotPassAns : (∀ held, fate ≠ .Pass held) ∧ (∀ me, fate ≠ .Answer me) := by
          unfold table.Table.why_not_out at hwhy
          obtain ⟨o, _, h1⟩ := Library.bind_ok_inv hwhy
          cases o with
          | none => rw [← Option.some.inj (Library.ok_inj h1)]; constructor <;> (intro _ h; cases h)
          | some used =>
            obtain ⟨b, _, h2⟩ := Library.bind_ok_inv h1
            cases b with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h2
              rw [← Option.some.inj (Library.ok_inj h2)]; constructor <;> (intro _ h; cases h)
            | true =>
              have htailNot : ∀ {x : table.Fate},
                  (do
                    let b1 ← fictionet_layer_link.Link.supports_family placesMem used.link a
                    if b1 then do
                      let mtu ← interface.Used.mtu used a
                      let i := Slice.len seen.octets
                      let i1 ← Std.lift (UScalar.cast .Usize mtu)
                      let b2 ← header.may_be_cut seen.octets
                      if (i > i1) && (¬ b2) then ok (some (table.Fate.Tell table.End.TooBig (message.Report.TooBig mtu)))
                      else ok none
                    else ok (some (table.Fate.Tell table.End.Unrouted message.Report.NoRoute))) = ok (some x) →
                  (∀ held, x ≠ .Pass held) ∧ (∀ me, x ≠ .Answer me) := by
                intro x hx
                obtain ⟨b1, _, hx1⟩ := Library.bind_ok_inv hx
                cases b1 with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hx1
                  rw [← Option.some.inj (Library.ok_inj hx1)]; constructor <;> (intro _ h; cases h)
                | true =>
                  simp only [↓reduceIte] at hx1
                  obtain ⟨_, _, hx2⟩ := Library.bind_ok_inv hx1
                  obtain ⟨_, _, hx3⟩ := Library.bind_ok_inv hx2
                  obtain ⟨_, _, hx4⟩ := Library.bind_ok_inv hx3
                  split at hx4
                  · rw [← Option.some.inj (Library.ok_inj hx4)]; constructor <;> (intro _ h; cases h)
                  · cases Library.ok_inj hx4
              simp only [↓reduceIte] at h2
              cases arr with
              | none => exact htailNot h2
              | some _ =>
                obtain ⟨b1, _, h3⟩ := Library.bind_ok_inv h2
                cases b1 with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at h3
                  rw [← Option.some.inj (Library.ok_inj h3)]; constructor <;> (intro _ h; cases h)
                | true =>
                  simp only [↓reduceIte] at h3
                  obtain ⟨o1, _, h4⟩ := Library.bind_ok_inv h3
                  split at h4
                  · rw [← Option.some.inj (Library.ok_inj h4)]; constructor <;> (intro _ h; cases h)
                  · split at h4
                    · rw [← Option.some.inj (Library.ok_inj h4)]; constructor <;> (intro _ h; cases h)
                    · obtain ⟨_, _, h5⟩ := Library.bind_ok_inv h4
                      obtain ⟨_, _, h6⟩ := Library.bind_ok_inv h5
                      split at h6
                      · rw [← Option.some.inj (Library.ok_inj h6)]; constructor <;> (intro _ h; cases h)
                      · obtain ⟨_, _, h7⟩ := Library.bind_ok_inv h6
                        split at h7
                        · split at h7 <;> (rw [← Option.some.inj (Library.ok_inj h7)]; constructor <;> (intro _ h; cases h))
                        · exact htailNot h7
        exact ⟨fate, rfl, ⟨fun h heq => absurd heq (hnotPassAns.1 h), fun m hm => absurd hm (hnotPassAns.2 m)⟩⟩
    cases from_ with
    | Host =>
      obtain ⟨fate, hf, hp1, hp2⟩ := hbranch none
      exact ⟨fate, by dsimp only; exact hf, hp1, fun me hme => (hp2 me hme).elim⟩
    | Port arrival =>
      cases isMade with
      | true =>
        obtain ⟨fate, hf, hp1, hp2⟩ := hbranch none
        exact ⟨fate, by simp only [↓reduceIte]; exact hf, hp1, fun me hme => (hp2 me hme).elim⟩
      | false =>
        obtain ⟨fate, hf, hp1, hp2⟩ := hbranch (some arrival)
        exact ⟨fate, by simp only [Bool.false_eq_true, ↓reduceIte]; exact hf, hp1, fun me hme => (hp2 me hme).elim⟩

end PollTable

end RouterProofs.Top
