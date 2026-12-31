import CidrFacts
import RouterProofs.Contained.Packets.Kinds
import RouterProofs.Contained.Ways.Ports
import RouterProofs.Effect.Table.Way

/-! # Routing decisions bridged to `RouterAccept.View.Way`

Instantiates `KindsSpec` from `RouterProofs.Contained.Packets.Kinds` and proves
exact semantic specifications for `table.Table.{leads, route_for, way,
still_finds}` against `RouterAccept.View.{Leads, Longest, Way}`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Contained.Ways

/-! ## 1. `KindsSpec` witness and small address/hop helpers -/

private theorem addrOctets_eq (a : fictionet_core.addresses.Address) :
    addrOctets a = Packets.addrOctets a := by
  cases a <;> rfl

namespace Way

theorem octetsOf_inj {a b : fictionet_core.addresses.Address} (h : octetsOf a = octetsOf b) : a = b := by
  have ha : addrOctets a = octetsOf a := by cases a <;> rfl
  have hb : addrOctets b = octetsOf b := by cases b <;> rfl
  exact addrOctets_inj (ha.trans (h.trans hb.symm))

end Way

/-- Concrete `KindsSpec` witness discharged from `RouterProofs.Contained.Packets`. -/
theorem kindsSpec : KindsSpec where
  same := fun a b =>
    ⟨decide (Packets.addrOctets a = Packets.addrOctets b), Packets.same_spec a b,
      (by simp only [decide_eq_true_eq, addrOctets_eq])⟩
  anycast_of := fun c => by
    obtain ⟨o, ho, hsp⟩ := Packets.anycast_of_spec c
    exact ⟨o, ho, fun b => (by rw [addrOctets_eq, addrOctets_eq]; exact hsp b)⟩
  is_link_local := fun a => by
    obtain ⟨r, hr, hiff⟩ := Packets.is_link_local_spec a
    exact ⟨r, hr, (by rw [addrOctets_eq]; exact hiff)⟩
  is_v4 := fun a =>
    ⟨decide ((Packets.addrOctets a).length = 4), Packets.is_v4_spec a,
      (by simp only [decide_eq_true_eq, addrOctets_eq])⟩
  cidr_contains := fun c b _ => by
    obtain ⟨r, hr, hiff⟩ := Packets.cidr_contains_spec c b
    exact ⟨r, hr, (by rw [addrOctets_eq, addrOctets_eq]; exact hiff)⟩
  is_broadcast_of := fun c b => by
    obtain ⟨r, hr, hiff⟩ := Packets.is_broadcast_of_spec c b
    exact ⟨r, hr, (by rw [addrOctets_eq, addrOctets_eq]; exact hiff)⟩
  is_group := fun a => by
    obtain ⟨r, hr, hiff⟩ := Packets.is_group_spec a
    exact ⟨r, hr, (by rw [addrOctets_eq]; exact hiff)⟩

namespace Way

theorem table_out_of_spec (port : Usize) (a : fictionet_core.addresses.Address) :
    table.out_of port a = ok (.Hop (.Port port a)) ∧ Out (.Port port a) port.val (addrOctets a) :=
  ⟨rfl, port, a, rfl, rfl, (by cases a <;> rfl)⟩

theorem table_is_same_hop_spec (a b : rules.Hop) :
    ∃ r, table.is_same_hop a b = ok r ∧ (r = true ↔ a = b) := by
  unfold table.is_same_hop
  cases a with
  | Host => cases b with
    | Host => exact ⟨true, rfl, ⟨fun _ => rfl, fun _ => rfl⟩⟩
    | Port _ _ => exact ⟨false, rfl, ⟨fun h => (by cases h), fun h => (by cases h)⟩⟩
  | Port p1 ip1 => cases b with
    | Host => exact ⟨false, rfl, ⟨fun h => (by cases h), fun h => (by cases h)⟩⟩
    | Port p2 ip2 =>
      obtain ⟨eq, heq, heqiff⟩ := kindsSpec.same ip1 ip2
      refine ⟨(p1 = p2) && eq, (by dsimp only; rw [heq, bind_ok]), ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, heqiff]
      refine ⟨fun ⟨hp, hip⟩ => (by rw [hp, addrOctets_inj hip]), fun h => ?_⟩
      obtain ⟨rfl, rfl⟩ := rules.Hop.Port.inj h; exact ⟨rfl, rfl⟩

theorem table_leads_to_spec (hop : rules.Hop) (a : fictionet_core.addresses.Address) :
    ∃ r, table.leads_to hop a = ok r ∧
      (r = true ↔ hop = .Host ∨ ∃ p, Out hop p (addrOctets a)) := by
  unfold table.leads_to
  cases hop with
  | Host => exact ⟨true, rfl, ⟨fun _ => Or.inl rfl, fun _ => rfl⟩⟩
  | Port p next =>
    have hno : addrOctets next = octetsOf next := by cases next <;> rfl
    obtain ⟨eq, heq, heqiff⟩ := kindsSpec.same next a
    refine ⟨eq, heq, heqiff.trans ⟨?_, ?_⟩⟩
    · intro h; exact Or.inr ⟨p.val, p, next, rfl, rfl, hno.symm.trans h⟩
    · rintro (h | ⟨_, p', ip', hEq, _, hoct⟩)
      · cases h
      · obtain ⟨rfl, rfl⟩ := rules.Hop.Port.inj hEq
        exact hno.trans hoct

end Way

/-! ## 2. Route matching and longest-prefix lookup -/

private theorem is_live_eq_inForce (port : Usize) (route : fictionet_net.iface.types.Route)
    (now : fictionet_stack.time.Instant) :
    table.is_live route now = ok (inForce now (port, route)) := by
  rw [Table.is_live_eq]; unfold inForce
  cases route.expires_at with
  | none => rfl
  | some end_ => congr 1

section TableWaySpecs

variable {Ports Routes D R : Type}
  {portRoom : room.Room Ports (interface.Port D)}
  {portsIn : Ports → List (interface.Port D)}
  {routeRoom : room.Room Routes RouteBy}
  {routesIn : Routes → List RouteBy}
  {v : View R}

theorem table_leads_spec (hPorts : Keeps portRoom portsIn) (t : table.Table Ports Routes)
    (hrel : PortsAddrsRel (portsIn t.ports) v) (htime : t.now = v.now)
    (port : Usize) (route : fictionet_net.iface.types.Route)
    (to_ : fictionet_core.addresses.Address) :
    ∃ b, table.Table.leads portRoom routeRoom t port route to_ = ok b ∧
      (b = true ↔
        inForce v.now (port, route) = true ∧
        (∃ set, v.At port.val set) ∧
        Covers (octetsOf route.cidr.address) route.cidr.length.val (addrOctets to_) ∧
        (octetsOf route.via_router).length = (addrOctets to_).length) := by
  have hao : Packets.addrOctets route.cidr.address = octetsOf route.cidr.address := by
    cases route.cidr.address <;> rfl
  obtain ⟨b, hb, hbiff⟩ := Packets.cidr_contains_spec route.cidr to_
  unfold table.Table.leads; rw [hb, bind_ok]
  cases b with
  | false =>
    refine ⟨false, rfl, ⟨fun h => (by cases h), fun ⟨_, _, hcov, _⟩ => ?_⟩⟩
    have ht := hbiff.mpr (by rw [hao, ← addrOctets_eq]; exact hcov); cases ht
  | true =>
    have hcov : Covers (octetsOf route.cidr.address) route.cidr.length.val (addrOctets to_) := by
      have h := hbiff.mp rfl; rw [hao, ← addrOctets_eq] at h; exact h
    simp only [↓reduceIte]
    have ha1o : Packets.addrOctets route.via_router = octetsOf route.via_router := by
      cases route.via_router <;> rfl
    have hfam := Packets.same_family_spec route.via_router to_
    rw [hfam, bind_ok]
    by_cases hfl : (octetsOf route.via_router).length = (addrOctets to_).length
    · have hfd : decide ((Packets.addrOctets route.via_router).length = (Packets.addrOctets to_).length) = true := by
        rw [ha1o, ← addrOctets_eq to_]; exact decide_eq_true hfl
      simp only [hfd, ↓reduceIte, is_live_eq_inForce port, htime, bind_ok]
      cases hinf : inForce v.now (port, route) with
      | false =>
        exact ⟨false, rfl, ⟨fun h => (by cases h), fun ⟨hi, _⟩ => (by cases hi)⟩⟩
      | true =>
        simp only [↓reduceIte]
        obtain ⟨o, ho, hsome, hnone⟩ := table_port_spec hPorts routeRoom t hrel port
        refine ⟨core.option.Option.is_some o, (by rw [ho, bind_ok]), ?_⟩
        cases o with
        | none =>
          simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, false_iff]
          rintro ⟨_, ⟨set, hat⟩, _⟩; exact hnone.mp rfl set hat
        | some used =>
          simp only [core.option.Option.is_some, Option.isSome_some, true_iff]
          obtain ⟨set, hat, _⟩ := hsome used rfl
          exact ⟨trivial, ⟨set, hat⟩, hcov, hfl⟩
    · have hfd : decide ((Packets.addrOctets route.via_router).length = (Packets.addrOctets to_).length) = false := by
        rw [ha1o, ← addrOctets_eq to_]; exact decide_eq_false hfl
      exact ⟨false, (by simp only [hfd, Bool.false_eq_true, ↓reduceIte]),
        ⟨fun h => (by cases h), fun ⟨_, _, _, hlen⟩ => (hfl hlen).elim⟩⟩

private theorem route_for_loop_spec (hPorts : Keeps portRoom portsIn)
    (t : table.Table Ports Routes) (hrel : PortsAddrsRel (portsIn t.ports) v)
    (htime : t.now = v.now) (to_ : fictionet_core.addresses.Address)
    (routes : Slice RouteBy) (hval : routes.val = v.routes) :
    ∀ (found : Usize) (longest : U8) (at_ : Usize), at_.val ≤ routes.length →
      ((found = Slice.len routes ∧ ∀ r ∈ routes.val.take at_.val, ¬ v.Leads r (addrOctets to_)) ∨
       (∃ hlt : found.val < routes.val.length, found.val < at_.val ∧
         v.Leads routes.val[found.val] (addrOctets to_) ∧
         routes.val[found.val].2.cidr.length = longest ∧
         ∀ r ∈ routes.val.take at_.val, v.Leads r (addrOctets to_) →
           r.2.cidr.length.val ≤ longest.val)) →
      ∃ found' : Usize,
        table.Table.route_for_loop portRoom routeRoom t.ports t.routes t.now t.expiry
          t.has_net t.waiting t.limit t.identification to_ routes found longest at_ = ok found' ∧
        ((found' = Slice.len routes ∧ ∀ r ∈ routes.val, ¬ v.Leads r (addrOctets to_)) ∨
         (∃ hlt : found'.val < routes.val.length,
           v.Leads routes.val[found'.val] (addrOctets to_) ∧
           ∀ r ∈ routes.val, v.Leads r (addrOctets to_) →
             r.2.cidr.length.val ≤ routes.val[found'.val].2.cidr.length.val)) := by
  intro found longest at_ hle hinv
  generalize hk : routes.length - at_.val = k
  induction k generalizing found longest at_ with
  | zero =>
    have heq : at_.val = routes.val.length := by show at_.val = routes.length; omega
    have hge : ¬ (at_ < Slice.len routes) := by
      show ¬ (at_.val < (Slice.len routes).val); rw [Slice.len_val]; omega
    refine ⟨found, (by rw [table.Table.route_for_loop]; simp only [hge, ↓reduceIte]), ?_⟩
    rw [heq, List.take_length] at hinv
    rcases hinv with ⟨hf, hno⟩ | ⟨hlt, _, hl, hpl, hmax⟩
    · exact Or.inl ⟨hf, hno⟩
    · exact Or.inr ⟨hlt, hl, fun r hr hlr => hpl ▸ hmax r hr hlr⟩
  | succ k ih =>
    have hlt_len : at_.val < routes.length := by omega
    have hlt_s : at_ < Slice.len routes := by
      show at_.val < (Slice.len routes).val; rw [Slice.len_val]; exact hlt_len
    obtain ⟨⟨rport, rroute⟩, hidx, hrval⟩ :=
      Library.ok_of_spec (Slice.index_usize_spec routes at_ hlt_len)
    have hmem : (rport, rroute) ∈ v.routes := by
      rw [← hval, hrval]; exact List.getElem_mem hlt_len
    obtain ⟨b1, hb1, hb1iff⟩ :=
      table_leads_spec (routeRoom := routeRoom) hPorts t hrel htime
        rport rroute to_
    have hleads_iff : b1 = true ↔ v.Leads (rport, rroute) (addrOctets to_) :=
      hb1iff.trans ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨hmem, h1, h2, h3, h4⟩,
        fun ⟨_, h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
    obtain ⟨at1, hat1, hat1v⟩ := Loop.loopIndex_next at_ (Slice.len routes) (by rw [Slice.len_val]; exact hlt_len)
    have htake : routes.val.take at1.val = routes.val.take at_.val ++ [(rport, rroute)] := by
      rw [hat1v, hrval]; exact List.take_succ_eq_append_getElem hlt_len
    have hleads_eq : table.Table.leads portRoom routeRoom
        { ports := t.ports, routes := t.routes, now := t.now, expiry := t.expiry,
          has_net := t.has_net, waiting := t.waiting, limit := t.limit,
          identification := t.identification }
        rport rroute to_ = ok b1 := hb1
    by_cases hc : ((found = Slice.len routes) || (rroute.cidr.length > longest)) && b1
    · have hb1t : b1 = true := by simp only [Bool.and_eq_true] at hc; exact hc.2
      have hcur : v.Leads (rport, rroute) (addrOctets to_) := hleads_iff.mp hb1t
      have hor : (found = Slice.len routes) || (rroute.cidr.length > longest) = true := by
        simp only [Bool.and_eq_true] at hc; exact hc.1
      have hinv1 : ∃ hlt : at_.val < routes.val.length, at_.val < at1.val ∧
          v.Leads routes.val[at_.val] (addrOctets to_) ∧
          routes.val[at_.val].2.cidr.length = rroute.cidr.length ∧
          ∀ r ∈ routes.val.take at1.val, v.Leads r (addrOctets to_) →
            r.2.cidr.length.val ≤ rroute.cidr.length.val := by
        refine ⟨hlt_len, (by omega), hrval ▸ hcur,
          congrArg (fun p : RouteBy => p.2.cidr.length) hrval.symm, fun r hr hlr => ?_⟩
        rw [htake] at hr; rcases List.mem_append.mp hr with h1 | h2
        · rcases hinv with ⟨_, hno⟩ | ⟨hltf, _, _, _, hmax⟩
          · exact (hno r h1 hlr).elim
          · have hne : found ≠ Slice.len routes := fun heq => by
              have hv := congrArg UScalar.val heq; rw [Slice.len_val] at hv
              have hrl : routes.val.length = routes.length := rfl; omega
            have hgt : longest.val < rroute.cidr.length.val := by
              simp only [hne, decide_false, Bool.false_or, decide_eq_true_eq] at hor; scalar_tac
            have := hmax r h1 hlr; omega
        · obtain rfl := List.mem_singleton.mp h2; exact Nat.le_refl _
      obtain ⟨found', hrec, hpost⟩ := ih at_ rroute.cidr.length at1 (by omega)
        (Or.inr hinv1) (by omega)
      refine ⟨found', ?_, hpost⟩
      rw [table.Table.route_for_loop]
      simp only [hlt_s, ↓reduceIte, hidx, bind_ok, uncurry_apply_pair, CidrFacts.length_eq, hleads_eq, hc, hat1]
      exact hrec
    · have hinv1 : (found = Slice.len routes ∧ ∀ r ∈ routes.val.take at1.val, ¬ v.Leads r (addrOctets to_)) ∨
          (∃ hlt : found.val < routes.val.length, found.val < at1.val ∧
            v.Leads routes.val[found.val] (addrOctets to_) ∧
            routes.val[found.val].2.cidr.length = longest ∧
            ∀ r ∈ routes.val.take at1.val, v.Leads r (addrOctets to_) →
              r.2.cidr.length.val ≤ longest.val) := by
        rcases hinv with ⟨hf, hno⟩ | ⟨hltf, hflt, hlf, hplf, hmax⟩
        · refine Or.inl ⟨hf, fun r hr hlr => ?_⟩
          rw [htake] at hr; rcases List.mem_append.mp hr with h1 | h2
          · exact hno r h1 hlr
          · obtain rfl := List.mem_singleton.mp h2
            have hb1t := hleads_iff.mpr hlr
            exact hc (by simp only [hf, decide_true, Bool.true_or, hb1t, Bool.and_self])
        · refine Or.inr ⟨hltf, (by omega), hlf, hplf, fun r hr hlr => ?_⟩
          rw [htake] at hr; rcases List.mem_append.mp hr with h1 | h2
          · exact hmax r h1 hlr
          · obtain rfl := List.mem_singleton.mp h2
            have hb1t := hleads_iff.mpr hlr
            have hngt : ¬ (rroute.cidr.length > longest) := fun hgt =>
              hc (by simp only [hgt, decide_true, Bool.or_true, hb1t, Bool.and_self])
            scalar_tac
      obtain ⟨found', hrec, hpost⟩ := ih found longest at1 (by omega) hinv1 (by omega)
      refine ⟨found', ?_, hpost⟩
      rw [table.Table.route_for_loop]
      simp only [hlt_s, ↓reduceIte, hidx, bind_ok, uncurry_apply_pair, CidrFacts.length_eq, hleads_eq, hc,
        Bool.false_eq_true, hat1]
      exact hrec

theorem table_route_for_spec (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn)
    (t : table.Table Ports Routes) (hrel : PortsAddrsRel (portsIn t.ports) v)
    (hroutes : routesIn t.routes = v.routes) (htime : t.now = v.now)
    (to_ : fictionet_core.addresses.Address) :
    ∃ o, table.Table.route_for portRoom routeRoom t to_ = ok o ∧
      (o = none → ∀ r, ¬ v.Leads r (addrOctets to_)) ∧
      (∀ r, o = some r → v.Longest r (addrOctets to_)) := by
  obtain ⟨routes, hall, hs, _, _⟩ := Room.all_spec hRoutes t.routes
  have hval : routes.val = v.routes := hs.trans hroutes
  obtain ⟨found1, hloop, hpost⟩ :=
    route_for_loop_spec (routeRoom := routeRoom) hPorts t hrel htime to_ routes hval
    (Slice.len routes) 0#u8 0#usize (Nat.zero_le _)
    (Or.inl ⟨rfl, fun _ hr => by
      rw [show (0#usize).val = 0 from rfl, List.take_zero] at hr
      exact (List.not_mem_nil hr).elim⟩)
  unfold table.Table.route_for; simp only [hall, bind_ok, hloop]
  by_cases heq : found1 = Slice.len routes
  · refine ⟨none, (by simp only [heq, ↓reduceIte]), fun _ r hlr => ?_, fun _ h => (by cases h)⟩
    rcases hpost with ⟨_, hno⟩ | ⟨hlt, _, _⟩
    · exact hno r (hval.symm ▸ hlr.1) hlr
    · have hv := congrArg UScalar.val heq; rw [Slice.len_val] at hv
      have hrl : routes.val.length = routes.length := rfl; omega
  · rcases hpost with ⟨hf, _⟩ | ⟨hlt, hl, hmax⟩
    · exact (heq hf).elim
    · obtain ⟨p, hidx, hpval⟩ := Library.ok_of_spec (Slice.index_usize_spec routes found1 hlt)
      refine ⟨some p, (by simp only [heq, ↓reduceIte, hidx, bind_ok]),
        fun h => (by cases h), fun r hr => ?_⟩
      obtain rfl := Option.some.inj hr
      rw [hpval]
      exact ⟨hl, fun r' hlr' => hmax r' (hval.symm ▸ hlr'.1) hlr'⟩

/-! ## 3. `Table::way` and `Table::still_finds` -/

theorem table_way_spec (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn)
    (t : table.Table Ports Routes) (hrel : PortsAddrsRel (portsIn t.ports) v)
    (hroutes : routesIn t.routes = v.routes) (htime : t.now = v.now)
    (from_ : rules.Origin) (is_made : Bool)
    (to_ : fictionet_core.addresses.Address) :
    ∃ w, table.Table.way portRoom routeRoom t from_ is_made to_ = ok w ∧
      (∀ hop, w = .Hop hop → v.Way from_ is_made (addrOctets to_) hop) ∧
      (w = .NoRoute → ∀ hop, ¬ v.Way from_ is_made (addrOctets to_) hop) := by
  obtain ⟨bLL, hbLL, hbLLiff⟩ := kindsSpec.is_link_local to_
  unfold table.Table.way; rw [hbLL, bind_ok]
  cases bLL with
  | true =>
    have hLL : LinkLocal (addrOctets to_) := hbLLiff.mp rfl
    simp only [↓reduceIte]
    obtain ⟨s, hall, hs, _, _⟩ := Room.all_spec hPorts t.ports
    have hrel' : PortsAddrsRel s.val v := hs.symm ▸ hrel
    obtain ⟨b1, hb1, hb1iff⟩ := interface_owns_spec kindsSpec hrel' from_ to_
    rw [hall, bind_ok, hb1, bind_ok]
    cases b1 with
    | true =>
      exact ⟨.Hop .Host, rfl, fun hop hh => (by
        obtain rfl := table.Way.Hop.inj hh; exact .mine (hb1iff.mp rfl)), fun h => (by cases h)⟩
    | false =>
      have hnmine : ¬ v.Mine from_ (addrOctets to_) := fun h => by have ht := hb1iff.mpr h; cases ht
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases from_ with
      | Host => exact ⟨.Never, rfl, fun _ h => (by cases h), fun h => (by cases h)⟩
      | Port port =>
        obtain ⟨b2, hb2, hb2iff⟩ := kindsSpec.is_v4 to_
        dsimp only; rw [hb2, bind_ok]
        by_cases hc : is_made || (¬ b2)
        · obtain ⟨hip, hout⟩ := Way.table_out_of_spec port to_
          refine ⟨.Hop (.Port port to_), (by simp only [hc, ↓reduceIte, hip]), fun hop hh => ?_, fun h => (by cases h)⟩
          obtain rfl := table.Way.Hop.inj hh
          have hmay : is_made = true ∨ (addrOctets to_).length = 16 := by
            cases is_made with
            | true => exact Or.inl rfl
            | false =>
              cases b2 with
              | true => simp at hc
              | false =>
                right
                have hne4 : (addrOctets to_).length ≠ 4 := fun h => by have ht := hb2iff.mpr h; cases ht
                have hl := addrOctets_len to_
                cases hto : to_ with
                | V4 _ => rw [hto] at hl hne4; exact (hne4 hl).elim
                | V6 _ => rw [hto] at hl; exact hl
          exact .back rfl hLL hnmine hmay hout
        · exact ⟨.Never, (by rw [ite_eq_right hc]), fun _ h => (by cases h), fun h => (by cases h)⟩
  | false =>
    have hnLL : ¬ LinkLocal (addrOctets to_) := fun h => by have ht := hbLLiff.mpr h; cases ht
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hbind : ∀ (m : Result table.Way) (f : table.Way → Result table.Way)
        (P : table.Way → Prop),
        (∃ here, m = ok here ∧
          (∀ hop, here = .Hop hop → hop = .Host ∧ ∃ port, from_ = .Port port ∧ is_made = false) ∧
          here ≠ .NoRoute) →
        (∀ here,
          (∀ hop, here = .Hop hop → hop = .Host ∧ ∃ port, from_ = .Port port ∧ is_made = false) →
          here ≠ .NoRoute →
          ∃ w, f here = ok w ∧ P w) →
        ∃ w, Std.bind m f = ok w ∧ P w := by
      intro m f P ⟨here, hmeq, hhop, hnr⟩ hcont
      obtain ⟨w, hw, hp⟩ := hcont here hhop hnr
      exact ⟨w, by rw [hmeq, bind_ok]; exact hw, hp⟩
    apply hbind
    · cases from_ with
      | Host => exact ⟨.Never, rfl, fun _ h => (by cases h), fun h => (by cases h)⟩
      | Port p => cases is_made with
        | true => exact ⟨.Never, rfl, fun _ h => (by cases h), fun h => (by cases h)⟩
        | false => exact ⟨.Hop .Host, rfl, fun hop h => ⟨(table.Way.Hop.inj h).symm, p, rfl, rfl⟩, fun h => (by cases h)⟩
    · intro here hhere_hop hhere_nr
      obtain ⟨bGrp, hbGrp, hbGrpiff⟩ := kindsSpec.is_group to_
      rw [hbGrp, bind_ok]
      cases bGrp with
      | true =>
        have hGrp : Group (addrOctets to_) := hbGrpiff.mp rfl
        simp only [↓reduceIte]
        obtain ⟨ro, hro, _, hro_some⟩ := table_route_for_spec hPorts hRoutes t hrel hroutes htime to_
        rw [hro, bind_ok]
        cases ro with
        | none =>
          exact ⟨here, rfl, fun hop hh => (by
            obtain ⟨rfl, p, hf, hm⟩ := hhere_hop hop hh; exact .group ⟨hf, hm⟩ (Or.inl hGrp)),
            fun h => (hhere_nr h).elim⟩
        | some r =>
          rcases r with ⟨rport, rroute⟩
          obtain ⟨b2, hb2, hb2iff⟩ := Packets.is_group_of_link_spec to_
          have hao : addrOctets rroute.cidr.address = octetsOf rroute.cidr.address := by
            cases rroute.cidr.address <;> rfl
          obtain ⟨b3, hb3, hb3iff⟩ := kindsSpec.is_group rroute.cidr.address
          simp only [uncurry_apply_pair, hb2, bind_ok, CidrFacts.address_eq, hb3]
          by_cases hc : (¬ b2) && b3
          · obtain ⟨hip, hout⟩ := Way.table_out_of_spec rport to_
            refine ⟨.Hop (.Port rport to_), (by simp only [hc, ↓reduceIte, hip]), fun hop hh => ?_, fun h => (by cases h)⟩
            obtain rfl := table.Way.Hop.inj hh
            have hnb2 : b2 = false := by cases b2 with | false => rfl | true => simp at hc
            have hb3t : b3 = true := by cases b3 with | true => rfl | false => simp at hc
            have hnGL : ¬ GroupOfLink (addrOctets to_) := fun h => by
              have ht := hb2iff.mpr ((addrOctets_eq to_).symm ▸ h); rw [hnb2] at ht; cases ht
            have hGrc : Group (octetsOf rroute.cidr.address) :=
              hao ▸ hb3iff.mp hb3t
            exact .groupRoute ⟨hGrp, hnGL⟩ (hro_some _ rfl) hGrc hout
          · exact ⟨here, (by rw [ite_eq_right hc]), fun hop hh => (by
              obtain ⟨rfl, p, hf, hm⟩ := hhere_hop hop hh; exact .group ⟨hf, hm⟩ (Or.inl hGrp)),
              fun h => (hhere_nr h).elim⟩
      | false =>
        have hnGrp : ¬ Group (addrOctets to_) := fun h => by have ht := hbGrpiff.mpr h; cases ht
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨bUni, hbUni, _⟩ := Packets.is_unicast_spec to_
        rw [hbUni, bind_ok]
        cases bUni with
        | false => exact ⟨.Never, rfl, fun _ h => (by cases h), fun h => (by cases h)⟩
        | true =>
          simp only [↓reduceIte]
          obtain ⟨s, hall, hs, _, _⟩ := Room.all_spec hPorts t.ports
          have hrel' : PortsAddrsRel s.val v := hs.symm ▸ hrel
          obtain ⟨b3, hb3, hb3iff⟩ := interface_owns_spec kindsSpec hrel' from_ to_
          rw [hall, bind_ok, hb3, bind_ok]
          cases b3 with
          | true =>
            exact ⟨.Hop .Host, rfl, fun hop hh => (by
              obtain rfl := table.Way.Hop.inj hh; exact .mine (hb3iff.mp rfl)), fun h => (by cases h)⟩
          | false =>
            have hnmine : ¬ v.Mine from_ (addrOctets to_) := fun h => by have ht := hb3iff.mpr h; cases ht
            have hFar : v.Far from_ (addrOctets to_) := ⟨hnLL, hnGrp, hnmine⟩
            simp only [Bool.false_eq_true, ↓reduceIte]
            obtain ⟨ro, hro, hro_none, hro_some⟩ := table_route_for_spec hPorts hRoutes t hrel hroutes htime to_
            obtain ⟨bo, hbo, hbo_some, hbo_none⟩ := table_broadcast_port_spec kindsSpec hPorts routeRoom t hrel to_
            rw [hro, bind_ok, hbo, bind_ok]
            cases bo with
            | none =>
              have hnBA : ¬ v.BroadcastAnywhere (addrOctets to_) := hbo_none.mp rfl
              obtain ⟨no, hno, hno_none, hno_some⟩ := table_network_for_spec kindsSpec hPorts routeRoom t hrel to_
              rw [hno, bind_ok]
              cases no with
              | none =>
                have hnoNear : ∀ p n, ¬ v.Near p (addrOctets to_) n := hno_none rfl
                cases ro with
                | none =>
                  have hnoRoute : ∀ r, ¬ v.Leads r (addrOctets to_) := hro_none rfl
                  refine ⟨.NoRoute, rfl, fun _ h => (by cases h), fun _ hop hw => ?_⟩
                  cases hw with
                  | mine h => exact hnmine h
                  | group _ hm =>
                    rcases hm with hg | hb
                    · exact hnGrp hg
                    · exact hnBA ⟨_, hb⟩
                  | back _ hl => exact hnLL hl
                  | near _ hnet => exact hnoNear _ _ hnet
                  | route _ hbest => exact hnoRoute _ hbest.1
                  | toItself _ hbest => exact hnoRoute _ hbest.1
                  | broadcast hba => exact hnBA hba
                  | groupRoute hmg => exact hnGrp hmg.1
                | some r =>
                  rcases r with ⟨rport, rroute⟩
                  have hviao : addrOctets rroute.via_router = octetsOf rroute.via_router := by
                    cases rroute.via_router <;> rfl
                  obtain ⟨b4, hb4, hb4iff⟩ := interface_owns_spec kindsSpec hrel' (.Port rport) rroute.via_router
                  simp only [uncurry_apply_pair, hb4, bind_ok]
                  cases b4 with
                  | true =>
                    exact ⟨.Hop .Host, rfl, fun hop hh => (by
                      obtain rfl := table.Way.Hop.inj hh
                      exact .toItself hFar (hro_some _ rfl) (fun q m hn => (hnoNear q m hn).elim) hnBA
                        (hviao ▸ hb4iff.mp rfl)), fun h => (by cases h)⟩
                  | false =>
                    obtain ⟨hip, hout⟩ := Way.table_out_of_spec rport rroute.via_router
                    exact ⟨.Hop (.Port rport rroute.via_router), (by simp only [Bool.false_eq_true, ↓reduceIte, hip]),
                      fun hop hh => (by
                        obtain rfl := table.Way.Hop.inj hh
                        exact .route hFar (hro_some _ rfl) (fun q m hn => (hnoNear q m hn).elim) hnBA
                          (hviao ▸ hout)), fun h => (by cases h)⟩
              | some net =>
                rcases net with ⟨nport, nlen⟩
                obtain ⟨hNear, hNearMax⟩ := hno_some nport nlen rfl
                cases ro with
                | none =>
                  obtain ⟨hip, hout⟩ := Way.table_out_of_spec nport to_
                  exact ⟨.Hop (.Port nport to_),
                    (by simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hip]),
                    fun hop hh => (by
                      obtain rfl := table.Way.Hop.inj hh
                      exact .near hFar hNear hNearMax (fun r hr => (hro_none rfl r hr).elim) hnBA hout),
                    fun h => (by cases h)⟩
                | some r =>
                  rcases r with ⟨rport, rroute⟩
                  simp only [uncurry_apply_pair, CidrFacts.length_eq, bind_ok]
                  by_cases hgt : rroute.cidr.length > nlen
                  · have hgtv : nlen.val < rroute.cidr.length.val := by scalar_tac
                    rw [ite_eq_left hgt]; simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
                    have hviao : addrOctets rroute.via_router = octetsOf rroute.via_router := by
                      cases rroute.via_router <;> rfl
                    obtain ⟨b5, hb5, hb5iff⟩ := interface_owns_spec kindsSpec hrel' (.Port rport) rroute.via_router
                    simp only [hb5, bind_ok]
                    have hover : ∀ q m, v.Near q (addrOctets to_) m → m < rroute.cidr.length.val :=
                      fun q m hqm => Nat.lt_of_le_of_lt (hNearMax q m hqm) hgtv
                    cases b5 with
                    | true =>
                      exact ⟨.Hop .Host, rfl, fun hop hh => (by
                        obtain rfl := table.Way.Hop.inj hh
                        exact .toItself hFar (hro_some _ rfl) hover hnBA
                          (hviao ▸ hb5iff.mp rfl)), fun h => (by cases h)⟩
                    | false =>
                      obtain ⟨hip, hout⟩ := Way.table_out_of_spec rport rroute.via_router
                      exact ⟨.Hop (.Port rport rroute.via_router), (by simp only [Bool.false_eq_true, ↓reduceIte, hip]),
                        fun hop hh => (by
                          obtain rfl := table.Way.Hop.inj hh
                          exact .route hFar (hro_some _ rfl) hover hnBA
                            (hviao ▸ hout)), fun h => (by cases h)⟩
                  · have hlev : rroute.cidr.length.val ≤ nlen.val := by scalar_tac
                    rw [ite_eq_right hgt]; simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
                    obtain ⟨hip, hout⟩ := Way.table_out_of_spec nport to_
                    exact ⟨.Hop (.Port nport to_), hip, fun hop hh => (by
                      obtain rfl := table.Way.Hop.inj hh
                      exact .near hFar hNear hNearMax
                        (fun r' hr' => Nat.le_trans ((hro_some _ rfl).2 r' hr') hlev) hnBA hout),
                      fun h => (by cases h)⟩
            | some network =>
              have hBcastNet : v.Broadcast network.val (addrOctets to_) := hbo_some network rfl
              have hBA : v.BroadcastAnywhere (addrOctets to_) := ⟨network.val, hBcastNet⟩
              cases ro with
              | none =>
                cases from_ with
                | Host => exact ⟨.Never, rfl, fun _ h => (by cases h), fun h => (by cases h)⟩
                | Port p =>
                  dsimp only; by_cases heq : p = network
                  · exact ⟨here, (by rw [ite_eq_left heq]), fun hop hh => (by
                      obtain ⟨rfl, p', hf, hm⟩ := hhere_hop hop hh
                      obtain rfl := rules.Origin.Port.inj hf
                      exact .group ⟨rfl, hm⟩ (Or.inr (by rw [heq]; exact hBcastNet))), fun h => (hhere_nr h).elim⟩
                  · exact ⟨.Never, (by rw [ite_eq_right heq]), fun _ h => (by cases h), fun h => (by cases h)⟩
              | some r =>
                rcases r with ⟨rport, rroute⟩
                simp only [uncurry_apply_pair, CidrFacts.length_eq, bind_ok]
                by_cases h32 : rroute.cidr.length = 32#u8
                · obtain ⟨hip, hout⟩ := Way.table_out_of_spec rport to_
                  exact ⟨.Hop (.Port rport to_), (by rw [ite_eq_left h32]; exact hip), fun hop hh => (by
                    obtain rfl := table.Way.Hop.inj hh
                    exact .broadcast hBA (hro_some _ rfl) (by rw [h32]; rfl) hout), fun h => (by cases h)⟩
                · rw [ite_eq_right h32]
                  cases from_ with
                  | Host => exact ⟨.Never, rfl, fun _ h => (by cases h), fun h => (by cases h)⟩
                  | Port p1 =>
                    dsimp only; by_cases heq : p1 = network
                    · exact ⟨here, (by rw [ite_eq_left heq]), fun hop hh => (by
                        obtain ⟨rfl, p', hf, hm⟩ := hhere_hop hop hh
                        obtain rfl := rules.Origin.Port.inj hf
                        exact .group ⟨rfl, hm⟩ (Or.inr (by rw [heq]; exact hBcastNet))), fun h => (hhere_nr h).elim⟩
                    · exact ⟨.Never, (by rw [ite_eq_right heq]), fun _ h => (by cases h), fun h => (by cases h)⟩

theorem table_still_finds_spec (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn)
    (t : table.Table Ports Routes) (hrel : PortsAddrsRel (portsIn t.ports) v)
    (hroutes : routesIn t.routes = v.routes) (htime : t.now = v.now)
    (from_ : rules.Origin) (held : memory.Held) :
    ∃ b, table.Table.still_finds portRoom routeRoom t from_ held = ok b ∧
      (b = true → v.Way from_ held.is_made (addrOctets held.stop) held.found) := by
  obtain ⟨w, hw, hhop, _⟩ :=
    table_way_spec hPorts hRoutes t hrel hroutes htime from_ held.is_made held.stop
  unfold table.Table.still_finds; rw [hw, bind_ok]
  cases w with
  | Hop hop =>
    obtain ⟨b, hb, hbiff⟩ := Way.table_is_same_hop_spec hop held.found
    exact ⟨b, hb, fun ht => hbiff.mp ht ▸ hhop hop rfl⟩
  | NoRoute => exact ⟨false, rfl, fun h => (by cases h)⟩
  | Never => exact ⟨false, rfl, fun h => (by cases h)⟩

end TableWaySpecs

end RouterProofs.Contained.Ways
