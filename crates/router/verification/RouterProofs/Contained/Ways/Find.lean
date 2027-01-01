import RouterProofs.Contained.Ways.Way
import RouterProofs.Contained.Packets.Header
import RouterProofs.Contained.Packets.Cuts
import RouterProofs.Contained.Messages.Echo
import RouterProofs.Effect.Table.Settle
import RouterProofs.Effect.Table.Find

/-! # Forwarding settlement and next-hop search bridged to `RouterAccept`

Connects `table.Table.{answerer, why_not_for_host, why_not_out, settle, find}`
to `View.{AnswersEcho, Error4, Error6, Lost, Next, Way}` and `StaysOnLink`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Contained.Ways

/-! ## 1. Error obligations, link MTU contract, and source-route contract -/

/-- A `message.Report` emitted about `k` is backed by the matching `View.Error4`
or `View.Error6` proof obligation. -/
def ReportError {R : Type} (v : View R) (k : Kept) : message.Report → Prop
  | .NoRoute =>
      if IsV4 k.octets then v.Error4 k 3 0 (Wire.beBytes 4 0)
      else v.Error6 k 1 0 (Wire.beBytes 4 0)
  | .OutOfHops =>
      if IsV4 k.octets then v.Error4 k 11 0 (Wire.beBytes 4 0)
      else v.Error6 k 3 0 (Wire.beBytes 4 0)
  | .NoAnswer =>
      if IsV4 k.octets then v.Error4 k 3 1 (Wire.beBytes 4 0)
      else v.Error6 k 1 3 (Wire.beBytes 4 0)
  | .StaysOnLink =>
      ¬ IsV4 k.octets ∧ v.Error6 k 1 2 (Wire.beBytes 4 0)
  | .TooBig mtu =>
      if IsV4 k.octets then v.Error4 k 3 4 (Wire.beBytes 4 (min mtu.val 0xffff))
      else v.Error6 k 2 0 (Wire.beBytes 4 mtu.val)
  | .RouteFailed =>
      IsV4 k.octets ∧ v.Error4 k 3 5 (Wire.beBytes 4 0)
  | .Wrong octet =>
      IsV4 k.octets ∧ v.Error4 k 12 0 [Wire.byte octet.val, 0#u8, 0#u8, 0#u8]
  | .OffRoute =>
      IsV4 k.octets ∧ v.Error4 k 12 0 [16#u8, 0#u8, 0#u8, 0#u8]
  | .Refused =>
      if IsV4 k.octets then v.Error4 k 3 13 (Wire.beBytes 4 0)
      else v.Error6 k 1 1 (Wire.beBytes 4 0)
  | .Redirect _ => False

/-- Abstract link capability and MTU contract for each active port, keeping
forwarding settlement independent of concrete link arena layouts. -/
structure LinkMtuSpec {D R : Type} (ports : List (interface.Port D)) (v : View R) : Prop where
  supports_family : ∀ {p : Nat} {used : interface.Used D} {set : PortSet},
      (ports[p]?).bind (fun pt : interface.Port D => pt.used) = some used → v.At p set →
      ∀ (addr : fictionet_core.addresses.Address) {inst},
        ∃ b, fictionet_layer_link.Link.supports_family inst used.link addr = ok b ∧
          (b = false → (addrOctets addr).length = 16 ∧ ∃ m, set.device.ip_mtu = ok m ∧ m.val < 1280)
  mtu : ∀ {p : Nat} {used : interface.Used D} {set : PortSet},
      (ports[p]?).bind (fun pt : interface.Port D => pt.used) = some used → v.At p set →
      ∀ (addr : fictionet_core.addresses.Address),
        ∃ m : U32, interface.Used.mtu used addr = ok m ∧ ∃ dm, set.device.ip_mtu = ok dm ∧ dm.val = m.val ∧ 68 ≤ m.val

/-- Abstract IPv4 options contract for `Table::find` and `Table::stop`, discharged
once the options semantics modules are wired in. -/
structure SourceRouteSpec {D R : Type} (v : View R) (k : Kept) (seen : header.Seen) : Prop where
  fault_wrong : ∀ octet, seen.fault = some octet → IsV4 k.octets → WrongAt k.octets octet.val
  has_route : ∀ hdr, header.header4 seen.octets = ok hdr → seen.fault = none →
    ∃ b, options.has_route hdr = ok b ∧ (b = false → ∀ a, v.Next k a ↔ a = destination k.octets)
  is_strict : ∀ hdr, header.header4 seen.octets = ok hdr → seen.fault = none →
    options.has_route hdr = ok true →
    ∃ b, options.is_strict hdr = ok b ∧
      (b = true → HasRoute k.octets 137) ∧
      (b = false → ¬ v.Mine k.source (destination k.octets) → ∀ a, v.Next k a ↔ a = destination k.octets)
  next_stop : ∀ (ports : Slice (interface.Port D)) hdr,
    PortsAddrsRel ports.val v →
    header.header4 seen.octets = ok hdr → seen.fault = none →
    options.has_route hdr = ok true → v.Mine k.source (destination k.octets) →
    ∃ addr, table.next_stop ports k.source seen.octets = ok addr ∧
      ∀ a, v.Next k a ↔ a = addrOctets addr

private theorem addrOctets_eq_packets (a : fictionet_core.addresses.Address) :
    addrOctets a = Packets.addrOctets a := by
  cases a <;> rfl

private theorem mem_own_of_has {R : Type} {v : View R} {p : Nat} {a : Octets} {n : Nat}
    (hh : v.Has p a n) : a ∈ v.own p := by
  obtain ⟨set, hat, c, hc, ha, _⟩ := hh
  unfold View.own; rw [hat]
  exact List.mem_map.mpr ⟨c, hc, ha⟩

private theorem seenSpec_dest_len {bytes : Slice U8} {seen : header.Seen}
    (hs : Packets.SeenSpec bytes seen) :
    (addrOctets seen.destination).length = (addrOctets seen.source).length := by
  rcases hs.valid with ⟨a, b, hsa, hsb, _⟩ | ⟨a, b, hsa, hsb, _⟩
  · rw [hsa, hsb, addrOctets_len, addrOctets_len]
  · rw [hsa, hsb, addrOctets_len, addrOctets_len]

private theorem options_nil_iff {w : Option Writer} {later : Bool} {dest last after : Octets} :
    Options w later dest [] last after ↔ last = dest ∧ after = [] := by
  refine ⟨fun h => ?_, fun ⟨hl, ha⟩ => by rw [hl, ha]; exact .none _⟩
  generalize hnil : ([] : Octets) = xs at h
  cases h with
  | none => exact ⟨rfl, rfl⟩
  | ended => cases hnil
  | blank => cases hnil
  | dropped hopt _ _ =>
    have h2 := hopt.1; rw [(List.append_eq_nil_iff.mp hnil.symm).1] at h2; simp at h2
  | wrote hopt _ _ _ _ =>
    have h2 := hopt.1; rw [(List.append_eq_nil_iff.mp hnil.symm).1] at h2; simp at h2
  | route hopt _ _ _ =>
    have h2 := hopt.1; rw [(List.append_eq_nil_iff.mp hnil.symm).1] at h2; simp at h2

private theorem next_eq_dest_of_not_passes {R : Type} {v : View R} {k : Kept}
    (hnp : ¬ k.Passes) (a : Octets) : v.Next k a ↔ a = destination k.octets := by
  unfold View.Next; simp only [hnp, false_and, ↓reduceIte]

private theorem next_eq_dest_of_plain {R : Type} {v : View R} {k : Kept}
    {bytes : Slice U8} {seen : header.Seen} (hs : Packets.SeenSpec bytes seen)
    (hoct : k.octets = seen.octets.val) (hplain : seen.is_plain = true) (a : Octets) :
    v.Next k a ↔ a = destination k.octets := by
  unfold View.Next
  by_cases h : k.Passes ∧ IsV4 k.octets
  · rw [ite_eq_left h]
    have hv4 : IsV4 seen.octets.val := hoct ▸ h.2
    have hhl : headerLength seen.octets.val = 20 := by
      have hp := hs.is_plain_eq
      rw [hplain] at hp; simp only [hv4, ↓reduceIte] at hp
      exact of_decide_eq_true hp.symm
    have hpart : part k.octets 20 (headerLength k.octets - 20) = [] := by
      rw [hoct, hhl]; rfl
    rw [hpart]
    exact ⟨fun ⟨_, ho⟩ => (options_nil_iff.mp ho).1, fun ha => ⟨[], ha ▸ .none _⟩⟩
  · rw [ite_eq_right h]

/-! ## 2. `Table::answerer` and `Table::why_not_for_host` -/

section HostAndOutSpecs

variable {Ports Routes D R : Type}
  {portRoom : room.Room Ports (interface.Port D)}
  {portsIn : Ports → List (interface.Port D)}
  {routeRoom : room.Room Routes RouteBy}
  {routesIn : Routes → List RouteBy}
  {v : View R}

theorem table_answerer_spec (hPorts : Keeps portRoom portsIn) (t : table.Table Ports Routes)
    (hrel : PortsAddrsRel (portsIn t.ports) v) {bytes : Slice U8} {seen : header.Seen}
    (hs : Packets.SeenSpec bytes seen) {k : Kept} {from_ : rules.Origin} (hsrc : k.source = from_)
    (hoct : k.octets = seen.octets.val) :
    ∃ o, table.Table.answerer portRoom routeRoom t from_ seen = ok o ∧
      ∀ me, o = some me →
        v.AnswersEcho k (addrOctets me) ∧ (addrOctets me).length = (source k.octets).length := by
  obtain ⟨ports, hall, hsp, _, _⟩ := Room.all_spec hPorts t.ports
  have hrel' : PortsAddrsRel ports.val v := hsp.symm ▸ hrel
  have hsrc_eq : addrOctets seen.source = source k.octets := by
    rw [hoct, addrOctets_eq_packets]; exact hs.source_eq
  have hdst_eq : addrOctets seen.destination = destination k.octets := by
    rw [hoct, addrOctets_eq_packets]; exact hs.dest_eq
  obtain ⟨bu, hbu, hbuiff⟩ := interface_has_unicast_spec hrel' seen.destination
  unfold table.Table.answerer; rw [hall, bind_ok, hbu, bind_ok]
  cases bu with
  | true =>
    obtain ⟨p, n, hh⟩ := hbuiff.mp rfl
    refine ⟨some seen.destination, rfl, fun me hme => ?_⟩
    obtain rfl := Option.some.inj hme
    exact ⟨hdst_eq ▸ .itself (hdst_eq ▸ hh), (seenSpec_dest_len hs).trans (congrArg List.length hsrc_eq)⟩
  | false =>
    have hnoUni : ∀ p n, ¬ v.Has p (destination k.octets) n := fun p n hh => by
      have ht := hbuiff.mpr ⟨p, n, hdst_eq.symm ▸ hh⟩; cases ht
    have hpick : ∀ (hmany : v.Mine k.source (destination k.octets) ∨ GroupOfRouters (destination k.octets)),
        ∃ o, (match from_ with
          | rules.Origin.Host => table.Table.source_towards portRoom routeRoom t .Host seen.source
          | rules.Origin.Port port => interface.source_for ports port seen.source) = ok o ∧
          ∀ me, o = some me →
            v.AnswersEcho k (addrOctets me) ∧ (addrOctets me).length = (source k.octets).length := by
      intro hmany
      cases from_ with
      | Host =>
        obtain ⟨o, ho, hsp⟩ := table_source_towards_spec hPorts routeRoom t hrel .Host seen.source
        refine ⟨o, ho, fun me hme => ?_⟩
        obtain ⟨hlen, p, n, hh⟩ := hsp me hme
        exact ⟨.ofMany hnoUni hmany (mem_own_of_has hh) (fun port hc => (by rw [hsrc] at hc; cases hc)),
          hlen.trans (congrArg List.length hsrc_eq)⟩
      | Port port =>
        obtain ⟨o, ho, hsp⟩ := interface_source_for_spec hrel' port seen.source
        refine ⟨o, ho, fun me hme => ?_⟩
        obtain ⟨hlen, n, hh⟩ := hsp me hme
        refine ⟨.ofMany hnoUni hmany (mem_own_of_has hh) (fun port' hc => ?_),
          hlen.trans (congrArg List.length hsrc_eq)⟩
        rw [hsrc] at hc; exact congrArg UScalar.val (rules.Origin.Port.inj hc).symm
    obtain ⟨bo, hbo, hboiff⟩ := interface_owns_spec kindsSpec hrel' from_ seen.destination
    simp only [Bool.false_eq_true, ↓reduceIte, hbo, bind_ok]
    cases bo with
    | true => exact hpick (Or.inl (hsrc.symm ▸ hdst_eq ▸ hboiff.mp rfl))
    | false =>
      obtain ⟨bg, hbg, hbgiff⟩ := Packets.is_group_of_routers_spec seen.destination
      simp only [Bool.false_eq_true, ↓reduceIte, hbg, bind_ok]
      cases bg with
      | true => exact hpick (Or.inr (hdst_eq ▸ (addrOctets_eq_packets seen.destination ▸ hbgiff.mp rfl)))
      | false => exact ⟨none, rfl, fun _ h => (by cases h)⟩

theorem table_why_not_for_host_spec (hPorts : Keeps portRoom portsIn)
    (t : table.Table Ports Routes) (hrel : PortsAddrsRel (portsIn t.ports) v)
    {bytes : Slice U8} {seen : header.Seen} (hs : Packets.SeenSpec bytes seen)
    {k : Kept} {from_ : rules.Origin} (hsrc : k.source = from_) (hoct : k.octets = seen.octets.val)
    (is_made : Bool) :
    ∃ o, table.Table.why_not_for_host portRoom routeRoom t from_ is_made seen = ok o ∧
      (o = none → t.has_net = true) ∧
      (∀ fate, o = some fate →
        (∃ e, fate = .Drop e) ∨
        ∃ me, fate = .Answer me ∧ is_made = false ∧ header.is_echo_request seen = ok true ∧
          v.AnswersEcho k (addrOctets me) ∧ (addrOctets me).length = (source k.octets).length) := by
  unfold table.Table.why_not_for_host
  cases is_made with
  | true =>
    cases hnet : t.has_net with
    | true => exact ⟨none, rfl, fun _ => rfl, fun _ h => (by cases h)⟩
    | false => exact ⟨some (.Drop .NoPort), rfl, fun h => (by cases h), fun _ h => Or.inl ⟨.NoPort, (Option.some.inj h).symm⟩⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨be, hbe, _⟩ := Library.ok_of_spec (Messages.is_echo_request_semantic hs)
    rw [hbe, bind_ok]
    cases be with
    | false =>
      cases hnet : t.has_net with
      | true => exact ⟨none, rfl, fun _ => rfl, fun _ h => (by cases h)⟩
      | false => exact ⟨some (.Drop .NoPort), rfl, fun h => (by cases h), fun _ h => Or.inl ⟨.NoPort, (Option.some.inj h).symm⟩⟩
    | true =>
      simp only [↓reduceIte]
      obtain ⟨bu, hbu, _⟩ := Packets.is_unicast_spec seen.source
      rw [hbu, bind_ok]
      cases bu with
      | false =>
        exact ⟨some (.Drop .Unrouted), rfl, fun h => (by cases h),
          fun _ h => Or.inl ⟨.Unrouted, (Option.some.inj h).symm⟩⟩
      | true =>
        simp only [↓reduceIte]
        obtain ⟨ob, hob, _, _⟩ := table_broadcast_port_spec kindsSpec hPorts routeRoom t hrel seen.source
        rw [hob, bind_ok]
        split
        · exact ⟨some (.Drop .Unrouted), rfl, fun h => (by cases h),
            fun _ h => Or.inl ⟨.Unrouted, (Option.some.inj h).symm⟩⟩
        · obtain ⟨o, ho, hsp⟩ := table_answerer_spec hPorts t hrel hs hsrc hoct
          rw [ho, bind_ok]
          cases o with
          | some me =>
            obtain ⟨hans, hlen⟩ := hsp me rfl
            exact ⟨some (.Answer me), rfl, fun h => (by cases h),
              fun _ h => Or.inr ⟨me, (Option.some.inj h).symm, trivial, trivial, hans, hlen⟩⟩
          | none =>
            cases hnet : t.has_net with
            | true => exact ⟨none, rfl, fun _ => rfl, fun _ h => (by cases h)⟩
            | false => exact ⟨some (.Drop .NoPort), rfl, fun h => (by cases h), fun _ h => Or.inl ⟨.NoPort, (Option.some.inj h).symm⟩⟩

/-! ## 3. `Table::why_not_out` and `Table::settle` -/

theorem table_why_not_out_spec (hPorts : Keeps portRoom portsIn)
    (t : table.Table Ports Routes) (hrel : PortsAddrsRel (portsIn t.ports) v)
    (hlink : LinkMtuSpec (portsIn t.ports) v)
    {bytes : Slice U8} {seen : header.Seen} (hs : Packets.SeenSpec bytes seen)
    {k : Kept} {stop : Octets} {found hop : rules.Hop}
    (hstage : k.stage = .goes stop found hop) (hoct : k.octets = seen.octets.val)
    (arrival : Option Usize) (harr : ∀ arr, arrival = some arr → k.source = .Port arr)
    (port : Usize) (address : fictionet_core.addresses.Address)
    (hout : Out hop port.val (addrOctets address)) :
    ∃ o, table.Table.why_not_out portRoom routeRoom t arrival seen port address = ok o ∧
      (o = none →
        (∃ mtu, v.GoesBy k port.val mtu ∧
          (k.octets.length ≤ mtu ∨ (IsV4 k.octets ∧ pair k.octets 6 / 0x4000 % 2 = 0 ∧ Packets.CutsHaveOffsets k.octets mtu))) ∧
        (∀ arr, arrival = some arr → StaysOnLink k hop ∧ 2 ≤ seen.hops.val)) ∧
      (∀ fate, o = some fate →
        (∃ e, fate = .Drop e) ∨ (∃ e r, fate = .Tell e r ∧ ReportError v k r)) := by
  obtain ⟨o, ho, hsome, _⟩ := table_port_spec hPorts routeRoom t hrel port
  unfold table.Table.why_not_out; rw [ho, bind_ok]
  cases o with
  | none =>
    exact ⟨some (.Drop .NoPort), rfl, fun h => (by cases h),
      fun _ h => Or.inl ⟨.NoPort, (Option.some.inj h).symm⟩⟩
  | some used =>
    obtain ⟨ports, _, hsp, hport_eq⟩ := Table.port_spec hPorts routeRoom t port
    have hu : ((portsIn t.ports)[port.val]?).bind (fun pt : interface.Port D => pt.used) = some used := by
      rw [hport_eq, Effect.Interface.at_ok] at ho
      have hget := Library.ok_inj ho; rwa [hsp] at hget
    obtain ⟨set, hat, _⟩ := hsome used rfl
    have hfam := Packets.same_family_spec address seen.destination
    dsimp only; rw [hfam, bind_ok]
    by_cases hfl : (addrOctets address).length = (addrOctets seen.destination).length
    · have hfd : decide ((Packets.addrOctets address).length = (Packets.addrOctets seen.destination).length) = true := by
        rw [← addrOctets_eq_packets, ← addrOctets_eq_packets]; exact decide_eq_true hfl
      simp only [hfd, ↓reduceIte]
      have htail : ∀ (harr_ok : ∀ arr, arrival = some arr → StaysOnLink k hop ∧ 2 ≤ seen.hops.val)
          {inst},
          ∃ res,
            (do
              let b1 ← fictionet_layer_link.Link.supports_family inst used.link address
              if b1 then
                let mtu ← interface.Used.mtu used address
                let i := Slice.len seen.octets
                let i1 ← lift (UScalar.cast .Usize mtu)
                if i > i1 then
                  let b2 ← header.may_be_cut seen.octets
                  if b2 then
                    let b3 ← cuts.have_offsets seen.octets mtu
                    if b3 then ok none
                    else ok (some (table.Fate.Drop table.End.TooBig))
                  else ok (some (table.Fate.Tell table.End.TooBig (message.Report.TooBig mtu)))
                else ok none
              else ok (some (table.Fate.Tell table.End.Unrouted message.Report.NoRoute))) = ok res ∧
            (res = none →
              (∃ mtu, v.GoesBy k port.val mtu ∧
                (k.octets.length ≤ mtu ∨ (IsV4 k.octets ∧ pair k.octets 6 / 0x4000 % 2 = 0 ∧ Packets.CutsHaveOffsets k.octets mtu))) ∧
              (∀ arr, arrival = some arr → StaysOnLink k hop ∧ 2 ≤ seen.hops.val)) ∧
            (∀ fate, res = some fate →
              (∃ e, fate = .Drop e) ∨ (∃ e r, fate = .Tell e r ∧ ReportError v k r)) := by
        intro harr_ok inst
        obtain ⟨bs, hbs, hbsp⟩ := hlink.supports_family hu hat address (inst := inst)
        rw [hbs, bind_ok]
        cases bs with
        | false =>
          obtain ⟨h16, m, hm, hsmall⟩ := hbsp rfl
          have hnv4 : ¬ IsV4 k.octets := by
            intro hv4; have h4 := hs.is_v4_iff.mp (hoct ▸ hv4)
            have hdl := seenSpec_dest_len hs; rw [addrOctets_eq_packets seen.source] at hdl; omega
          have hgoes : v.GoesBy k port.val m.val := ⟨stop, found, hop, addrOctets address, set, m, hstage, hout, hat, hm, rfl⟩
          refine ⟨some (.Tell .Unrouted .NoRoute), (by simp only [Bool.false_eq_true, ↓reduceIte]),
            fun h => (by cases h), fun _ h => Or.inr ⟨.Unrouted, .NoRoute, (Option.some.inj h).symm, ?_⟩⟩
          simp only [ReportError, hnv4, ↓reduceIte]; exact .noLink hgoes hsmall
        | true =>
          obtain ⟨mtu, hmtu, dm, hdm, hdmv, hmtu68⟩ := hlink.mtu hu hat address
          have h20 := RouterProofs.Effect.Header.validSeen_len_ge20 hs.valid
          obtain ⟨bc, hbc, hbciff⟩ := Packets.may_be_cut_semantic seen.octets (by omega)
          have hgoes : v.GoesBy k port.val mtu.val :=
            ⟨stop, found, hop, addrOctets address, set, dm, hstage, hout, hat, hdm, hdmv⟩
          have hcast : (UScalar.cast .Usize mtu : Usize).val = mtu.val := by
            have h1 : mtu.val < 2 ^ 32 := mtu.hBounds
            have h2 : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
              cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]
            rw [UScalar.cast_val_eq]
            exact Nat.mod_eq_of_lt (by omega)
          simp only [↓reduceIte, hmtu, bind_ok, lift]
          by_cases hgt : Slice.len seen.octets > UScalar.cast .Usize mtu
          · have hgt_nat : mtu.val < k.octets.length := by
              have h2 : (UScalar.cast .Usize mtu).val < (Slice.len seen.octets).val := hgt
              rw [hcast, Slice.len_val] at h2; rw [hoct]; exact h2
            simp only [hgt, ↓reduceIte, hbc, bind_ok]
            cases bc with
            | false =>
              refine ⟨some (.Tell .TooBig (.TooBig mtu)), (by simp only [Bool.false_eq_true, ↓reduceIte]),
                fun h => (by cases h), fun _ h => Or.inr ⟨.TooBig, .TooBig mtu, (Option.some.inj h).symm, ?_⟩⟩
              simp only [ReportError]
              by_cases hv4 : IsV4 k.octets
              · simp only [hv4, ↓reduceIte]
                have hwhole : pair k.octets 6 / 0x4000 % 2 = 1 := by
                  have hne0 : pair k.octets 6 / 0x4000 % 2 ≠ 0 := fun h0 => by
                    have ht := hbciff.mpr ⟨hoct ▸ hv4, hoct ▸ h0⟩; cases ht
                  omega
                exact .tooBig hgoes hgt_nat hwhole
              · simp only [hv4, ↓reduceIte]; exact .tooBig hgoes hgt_nat
            | true =>
              obtain ⟨hv4_s, hdf_s⟩ := hbciff.mp rfl
              obtain ⟨b3, hb3, hb3iff⟩ := Packets.cuts_have_offsets_semantic seen.octets mtu hv4_s hmtu68
                (by show mtu.val < seen.octets.val.length; rw [← hoct]; exact hgt_nat)
              simp only [↓reduceIte, hb3, bind_ok]
              cases b3 with
              | false =>
                exact ⟨some (.Drop .TooBig), (by simp only [Bool.false_eq_true, ↓reduceIte]),
                  fun h => (by cases h), fun _ h => Or.inl ⟨.TooBig, (Option.some.inj h).symm⟩⟩
              | true =>
                exact ⟨none, (by simp only [↓reduceIte]),
                  fun _ => ⟨⟨mtu.val, hgoes, Or.inr ⟨hoct.symm ▸ hv4_s, hoct.symm ▸ hdf_s, hoct.symm ▸ hb3iff.mp rfl⟩⟩, harr_ok⟩,
                  fun _ h => (by cases h)⟩
          · refine ⟨none, (by simp only [hgt, ↓reduceIte]),
              fun _ => ⟨⟨mtu.val, hgoes, Or.inl ?_⟩, harr_ok⟩, fun _ h => (by cases h)⟩
            have hle : (Slice.len seen.octets).val ≤ (UScalar.cast .Usize mtu).val := by scalar_tac
            rw [Slice.len_val, hcast] at hle; rw [hoct]; exact hle
      cases arrival with
      | none => exact htail (fun _ h => (by cases h))
      | some arrival1 =>
        obtain ⟨bu, hbu, _⟩ := Packets.is_unicast_spec seen.source
        dsimp only; rw [hbu, bind_ok]
        cases bu with
        | false =>
          exact ⟨some (.Drop .Unrouted), rfl, fun h => (by cases h),
            fun _ h => Or.inl ⟨.Unrouted, (Option.some.inj h).symm⟩⟩
        | true =>
          simp only [↓reduceIte]
          obtain ⟨ob, hob, _, _⟩ := table_broadcast_port_spec kindsSpec hPorts routeRoom t hrel seen.source
          rw [hob, bind_ok]
          by_cases hb2 : core.option.Option.is_some ob
          · exact ⟨some (.Drop .Unrouted), (by rw [ite_eq_left hb2]), fun h => (by cases h),
              fun _ h => Or.inl ⟨.Unrouted, (Option.some.inj h).symm⟩⟩
          · rw [ite_eq_right hb2]
            by_cases hhops : seen.hops <= 1#u8
            · obtain ⟨mtu, _, dm, hdm, hdmv, _⟩ := hlink.mtu hu hat address
              have hgoes : v.GoesBy k port.val mtu.val :=
                ⟨stop, found, hop, addrOctets address, set, dm, hstage, hout, hat, hdm, hdmv⟩
              have hle1 : seen.hops.val ≤ 1 := by scalar_tac
              refine ⟨some (.Tell .Expired .OutOfHops), (by rw [ite_eq_left hhops]), fun h => (by cases h),
                fun _ h => Or.inr ⟨.Expired, .OutOfHops, (Option.some.inj h).symm, ?_⟩⟩
              simp only [ReportError]; have hheq := hs.hops_eq
              by_cases hv4 : IsV4 k.octets
              · simp only [hv4, ↓reduceIte]; rw [hoct] at hv4; simp only [hv4, ↓reduceIte] at hheq
                exact .outOfHops hgoes (by rw [hoct]; omega)
              · simp only [hv4, ↓reduceIte]; rw [hoct] at hv4; simp only [hv4, ↓reduceIte] at hheq
                exact .outOfHops hgoes (by rw [hoct]; omega)
            · rw [ite_eq_right hhops]
              have hge2 : 2 ≤ seen.hops.val := by scalar_tac
              obtain ⟨b3, hb3, hb3iff⟩ := kindsSpec.is_v4 seen.source
              obtain ⟨b4, hb4, hb4iff⟩ := kindsSpec.is_link_local seen.destination
              rw [hb3, bind_ok, hb4, bind_ok]
              by_cases hc1 : ((arrival1 != port) || b3) && b4
              · exact ⟨some (.Drop .Unrouted), (by rw [ite_eq_left hc1]), fun h => (by cases h),
                  fun _ h => Or.inl ⟨.Unrouted, (Option.some.inj h).symm⟩⟩
              · rw [ite_eq_right hc1]
                obtain ⟨b5, hb5, hb5iff⟩ := kindsSpec.is_link_local seen.source
                rw [hb5, bind_ok]
                by_cases hc2 : ((arrival1 != port) || b3) && b5
                · rw [ite_eq_left hc2]
                  cases hsrc_v : seen.source with
                  | V4 _ =>
                    exact ⟨some (.Drop .Unrouted), rfl, fun h => (by cases h),
                      fun _ h => Or.inl ⟨.Unrouted, (Option.some.inj h).symm⟩⟩
                  | V6 _ =>
                    obtain ⟨mtu, _, dm, hdm, hdmv, _⟩ := hlink.mtu hu hat address
                    have hgoes : v.GoesBy k port.val mtu.val :=
                      ⟨stop, found, hop, addrOctets address, set, dm, hstage, hout, hat, hdm, hdmv⟩
                    have hb5t : b5 = true := by simp only [Bool.and_eq_true] at hc2; exact hc2.2
                    have hll : LinkLocal (source k.octets) := by
                      have h1 := hb5iff.mp hb5t
                      rw [hoct, ← hs.source_eq, ← addrOctets_eq_packets]; exact h1
                    have hnv4 : ¬ IsV4 k.octets := by
                      intro hv4; have h4 := hs.is_v4_iff.mp (hoct ▸ hv4)
                      rw [hsrc_v, Packets.addrOctets_len_v6] at h4; omega
                    refine ⟨some (.Tell .Unrouted .StaysOnLink), rfl, fun h => (by cases h),
                      fun _ h => Or.inr ⟨.Unrouted, .StaysOnLink, (Option.some.inj h).symm, hnv4, .staysOnLink hgoes hll⟩⟩
                · rw [ite_eq_right hc2]
                  refine htail (fun arr ha => ?_)
                  obtain rfl := Option.some.inj ha
                  refine ⟨?_, hge2⟩
                  intro hll
                  have hstay : ¬ ((arrival1 != port) || b3) = true := by
                    rcases hll with hlls | hlld
                    · have hb5t : b5 = true := hb5iff.mpr (by rw [addrOctets_eq_packets, hs.source_eq, ← hoct]; exact hlls)
                      intro h1; exact hc2 (by simp only [h1, hb5t, Bool.and_self])
                    · have hb4t : b4 = true := hb4iff.mpr (by rw [addrOctets_eq_packets, hs.dest_eq, ← hoct]; exact hlld)
                      intro h1; exact hc1 (by simp only [h1, hb4t, Bool.and_self])
                  have heq_p : arrival1 = port := by
                    by_contra hne
                    have hbn : (arrival1 != port) = true := bne_iff_ne.mpr hne
                    exact hstay (by rw [hbn, Bool.true_or])
                  have hb3f : b3 = false := by
                    cases b3 with | false => rfl | true => exact (hstay (by simp only [Bool.or_true])).elim
                  have hnv4 : ¬ IsV4 k.octets := fun hv4 => by
                    have h4 := hs.is_v4_iff.mp (hoct ▸ hv4)
                    have ht := hb3iff.mpr ((congrArg List.length (addrOctets_eq_packets seen.source)).trans h4)
                    rw [hb3f] at ht; cases ht
                  exact ⟨hnv4, arrival1, addrOctets address, harr arrival1 rfl, heq_p ▸ hout⟩
    · have hfd : decide ((Packets.addrOctets address).length = (Packets.addrOctets seen.destination).length) = false := by
        rw [← addrOctets_eq_packets, ← addrOctets_eq_packets]; exact decide_eq_false hfl
      exact ⟨some (.Drop .NoPort), (by simp only [hfd, Bool.false_eq_true, ↓reduceIte]),
        fun h => (by cases h), fun _ h => Or.inl ⟨.NoPort, (Option.some.inj h).symm⟩⟩

theorem table_settle_spec (hPorts : Keeps portRoom portsIn)
    (t : table.Table Ports Routes) (hrel : PortsAddrsRel (portsIn t.ports) v)
    (hlink : LinkMtuSpec (portsIn t.ports) v)
    {bytes : Slice U8} {seen : header.Seen} (hs : Packets.SeenSpec bytes seen)
    {k : Kept} {from_ : rules.Origin} {is_made : Bool} (hsrc : k.source = from_) (hmade : k.made = is_made)
    (hoct : k.octets = seen.octets.val)
    (found : table.Found) (hop : rules.Hop)
    (hstage : k.stage = .goes (addrOctets found.stop) found.hop hop) :
    ∃ fate, table.Table.settle portRoom routeRoom t from_ is_made seen found hop = ok fate ∧
      match fate with
      | .Pass held =>
          held = { is_made, stop := found.stop, found := found.hop, hop, sent := 0#usize, is_asked := false } ∧
          (hop = .Host → t.has_net = true) ∧
          (∀ port ip, hop = .Port port ip →
            (∃ mtu, v.GoesBy k port.val mtu ∧
              (k.octets.length ≤ mtu ∨ (IsV4 k.octets ∧ pair k.octets 6 / 0x4000 % 2 = 0 ∧ Packets.CutsHaveOffsets k.octets mtu))) ∧
            (k.Passes → StaysOnLink k hop ∧ 2 ≤ seen.hops.val))
      | .Answer me =>
          hop = .Host ∧ is_made = false ∧ header.is_echo_request seen = ok true ∧
          v.AnswersEcho k (addrOctets me) ∧ (addrOctets me).length = (source k.octets).length
      | .Tell _ r => ReportError v k r
      | .Drop _ => True := by
  unfold table.Table.settle
  cases hop with
  | Host =>
    obtain ⟨why, hwhy, hnone, hsome⟩ := table_why_not_for_host_spec hPorts t hrel hs hsrc hoct is_made
    rw [hwhy, bind_ok]
    cases why with
    | none =>
      exact ⟨_, rfl, rfl, fun _ => hnone rfl, fun _ _ h => (by cases h)⟩
    | some fate =>
      rcases hsome fate rfl with ⟨e, rfl⟩ | ⟨me, rfl, hm, hec, hans, hlen⟩
      · exact ⟨.Drop e, rfl, trivial⟩
      · exact ⟨.Answer me, rfl, rfl, hm, hec, hans, hlen⟩
  | Port port ip =>
    have hout : Out (.Port port ip) port.val (addrOctets ip) :=
      ⟨port, ip, rfl, rfl, by cases ip <;> rfl⟩
    let held0 : memory.Held :=
      { is_made, stop := found.stop, found := found.hop, hop := .Port port ip, sent := 0#usize, is_asked := false }
    have hfinish : ∀ (arr : Option Usize) (harr : ∀ x, arr = some x → k.source = .Port x)
        (hpass : k.Passes → ∃ x, arr = some x),
        ∃ fate,
          (do
            let why ← table.Table.why_not_out portRoom routeRoom t arr seen port ip
            match why with
            | none => ok (table.Fate.Pass held0)
            | some fate => ok fate) = ok fate ∧
          match fate with
          | .Pass held =>
              held = held0 ∧
              (rules.Hop.Port port ip = .Host → t.has_net = true) ∧
              (∀ p' ip', rules.Hop.Port port ip = .Port p' ip' →
                (∃ mtu, v.GoesBy k p'.val mtu ∧
                  (k.octets.length ≤ mtu ∨ (IsV4 k.octets ∧ pair k.octets 6 / 0x4000 % 2 = 0 ∧ Packets.CutsHaveOffsets k.octets mtu))) ∧
                (k.Passes → StaysOnLink k (.Port port ip) ∧ 2 ≤ seen.hops.val))
          | .Answer me =>
              rules.Hop.Port port ip = .Host ∧ is_made = false ∧ header.is_echo_request seen = ok true ∧
              v.AnswersEcho k (addrOctets me) ∧ (addrOctets me).length = (source k.octets).length
          | .Tell _ r => ReportError v k r
          | .Drop _ => True := by
      intro arr harr hpass
      obtain ⟨why, hwhy, hnone, hsome⟩ :=
        table_why_not_out_spec hPorts t hrel hlink hs hstage hoct arr harr port ip hout
      rw [hwhy, bind_ok]
      cases why with
      | none =>
        obtain ⟨hgoes, hstay⟩ := hnone rfl
        refine ⟨_, rfl, rfl, fun h => (by cases h), fun p' ip' heq => ?_⟩
        obtain ⟨rfl, rfl⟩ := rules.Hop.Port.inj heq
        exact ⟨hgoes, fun hp => (by obtain ⟨x, hx⟩ := hpass hp; exact hstay x hx)⟩
      | some fate =>
        rcases hsome fate rfl with ⟨e, rfl⟩ | ⟨e, r, rfl, herr⟩
        · exact ⟨.Drop e, rfl, trivial⟩
        · exact ⟨.Tell e r, rfl, herr⟩
    cases from_ with
    | Host =>
      dsimp only
      exact hfinish none (fun _ h => (by cases h)) (fun hp => (hp.2 hsrc).elim)
    | Port arrival =>
      cases is_made with
      | true =>
        dsimp only; rw [ite_eq_left rfl]
        exact hfinish none (fun _ h => (by cases h)) (fun hp => (by have := hp.1; rw [hmade] at this; cases this))
      | false =>
        dsimp only; rw [ite_eq_right Bool.false_ne_true]
        exact hfinish (some arrival) (fun _ h => Option.some.inj h ▸ hsrc) (fun _ => ⟨arrival, rfl⟩)

/-! ## 4. `Table::find` -/

private theorem find_from_stop_spec (hPorts : Keeps portRoom portsIn)
    (hRoutes : Keeps routeRoom routesIn) (t : table.Table Ports Routes)
    (hrel : PortsAddrsRel (portsIn t.ports) v) (hroutes : RouterProofs.Routes.RoutesIndexed v.routes (routesIn t.routes) t.index)
    (htime : t.now = v.now)
    {k : Kept} {from_ : rules.Origin} {is_made : Bool} (hsrc : k.source = from_) (hmade : k.made = is_made) (hstage : k.stage = .seen)
    (st : table.Stop)
    (hnext : ∀ a, v.Next k a ↔ a = addrOctets st.address)
    (hstrict : st.is_strict = true → HasRoute k.octets 137)
    (hfol : st.is_followed = true → IsV4 k.octets ∧ addrOctets st.address ≠ destination k.octets) :
    ∃ res : core.result.Result table.Found table.Fate,
      Std.bind (table.Table.way portRoom routeRoom t from_ is_made st.address) (fun w =>
        match w with
        | table.Way.Hop hop =>
          Std.bind (table.leads_to hop st.address) fun b =>
            if (st.is_strict && st.is_followed) && (¬ b) then
              Std.bind (table.Stop.unreached st) fun f => ok (core.result.Result.Err f)
            else ok (core.result.Result.Ok ({ stop := st.address, hop } : table.Found))
        | table.Way.NoRoute =>
          Std.bind (table.Stop.unreached st) fun f => ok (core.result.Result.Err f)
        | table.Way.Never =>
          ok (core.result.Result.Err (table.Fate.Drop table.End.Unrouted))) = ok res ∧
      match res with
      | .Ok f =>
          v.Next k (addrOctets f.stop) ∧ v.Way k.source k.made (addrOctets f.stop) f.hop
      | .Err (.Drop _) => True
      | .Err (.Tell _ r) => ReportError v k r
      | .Err _ => False := by
  obtain ⟨w, hw, hhop, hnr⟩ :=
    table_way_spec hPorts hRoutes t hrel hroutes htime from_ is_made st.address
  rw [hw, bind_ok]
  cases w with
  | Hop hop =>
    obtain ⟨b, hb, hbiff⟩ := Way.table_leads_to_spec hop st.address
    have hway : v.Way k.source k.made (addrOctets st.address) hop := hsrc ▸ hmade ▸ hhop hop rfl
    dsimp only; rw [hb, bind_ok]
    by_cases hc : (st.is_strict && st.is_followed) && (¬ b)
    · have hst : st.is_strict = true := by simp only [Bool.and_eq_true] at hc; exact hc.1.1
      have hfl : st.is_followed = true := by simp only [Bool.and_eq_true] at hc; exact hc.1.2
      have hbf : b = false := by cases b with | false => rfl | true => simp at hc
      obtain ⟨hv4, hneq⟩ := hfol hfl
      have hnot_to : ¬ (hop = .Host ∨ ∃ p, Out hop p (addrOctets st.address)) := fun h => by
        have ht := hbiff.mpr h; rw [hbf] at ht; cases ht
      cases hop with
      | Host => exact (hnot_to (Or.inl rfl)).elim
      | Port p ip =>
        have hne_ip : octetsOf ip ≠ addrOctets st.address := fun heq =>
          hnot_to (Or.inr ⟨p.val, p, ip, rfl, rfl, heq⟩)
        refine ⟨.Err (.Tell .Unrouted .RouteFailed),
          (by rw [ite_eq_left hc, Table.stop_unreached_eq, bind_ok, hfl]; rfl), hv4, ?_⟩
        exact .routeFailed hstage ((hnext _).mpr rfl) hneq
          (Or.inr ⟨hstrict hst, p.val, .Port p ip, octetsOf ip, hway, ⟨p, ip, rfl, rfl, rfl⟩, hne_ip⟩)
    · exact ⟨.Ok { stop := st.address, hop }, (by rw [ite_eq_right hc]), (hnext _).mpr rfl, hway⟩
  | NoRoute =>
    dsimp only; rw [Table.stop_unreached_eq, bind_ok]
    have hnoWay : ∀ hop, ¬ v.Way k.source k.made (addrOctets st.address) hop :=
      fun hop => hsrc ▸ hmade ▸ hnr rfl hop
    cases hfl : st.is_followed with
    | true =>
      obtain ⟨hv4, hneq⟩ := hfol hfl
      exact ⟨.Err (.Tell .Unrouted .RouteFailed), rfl, hv4,
        .routeFailed hstage ((hnext _).mpr rfl) hneq (Or.inl hnoWay)⟩
    | false =>
      have hlost : v.Lost k := ⟨hstage, fun a hop hna => by rw [(hnext a).mp hna]; exact hnoWay hop⟩
      refine ⟨.Err (.Tell .Unrouted .NoRoute), rfl, ?_⟩
      simp only [ReportError]
      by_cases hv4 : IsV4 k.octets
      · simp only [hv4, ↓reduceIte]; exact .noRoute hlost
      · simp only [hv4, ↓reduceIte]; exact .noRoute hlost
  | Never => exact ⟨.Err (.Drop .Unrouted), rfl, trivial⟩

theorem table_find_spec (hPorts : Keeps portRoom portsIn)
    (hRoutes : Keeps routeRoom routesIn) (t : table.Table Ports Routes)
    (hrel : PortsAddrsRel (portsIn t.ports) v) (hroutes : RouterProofs.Routes.RoutesIndexed v.routes (routesIn t.routes) t.index)
    (htime : t.now = v.now)
    {bytes : Slice U8} {seen : header.Seen} (hs : Packets.SeenSpec bytes seen)
    {k : Kept} {from_ : rules.Origin} {is_made : Bool} (hsrc : k.source = from_) (hmade : k.made = is_made)
    (hoct : k.octets = seen.octets.val) (hstage : k.stage = .seen)
    (hsr : SourceRouteSpec (D := D) v k seen) :
    ∃ res : core.result.Result table.Found table.Fate,
      table.Table.find portRoom routeRoom t from_ is_made seen = ok res ∧
      match res with
      | .Ok f =>
          v.Next k (addrOctets f.stop) ∧ v.Way k.source k.made (addrOctets f.stop) f.hop
      | .Err (.Drop _) => True
      | .Err (.Tell _ r) => ReportError v k r
      | .Err _ => False := by
  have hdst_eq : addrOctets seen.destination = destination k.octets := by
    rw [hoct, addrOctets_eq_packets]; exact hs.dest_eq
  have hwrong : ∀ octet, seen.fault = some octet → ReportError v k (.Wrong octet) := fun octet hf => by
    by_cases hv4 : IsV4 k.octets
    · exact ⟨hv4, .wrongOption hstage (hsr.fault_wrong octet hf hv4)⟩
    · have hn := hs.v6_fault_none (hoct ▸ hv4); rw [hn] at hf; cases hf
  unfold table.Table.find
  cases from_ with
  | Host =>
    cases hf : seen.fault with
    | some octet => exact ⟨.Err (.Tell .Malformed (.Wrong octet)), rfl, hwrong octet hf⟩
    | none =>
      dsimp only; rw [Table.stop_at_eq, bind_ok]
      exact find_from_stop_spec hPorts hRoutes t hrel hroutes htime hsrc hmade hstage _
        (fun a => (next_eq_dest_of_not_passes (fun hp => hp.2 hsrc) a).trans (by rw [hdst_eq]))
        (fun h => (by cases h)) (fun h => (by cases h))
  | Port p =>
    cases hm : is_made with
    | true =>
      dsimp only; simp only [↓reduceIte]
      cases hf : seen.fault with
      | some octet => exact ⟨.Err (.Tell .Malformed (.Wrong octet)), rfl, hwrong octet hf⟩
      | none =>
        dsimp only; rw [Table.stop_at_eq, bind_ok]
        exact find_from_stop_spec hPorts hRoutes t hrel hroutes htime hsrc (hmade.trans hm) hstage _
          (fun a => (next_eq_dest_of_not_passes (fun hp => (by have := hp.1; rw [hmade, hm] at this; cases this)) a).trans
            (by rw [hdst_eq]))
          (fun h => (by cases h)) (fun h => (by cases h))
    | false =>
      dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨ports, hall, hsp, _, _⟩ := Room.all_spec hPorts t.ports
      have hrel' : PortsAddrsRel ports.val v := hsp.symm ▸ hrel
      obtain ⟨owns, howns, _⟩ := interface_owns_spec kindsSpec hrel' (.Port p) seen.source
      rw [hall, bind_ok, howns, bind_ok]
      cases owns with
      | true => exact ⟨.Err (.Drop .Unrouted), rfl, trivial⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hf : seen.fault with
        | some octet => exact ⟨.Err (.Tell .Malformed (.Wrong octet)), rfl, hwrong octet hf⟩
        | none =>
          have hpasses : k.Passes := ⟨hmade.trans hm, fun h => (by rw [hsrc] at h; cases h)⟩
          have hstop_spec : ∃ r : core.result.Result table.Stop table.Fate,
              table.Table.stop portRoom routeRoom t (.Port p) seen = ok r ∧
              match r with
              | .Ok st =>
                  (∀ a, v.Next k a ↔ a = addrOctets st.address) ∧
                  (st.is_strict = true → HasRoute k.octets 137) ∧
                  (st.is_followed = true → IsV4 k.octets ∧ addrOctets st.address ≠ destination k.octets)
              | .Err (.Tell _ rep) => ReportError v k rep
              | .Err _ => False := by
            unfold table.Table.stop; rw [hall, bind_ok]
            cases hp : seen.is_plain with
            | true =>
              refine ⟨.Ok { address := seen.destination, is_strict := false, is_followed := false },
                (by simp only [↓reduceIte, Table.stop_at_eq, bind_ok]),
                fun a => (next_eq_dest_of_plain hs hoct hp a).trans (by rw [hdst_eq]),
                fun h => (by cases h), fun h => (by cases h)⟩
            | false =>
              have hv4 : IsV4 k.octets := by
                by_contra hnv4; have hp' := hs.is_plain_eq
                simp only [hoct ▸ hnv4, ↓reduceIte] at hp'; rw [hp] at hp'; cases hp'
              have h20 := RouterProofs.Effect.Header.validSeen_len_ge20 hs.valid
              have hhl_le : headerLength seen.octets.val ≤ seen.octets.length := by
                have hw := hs.whole; simp only [Whole, hoct ▸ hv4, ↓reduceIte] at hw; exact hw.2.1
              obtain ⟨hdr, hhdr, _⟩ := Library.ok_of_spec (Packets.header4_eq seen.octets (by omega) (hoct ▸ hv4) hhl_le)
              obtain ⟨hasR, hhas, hhas_f⟩ := hsr.has_route hdr hhdr hf
              simp only [Bool.false_eq_true, ↓reduceIte, hhdr, bind_ok, hhas]
              cases hasR with
              | false =>
                refine ⟨.Ok { address := seen.destination, is_strict := false, is_followed := false },
                  (by simp only [Bool.false_eq_true, ↓reduceIte, Table.stop_at_eq, bind_ok]),
                  fun a => (hhas_f rfl a).trans (by rw [hdst_eq]),
                  fun h => (by cases h), fun h => (by cases h)⟩
              | true =>
                obtain ⟨isS, hstr, hstr_t, hstr_f⟩ := hsr.is_strict hdr hhdr hf hhas
                obtain ⟨bo, hbo, hboiff⟩ := interface_owns_spec kindsSpec hrel' (.Port p) seen.destination
                simp only [↓reduceIte, hstr, bind_ok, hbo]
                cases bo with
                | true =>
                  have hmine : v.Mine k.source (destination k.octets) := hsrc.symm ▸ hdst_eq ▸ hboiff.mp rfl
                  obtain ⟨addr, hns, hnext_a⟩ := hsr.next_stop ports hdr hrel' hhdr hf hhas hmine
                  rw [hsrc] at hns
                  obtain ⟨eq, heq, heqiff⟩ := kindsSpec.same addr seen.destination
                  refine ⟨.Ok { address := addr, is_strict := isS, is_followed := ¬ eq },
                    (by simp only [↓reduceIte, hns, bind_ok, heq]), hnext_a, hstr_t, fun hnf => ⟨hv4, ?_⟩⟩
                  intro heqa; have heqt := heqiff.mpr (heqa.trans hdst_eq.symm)
                  rw [heqt] at hnf; simp at hnf
                | false =>
                  have hnmine : ¬ v.Mine k.source (destination k.octets) := fun hm' => by
                    have ht := hboiff.mpr (hsrc ▸ hdst_eq.symm ▸ hm'); cases ht
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  cases isS with
                  | true =>
                    exact ⟨.Err (.Tell .Unrouted .OffRoute), rfl, hv4,
                      .offRoute hstage hpasses (hstr_t rfl) hnmine⟩
                  | false =>
                    refine ⟨.Ok { address := seen.destination, is_strict := false, is_followed := false },
                      (by simp only [Bool.false_eq_true, ↓reduceIte, Table.stop_at_eq, bind_ok]),
                      fun a => (hstr_f rfl hnmine a).trans (by rw [hdst_eq]),
                      fun h => (by cases h), fun h => (by cases h)⟩
          obtain ⟨r, hr, hrsp⟩ := hstop_spec
          dsimp only; rw [hr, bind_ok]
          cases r with
          | Ok val =>
            rw [Library.result_branch_ok, bind_ok]; dsimp only
            exact find_from_stop_spec hPorts hRoutes t hrel hroutes htime hsrc (hmade.trans hm) hstage
              val hrsp.1 hrsp.2.1 hrsp.2.2
          | Err err =>
            rw [Library.result_branch_err, bind_ok]; dsimp only; rw [Library.result_residual_same]
            cases err with
            | Tell e rep => exact ⟨.Err (.Tell e rep), rfl, hrsp⟩
            | _ => exact hrsp.elim

end HostAndOutSpecs

end RouterProofs.Contained.Ways
