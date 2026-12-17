import StackProofs.Top.Glue.PollAnyIpTakenAsHeld4
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV4FragHeldSpec

/-! # What a completed IPv4 datagram hands up, with `any_ip` on or off

A completed datagram is judged at the clock at which it is complete. It is for the host as
configured, or for the host that also holds the destination the stack takes in. `AcceptedAs4`
names the settings and addresses of that host, so one proof reads both. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerV4 IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {c cM : Config} {e4 e4M : List Cidr4} {e6 : List Cidr6} {g4 : List U32}
  {g6 : List U128} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {s : StackDriven.IpState R MB} {q : Whole.State}

/-- The settings and addresses of the host that judges the datagram `w` now. -/
inductive AcceptedAs4 (c : Config) (e4 : List Cidr4) (host : StackDifftest.StackHost R MB) (w : List UInt8) :
    Config → List Cidr4 → Prop
  | configured (none_ : takenFor4 host w = {}) : AcceptedAs4 c e4 host w c e4
  | taken (d : U32) (named : (takenFor4 host w).v4 = some d) :
      AcceptedAs4 c e4 host w (ownSources c) (withTaken4 e4 d)

theorem acceptedAs4_exists (host : StackDifftest.StackHost R MB) (w : List UInt8) :
    ∃ cM e4M, AcceptedAs4 c e4 host w cM e4M := by
  cases named : (takenFor4 host w).v4 with
  | none => exact ⟨c, e4, .configured (takenFor4_named.2.1 named)⟩
  | some d => exact ⟨_, _, .taken d named⟩

/-- The address it takes in, if any. The host has no network for it, so nothing but itself is on-link. -/
def asTaken4 (host : StackDifftest.StackHost R MB) (w : List UInt8) : TakenAddress :=
  { v4 := (takenFor4 host w).v4 }

theorem takenFor4_free {times : IpTimes} (inv : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q) {w : List UInt8} {d : U32}
    (named : (takenFor4 s.host w).v4 = some d) : (hostOf c e4 e6 g4 g6).local4 (natBytes 4 d.val) = false := by
  obtain ⟨_, _, free, _⟩ := takenFor4_named.2.2 d named
  rw [Bool.eq_false_iff, ne_eq, local4_hostOf_iff]
  rintro ⟨cidr, inside, value⟩
  rw [IpAdmissionView.holds4, inv.reading.2.2.1, List.any_eq_false] at free
  exact free cidr inside (decide_eq_true (UScalar.eq_of_val_eq value))

/-- A state of the relation may take it in at the stack's clock, for an event in which no datagram arrives. -/
theorem asTaken4_taking {times : IpTimes} {c₀ : Config} {st : IpEvolvedState} (inv : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    (host : ({ st with q := q } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (anyIp : st.anyIp = c.any_ip) (addresses : st.addrs4 = e4) (routes : st.routes4 = r4) (w : List UInt8) :
    ({ st with q := q } : IpEvolvedState).Taking c₀ s.host.now (asTaken4 s.host w) none :=
  have all := takenFor4_taking inv host anyIp addresses routes (p := w) none (fun _ no => by cases no)
  ⟨all.v4, fun _ no => (nomatch no), fun _ _ no => (nomatch no)⟩

/-- That host is the configured one with the address taken in. -/
theorem AcceptedAs4.host_eq {times : IpTimes} (inv : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q) {w : List UInt8}
    (as_ : AcceptedAs4 c e4 s.host w cM e4M) :
    hostOf cM e4M e6 g4 g6 = hostConfigTaking (hostOf c e4 e6 g4 g6) (asTaken4 s.host w) := by
  cases as_ with
  | configured none_ => rw [asTaken4, none_, hostConfigTaking_none]
  | taken d named =>
    rw [asTaken4, named]
    exact hostOf_withTaken4 (takenFor4_free inv named)

theorem AcceptedAs4.config {times : IpTimes} (inv : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q) {w : List UInt8}
    (as_ : AcceptedAs4 c e4 s.host w cM e4M) : ConfigOk { cM with mtu := 1280#usize, any_ip := false } e4M e6 g4 g6 := by
  cases as_ with
  | configured _ => exact inv.cfgOk.asConfigOk
  | taken d named =>
    obtain ⟨_, unicast, quiet⟩ := takenFor4_unicast named
    rw [inv.reading.2.2.1] at quiet
    exact configOk_withTaken4 inv.cfgOk.asConfigOk unicast quiet

/-- The native class of the datagram is the class of that host. -/
theorem AcceptedAs4.class_ {times : IpTimes} (inv : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q) {w : List UInt8} (long : 20 ≤ w.length)
    (as_ : AcceptedAs4 c e4 s.host w cM e4M) (cast : fictionet_interface_packets.LinkCast) :
    V4Class s.host cM e4M e6 g4 g6 w cast := by
  intro source destination from_ to_
  obtain ⟨ac, run, notAcquiring, accepted, ours, broadcast, multicast⟩ := class4_words inv long from_ to_ cast
  have octets : destination4 w = natBytes 4 destination.val := slice4_word (by omega) to_
  have judge (link : StackBoundary.LinkCast) : Addressed4 (hostTaking4 c e4 e6 g4 g6 s.host w) w link ↔
      Addressed4 (hostOf cM e4M e6 g4 g6) w link := by rw [as_.host_eq inv]; exact Iff.rfl
  have own : (hostTaking4 c e4 e6 g4 g6 s.host w).local4 (destination4 w) = true ↔ IsLocal4 e4M destination := by
    rw [← local4_hostOf_iff cM e4M e6 g4 g6, as_.host_eq inv, octets]; exact Iff.rfl
  rw [judge, own] at ours
  rw [judge] at accepted broadcast multicast
  refine ⟨ac, run, notAcquiring, accepted, ours, ?_, ?_⟩
  · cases as_ with
    | configured _ => exact broadcast
    | taken d named =>
      rw [broadcast, isBcast4_withTaken4, isLocal4_withTaken4]
      refine and_congr_right fun _ => and_congr_right fun wide => not_congr (or_iff_left ?_).symm
      intro same
      exact (takenFor4_single inv named).1 (by rw [UScalar.eq_of_val_eq same]; exact wide)
  · cases as_ with
    | configured _ => exact multicast
    | taken d named =>
      rw [multicast, isBcast4_withTaken4, isLocal4_withTaken4]
      refine and_congr_right fun _ => and_congr_right fun group => and_congr_left fun _ =>
        not_congr (or_iff_left ?_).symm
      intro same
      have low := (takenFor4_single inv named).2.1
      rw [same] at low
      rcases group with all | joined
      · omega
      · have := (inv.cfgOk.groups4_ok _ joined).1; omega

/-- What `held` hands up for a datagram to an address taken in, read at a host that holds it alone,
is what the host that holds it beside its own addresses receives. -/
private theorem delivered_beside {times : IpTimes} {d : U32} {cast : fictionet_interface_packets.LinkCast} {unit : Slice U8}
    {u : fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))}
    (inv : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q) (named : (takenFor4 s.host (wire unit.val)).v4 = some d)
    (whole : Whole4 (wire unit.val))
    (addressed : Addressed4 (hostOf (ownSources c) (withTaken4 e4 d) e6 g4 g6) (wire unit.val) (castOf cast))
    (alone : V4HeldDelivered (ownSources c) [⟨d, 32#u8⟩] e6 g4 g6 cast unit u) :
    V4HeldDelivered (ownSources c) (withTaken4 e4 d) e6 g4 g6 cast unit u := by
  have as_ : AcceptedAs4 c e4 s.host (wire unit.val) (ownSources c) (withTaken4 e4 d) := .taken d named
  have long : 20 ≤ (wire unit.val).length := alone.well_formed.1
  have to_ : (wireDestination4 (wire unit.val)).val = v4Dst (wire unit.val) := by
    show (BitVec.ofNat 32 (be32 (wire unit.val) 16)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; · rfl
    rw [← beNat_slice4]; simpa using beNat_lt (slice (wire unit.val) 16 4) 0 4
  have from_ : (wireSource4 (wire unit.val)).val = v4Src (wire unit.val) := by
    show (BitVec.ofNat 32 (be32 (wire unit.val) 12)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; · rfl
    rw [← beNat_slice4]; simpa using beNat_lt (slice (wire unit.val) 12 4) 0 4
  have is : d = wireDestination4 (wire unit.val) := (takenFor4_named.2.2 d named).1
  have destinationIs : destination4 (wire unit.val) = natBytes 4 d.val := by
    rw [is]; exact slice4_word (by omega) to_
  have sourceIs : source4 (wire unit.val) = natBytes 4 (wireSource4 (wire unit.val)).val := slice4_word (by omega) from_
  obtain ⟨narrow, _⟩ := takenFor4_single inv named
  have no32 : ¬ (32#u8 : U8).val < 31 := by decide
  -- neither host counts the two ends as broadcast addresses
  have quietOne (a : U32) : (hostOf (ownSources c) [⟨d, 32#u8⟩] e6 g4 g6).broadcast4 (natBytes 4 a.val) = false := by
    rw [Bool.eq_false_iff, ne_eq, broadcast4_hostOf_iff]
    rintro ⟨cidr, inside, short, _⟩
    obtain rfl := List.mem_singleton.mp inside
    exact no32 short
  have quietTo : (hostOf (ownSources c) (withTaken4 e4 d) e6 g4 g6).broadcast4 (natBytes 4 d.val) = false := by
    rw [Bool.eq_false_iff, ne_eq, broadcast4_hostOf_iff]
    exact fun net => narrow (isBcast4_withTaken4.mp (Or.inr (Or.inr net)))
  have quietFrom : (hostOf (ownSources c) (withTaken4 e4 d) e6 g4 g6).broadcast4
      (natBytes 4 (wireSource4 (wire unit.val)).val) = false := by
    have valid := Addressed4.valid_source addressed
    rw [sourceIs, validSource4_hostOf_iff] at valid
    rw [Bool.eq_false_iff, ne_eq, broadcast4_hostOf_iff]
    exact fun net => valid (.inr (.inr net))
  have sameTo : (hostOf (ownSources c) (withTaken4 e4 d) e6 g4 g6).broadcast4 (destination4 (wire unit.val)) =
      (hostOf (ownSources c) [⟨d, 32#u8⟩] e6 g4 g6).broadcast4 (destination4 (wire unit.val)) := by
    rw [destinationIs, quietTo, quietOne]
  have sameFrom : (hostOf (ownSources c) (withTaken4 e4 d) e6 g4 g6).broadcast4 (source4 (wire unit.val)) =
      (hostOf (ownSources c) [⟨d, 32#u8⟩] e6 g4 g6).broadcast4 (source4 (wire unit.val)) := by
    rw [sourceIs, quietFrom, quietOne]
  have specific {spec : Option (List UInt8)}
      (one : SpecDest (hostOf (ownSources c) [⟨d, 32#u8⟩] e6 g4 g6) false (destination4 (wire unit.val)) spec) :
      SpecDest (hostOf (ownSources c) (withTaken4 e4 d) e6 g4 g6) false (destination4 (wire unit.val)) spec := by
    have single : (broadcastTo4 (hostOf (ownSources c) [⟨d, 32#u8⟩] e6 g4 g6) (destination4 (wire unit.val)) ||
        multicast4 (destination4 (wire unit.val))) = false := by
      obtain ⟨_, low, _⟩ := takenFor4_single inv named
      rw [destinationIs, Bool.or_eq_false_iff]
      refine ⟨Bool.eq_false_iff.mpr fun wide => narrow ?_, Bool.eq_false_iff.mpr fun group => ?_⟩
      · rcases (broadcastTo4_hostOf_iff (ownSources c) [⟨d, 32#u8⟩] e6 g4 g6 d).mp wide with top | none_ | net
        · exact .inl top
        · exact .inr (.inl none_)
        · obtain ⟨cidr, inside, short, _⟩ := net
          obtain rfl := List.mem_singleton.mp inside
          exact absurd short no32
      · have := (multicast4_natBytes d).mp group; omega
    unfold SpecDest at one ⊢
    have single' : (broadcastTo4 (hostOf (ownSources c) (withTaken4 e4 d) e6 g4 g6) (destination4 (wire unit.val)) ||
        multicast4 (destination4 (wire unit.val))) = false := by
      rw [← single]; unfold broadcastTo4; rw [sameTo]
    rw [single] at one; rw [single']; exact one
  have accepted : Accepted4 (hostOf (ownSources c) (withTaken4 e4 d) e6 g4 g6) (wire unit.val) (castOf cast) :=
    ⟨alone.well_formed, whole, addressed, alone.clean⟩
  refine ⟨alone.well_formed, alone.clean, addressed, alone.datagram, ?_⟩
  rcases alone.handed_up with ⟨notIcmp, _, recv, pr, dg, rfl, reads⟩ | icmp
  · obtain ⟨_, protocol, other, up, spec, interfaces, specificOne, _, rfl⟩ := recv
    refine .inl ⟨notIcmp, .transport pr (received4 (hostOf (ownSources c) (withTaken4 e4 d) e6 g4 g6) (wire unit.val)
      (castOf cast) spec ((withTaken4 e4 d).map fun cidr => natBytes 4 cidr.address.val)),
      ⟨accepted, protocol, other, up, spec, _, specific specificOne, fun a => ?_, rfl⟩, pr, _, rfl, ?_⟩
    · show a ∈ _ ↔ (hostOf (ownSources c) (withTaken4 e4 d) e6 g4 g6).local4 a = true
      rw [hostOf_local4, List.any_eq_true, List.mem_map]
      exact ⟨fun ⟨cidr, inside, same⟩ => ⟨cidr, inside, by rw [← same]; exact beq_self_eq_true _⟩,
        fun ⟨cidr, inside, same⟩ => ⟨cidr, inside, (beq_iff_eq.mp same).symm⟩⟩
    · have same : received4 (hostOf (ownSources c) (withTaken4 e4 d) e6 g4 g6) (wire unit.val) (castOf cast) spec
            ((withTaken4 e4 d).map fun cidr => natBytes 4 cidr.address.val) =
          { received4 (hostOf (ownSources c) [⟨d, 32#u8⟩] e6 g4 g6) (wire unit.val) (castOf cast) spec interfaces with
            interfaceAddresses := (withTaken4 e4 d).map fun cidr => natBytes 4 cidr.address.val } := by
        unfold received4 mayReport4 singleHost4 broadcastTo4
        rw [sameTo, sameFrom]
      rw [same]
      cases u with
      | ProbeDue _ _ => exact reads
      | Upward value => cases value <;> exact reads
  · obtain ⟨protocol, alreadyAccepted, _, recv, ⟨pr, e, rfl, reads⟩, _⟩ := icmp
    obtain ⟨_, up, quote, quoteIs, quoted, spec, specificOne, rfl⟩ := recv
    have icmpAccepted : IcmpAccepted4 (hostOf (ownSources c) (withTaken4 e4 d) e6 g4 g6) (wire unit.val) (castOf cast) :=
      ⟨accepted, protocol, alreadyAccepted.2.2⟩
    have kind : byteAt (payload4 (wire unit.val)) 0 = 3 ∨ byteAt (payload4 (wire unit.val)) 0 = 11 ∨
        byteAt (payload4 (wire unit.val)) 0 = 12 := by
      by_contra no
      rw [not_or, not_or] at no
      rw [errorQuote4_icmp4Message_ne _ no.1 no.2.1 no.2.2] at quoteIs
      cases quoteIs
    have eight : 8 ≤ (payload4 (wire unit.val)).length := (alreadyAccepted.2.2 none).2.1
    obtain ⟨header, _, parsed⟩ := ok_of_spec (taken_spec unit)
    cases header with
    | none => exact absurd ⟨alone.well_formed, alone.clean⟩ parsed
    | some header =>
      have info : TakenPost unit header := parsed
      obtain ⟨meant, meaning, meantPayload⟩ := info.meaning
      obtain ⟨chosen, chosenIs, chosenOwn, chosenTo⟩ := specDest_choice (ownSources c) (withTaken4 e4 d) e6 g4 g6
        (wire unit.val) long (castOf cast) addressed meant meaning
      exact .inr {
        protocol_icmp := protocol
        accepted := icmpAccepted
        error := ⟨.error pr (error4 (wire unit.val) spec quote), ⟨icmpAccepted, up, quote, quoteIs, quoted, spec, specific specificOne, rfl⟩, ⟨pr, _, rfl, reads⟩,
          fun t st => answer4_of_error_kind (ownSources c) (withTaken4 e4 d) e6 g4 g6 t st (wire unit.val) (castOf cast)
            meant meaning meantPayload chosen chosenIs chosenOwn chosenTo eight kind⟩ }

/-- Native `held` on a completed datagram, for the host that judges it now. -/
theorem v4_held_accepted_spec {times : IpTimes} (inv : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    (cast : fictionet_interface_packets.LinkCast) (unit : Slice U8) (whole : Whole4 (wire unit.val))
    (as_ : AcceptedAs4 c e4 s.host (wire unit.val) cM e4M) :
    ∃ ou, v4.held (ipMem R MB) s.host cast unit = ok ou ∧
      match ou with
      | some u => V4HeldDelivered cM e4M e6 g4 g6 cast unit u
      | none => ¬ Accepted4 (hostOf cM e4M e6 g4 g6) (wire unit.val) (castOf cast) ∨
          (v4Protocol (wire unit.val) = 1 ∧ RecvIcmp4 (hostOf cM e4M e6 g4 g6) (wire unit.val) (castOf cast) .none) := by
  obtain ⟨addresses, read, fits, same⟩ := inv.addr4
  have classIs (long : 20 ≤ (wire unit.val).length) := as_.class_ inv long cast
  cases as_ with
  | configured none_ =>
    exact v4_held_class_spec c e4 e6 g4 g6 s.host inv.cfgOk addresses read fits same cast unit whole classIs
  | taken d named =>
    let cT := ownSources c
    obtain ⟨_, unicast, quiet⟩ := takenFor4_unicast named
    rw [inv.reading.2.2.1] at quiet
    have emptyOk : ConfigOk { c with mtu := 1280#usize, any_ip := false } [] e6 g4 g6 :=
      { inv.cfgOk.asConfigOk with
        mtu_ge := by show (if e6 = [] then 576 else 1280) ≤ (1280#usize : Usize).val; split <;> decide
        addrs4_ok := fun _ inside => nomatch inside }
    have oneOk : ConfigOk { cT with mtu := 1280#usize } [⟨d, 32#u8⟩] e6 g4 g6 :=
      configOk_withTaken4 (e4 := []) emptyOk unicast (by
        unfold bcastHop4 at quiet ⊢
        rw [Bool.or_eq_false_iff] at quiet ⊢
        exact ⟨quiet.1, rfl⟩)
    have nativeOne : NativeConfigOk cT [⟨d, 32#u8⟩] e6 g4 g6 := { inv.cfgOk with addrs4_ok := oneOk.addrs4_ok }
    let alone : StackDifftest.StackHost R MB :=
      { s.host with
        config := cT, v4_len := 1#usize
        v4 := Array.make 4#usize [⟨d, 32#u8⟩, ⟨d, 32#u8⟩, ⟨d, 32#u8⟩, ⟨d, 32#u8⟩] }
    have aloneFits : alone.v4_len.val ≤ alone.v4.to_slice.length := by
      show (1#usize : Usize).val ≤ _; simp [alone]
    have aloneHolds : alone.v4.to_slice.val.take alone.v4_len.val = [⟨d, 32#u8⟩] := by simp [alone, Array.make]
    have classOne (long : 20 ≤ (wire unit.val).length) : V4Class alone cT [⟨d, 32#u8⟩] e6 g4 g6 (wire unit.val) cast :=
      v4Class_off rfl nativeOne rfl rfl aloneFits aloneHolds inv.groups4Len inv.groups4Take long cast
    obtain ⟨header, parse, parsed⟩ := ok_of_spec (taken_spec unit)
    cases header with
    | none =>
      exact ⟨none, by unfold v4.held; rw [parse, bind_ok], .inl fun accepted => parsed ⟨accepted.1, accepted.2.2.2⟩⟩
    | some header =>
      have info : TakenPost unit header := parsed
      have long := info.well_formed.1
      have to_ : header.destination = d := by
        rw [(takenFor4_named.2.2 d named).1]; exact (word4_of info.destination_eq).symm
      obtain ⟨ac, run, notAcquiring, accepted, ours, broadcast, multicast⟩ :=
        classIs long header.source header.destination info.source_eq info.destination_eq
      by_cases refused : ac = .Not
      · exact ⟨none, by unfold v4.held; rw [parse, bind_ok]; dsimp only; rw [run, bind_ok]; simp [refused],
          .inl fun whole => accepted.mpr whole.2.2.1 refused⟩
      have addressed := accepted.mp refused
      obtain ⟨narrow, low, _, notLoop⟩ := takenFor4_single inv named
      have isOurs : ac = .Ours := by
        cases ac with
        | Ours => rfl
        | Not => exact absurd rfl refused
        | Acquiring => exact absurd rfl notAcquiring
        | Broadcast => exact absurd (by rw [← to_]; exact isBcast4_withTaken4.mp (broadcast.mp rfl).2.1) narrow
        | Multicast =>
          exfalso
          rcases (multicast.mp rfl).2.1 with all | joined
          · rw [to_] at all; omega
          · have := (inv.cfgOk.groups4_ok _ joined).1; rw [to_] at this; omega
      subst isOurs
      have unicastLink := (ours.mp rfl).2.2
      have sourceIs : source4 (wire unit.val) = natBytes 4 header.source.val := slice4_word (by omega) info.source_eq
      have destinationIs : destination4 (wire unit.val) = natBytes 4 d.val :=
        slice4_word (by omega) (by rw [← to_]; exact info.destination_eq)
      have sourceOk := Addressed4.valid_source addressed
      rw [sourceIs, validSource4_hostOf_iff] at sourceOk
      have addressedOne : Addressed4 (hostOf cT [⟨d, 32#u8⟩] e6 g4 g6) (wire unit.val) (castOf cast) := by
        refine ⟨?_, ?_, fun wide => absurd wide (by cases cast <;> simp [castOf] at unicastLink ⊢)⟩
        · rw [destinationIs]
          have local_ : (hostOf cT [⟨d, 32#u8⟩] e6 g4 g6).local4 (natBytes 4 d.val) = true :=
            (local4_hostOf_iff cT _ e6 g4 g6 d).mpr ⟨_, List.mem_singleton.mpr rfl, rfl⟩
          have off : loopback4 (natBytes 4 d.val) = false :=
            Bool.eq_false_iff.mpr fun loop => notLoop ((loopback4_natBytes d).mp loop)
          unfold destined4; rw [local_, off]; rfl
        · rw [sourceIs]
          show (validSource4 _ _ && !(false && _)) = true
          have valid : validSource4 (hostOf cT [⟨d, 32#u8⟩] e6 g4 g6) (natBytes 4 header.source.val) = true := by
            rw [validSource4_hostOf_iff]
            rintro (high | loop | ⟨cidr, inside, short, _⟩)
            · exact sourceOk (.inl high)
            · exact sourceOk (.inr (.inl loop))
            · obtain rfl := List.mem_singleton.mp inside
              exact absurd short (by show ¬ (32#u8 : U8).val < 31; decide)
          rw [valid]; rfl
      obtain ⟨ac1, run1, _, _, ours1, _, _⟩ :=
        classOne long header.source header.destination info.source_eq info.destination_eq
      obtain rfl : ac1 = .Ours := ours1.mpr ⟨addressedOne, ⟨_, List.mem_singleton.mpr rfl, by rw [to_]⟩, unicastLink⟩
      have sameSpecific : v4.specific (ipMem R MB) s.host true = v4.specific (ipMem R MB) alone true := by
        unfold v4.specific; rfl
      have sameRun : v4.held (ipMem R MB) s.host cast unit = v4.held (ipMem R MB) alone cast unit := by
        unfold v4.held v4.datagram v4.quoted
        simp only [parse, bind_ok, run, run1, sameSpecific]
      obtain ⟨ou, held, result⟩ := v4_held_class_spec cT [⟨d, 32#u8⟩] e6 g4 g6 alone nativeOne alone.v4.to_slice rfl
        aloneFits aloneHolds cast unit whole classOne
      refine ⟨ou, sameRun.trans held, ?_⟩
      cases ou with
      | some u => exact delivered_beside inv named whole addressed result
      | none =>
        refine result.imp (fun no accepted => no ⟨accepted.1, accepted.2.1, addressedOne, accepted.2.2.2⟩) ?_
        rintro ⟨protocol, nothing⟩
        exact ⟨protocol, fun ⟨icmp, more⟩ =>
          nothing ⟨⟨⟨icmp.1.1, icmp.1.2.1, addressedOne, icmp.1.2.2.2⟩, icmp.2⟩, more⟩⟩

#print axioms AcceptedAs4.host_eq
#print axioms AcceptedAs4.class_
#print axioms v4_held_accepted_spec

end StackGlue.Poll
