import IpLayer.Lemmas.FrontFitting
import IpLayer.Lemmas.V4.Base.Quoted
import IpLayer.Lemmas.V4.Deliver.HandleRedirect
import IpLayer.Lemmas.V4.Echo.V4Echo
import IpLayer.Lemmas.V4.Deliver.V4DeliverPost
import IpLayer.Lemmas.SpecFields.Deliver4
import IpLayer.Lemmas.SpecFields.HostRules
import IpLayer.Lemmas.SpecFields.StepArrive
import IpLayer.Lemmas.SpecFields.Recv4
import IpLayer.Lemmas.SpecFields.Pmtu4

/-! # What `v4.deliver` answers to an ICMPv4 message

This file: `EchoAnswered`, `RedirectAnswered`, `answer4_echo_discard` (an Echo Request the
host does not answer), `answer4_of_other_kind` (a message of a type the host takes quietly). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReroute IpLayerRedirect
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
open scoped Classical

/-- What answering an Echo Request from a host `hx` owing nothing gives, by name: the rest of
`v4.deliver` runs (`ran`), the answer `act` with the frames `owe` it owes, and the host `h'`
after it. -/
structure EchoAnswered
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (now : U64) (t : Nat)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8) (qx : Whole.State)
    (hx h' : Host M A4 A6 R4 R6 Sl Re Ms Mb) (act : Icmp4Action) (owe : List StackBoundary.Frame)
    (ran : Prop) : Prop where
  run : ran
  answer : Answer4 (hostOf c e4 e6 g4 g6) ipChoices t qx.paths (wire p.val) (castOf link) act owe qx.paths
  inv : IpInv mem c e4 e6 g4 g6 { s with host := h' } { qx with owed := qx.owed ++ owe }
  now_eq : h'.now.val = max (min now.val (U64.max - 1)) s.host.now.val
  limit_last : h'.limit.last = hx.limit.last

/-- What answering a Redirect from a host `hx` owing nothing gives, with its witnesses, by
name: the rest of `v4.deliver` runs (`ran`), the answer `act`, the paths and owed frames after
it, and the host `h'`. -/
structure RedirectAnswered
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (now : U64) (t : Nat)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8) (qx : Whole.State)
    (hx h' : Host M A4 A6 R4 R6 Sl Re Ms Mb) (ran : Prop) : Type where
  act : Icmp4Action
  paths : HostPaths
  owed : List StackBoundary.Frame
  run : ran
  answer : Answer4 (hostOf c e4 e6 g4 g6) ipChoices t qx.paths (wire p.val) (castOf link) act [] paths
  rerouted : Rerouted (hostOf c e4 e6 g4 g6) paths qx.owed owed
  inv : IpInv mem c e4 e6 g4 g6 { s with host := h' } { qx with paths := paths, owed := owed }
  now_eq : h'.now.val = max (min now.val (U64.max - 1)) s.host.now.val
  limit_last : h'.limit.last = hx.limit.last

/-- `Answer4` for an ICMPv4 Echo Request the host does not answer (its code is not 0, or it
was not sent to one of the host's own addresses): the request is discarded. -/
theorem answer4_echo_discard
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (q : Whole.State) (t : Nat) (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv4.Header) (cast : v4.Cast4)
    (hdst : h.destination.val = v4Dst (wire p.val))
    (hcast_ne : cast ≠ .Not) (hcast_acq : cast ≠ .Acquiring)
    (hbc : cast = .Broadcast ↔ Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) ∧ IsBcast4 e4 h.destination ∧ ¬ IsLocal4 e4 h.destination)
    (hmc : cast = .Multicast ↔ V4MulticastArrival c e4 e6 g4 g6 link p h)
    (code : U8) (hbt1 : byteAt (payload4 (wire p.val)) 1 = code.val)
    (h8 : 8 ≤ (payload4 (wire p.val)).length)
    (d_m : Ipv4Datagram) (hdm : ipv4Meaning (wire p.val) = some d_m)
    (hdm_pay : d_m.payload = payload4 (wire p.val))
    (spec_c : Option (List UInt8))
    (hspec_c : SpecDest (hostOf c e4 e6 g4 g6) false (destination4 (wire p.val)) spec_c)
    (hown_c : (∃ a, (hostAddresses (hostOf c e4 e6 g4 g6)).ownAddress a) →
      (hostAddresses (hostOf c e4 e6 g4 g6)).ownAddress (addr4 (spec_c.getD [])))
    (hdst_c : ¬ (v4IsLimitedBroadcast d_m.header.dst ∨ v4IsZeroBroadcast d_m.header.dst ∨
      (hostAddresses (hostOf c e4 e6 g4 g6)).directedBroadcast d_m.header.dst ∨
      v4IsMulticast d_m.header.dst) ∧ ¬ v4IsThisNetwork d_m.header.dst →
      addr4 (spec_c.getD []) = d_m.header.dst)
    (ht8 : byteAt (payload4 (wire p.val)) 0 = 8) (hcond8 : ¬ (code = 0#u8 ∧ cast = .Ours)) :
    Answer4 (hostOf c e4 e6 g4 g6) ipChoices t q.paths (wire p.val) (castOf link) .discard [] q.paths := by
  refine ⟨fun hia => ⟨d_m, hdm, fun hnoerr => ?_, fun _ => ⟨rfl, rfl, rfl⟩⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩
  by_cases hc0_u : code = 0#u8
  · have hcast_no : cast ≠ .Ours := fun e => hcond8 ⟨hc0_u, e⟩
    have hc0 : byteAt (payload4 (wire p.val)) 1 = 0 := by rw [hbt1, hc0_u]; rfl
    have hme : icmp4Meaning d_m.payload = some (.echo 0
        (BitVec.ofNat 16 (be16 (payload4 (wire p.val)) 4))
        (BitVec.ofNat 16 (be16 (payload4 (wire p.val)) 6))
        ((payload4 (wire p.val)).drop 8)) := by
      rw [hdm_pay]; unfold icmp4Meaning icmp4MinLength icmpType icmpCode
      rw [ht8, hc0]; simp [show ¬ (payload4 (wire p.val)).length < 8 by omega]
    have hdm_dst : d_m.header.dst = h.destination.bv := by
      unfold ipv4Meaning at hdm; dsimp only at hdm
      split at hdm
      · split at hdm
        · cases hdm; exact BitVec.eq_of_toNat_eq (by simp [← hdst, Nat.mod_eq_of_lt (u32_lt h.destination)])
        · cases hdm
      · cases hdm
    refine Answer4ResponseFields.spec (now := t) {
        x := _, dest_spec := spec_c, meaning := hme,
        spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none,
        received_clock := 0, transmitted_clock := 0,
        allowed := ⟨hown_c, hdst_c, hme, Or.inr ⟨rfl, Or.inl ?_⟩⟩,
        outcome := ⟨rfl, rfl⟩ }
    rw [hdm_dst]
    cases hcc : cast with
    | Not => exact absurd hcc hcast_ne
    | Acquiring => exact absurd hcc hcast_acq
    | Ours => exact absurd hcc hcast_no
    | Broadcast =>
      obtain ⟨_, hbi, _⟩ := hbc.mp hcc
      rcases hbi with h1 | h2 | ⟨e, he, hp, hd⟩
      · left; unfold v4IsLimitedBroadcast; simpa using h1
      · right; left; unfold v4IsZeroBroadcast; simpa using h2
      · right; right; left
        show (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 h.destination.val) = true
        rw [broadcast4_hostOf_iff]; exact ⟨e, he, hp, hd⟩
    | Multicast =>
      have hmc_d := (hmc.mp hcc).class_d
      right; right; right; unfold v4IsMulticast
      simp only [UScalar.bv_toNat, hmc_d]
  · exfalso
    apply hnoerr .undefinedCode
    rw [hdm_pay]; unfold Icmp4HasError icmpType icmpCode icmp4CodeZeroTypes
    rw [ht8, hbt1]
    refine ⟨by omega, by decide, fun e => hc0_u (UScalar.eq_of_val_eq e)⟩

/-- `Answer4` for an accepted ICMPv4 message whose type is none of 3, 5, 8, 11 and 12: the
host answers nothing. -/
theorem answer4_of_other_kind
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (q : Whole.State) (t : Nat) (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h8 : 8 ≤ (payload4 (wire p.val)).length)
    (d_m : Ipv4Datagram) (hdm : ipv4Meaning (wire p.val) = some d_m)
    (hdm_pay : d_m.payload = payload4 (wire p.val))
    (spec_c : Option (List UInt8))
    (hspec_c : SpecDest (hostOf c e4 e6 g4 g6) false (destination4 (wire p.val)) spec_c)
    (hown_c : (∃ a, (hostAddresses (hostOf c e4 e6 g4 g6)).ownAddress a) →
      (hostAddresses (hostOf c e4 e6 g4 g6)).ownAddress (addr4 (spec_c.getD [])))
    (hdst_c : ¬ (v4IsLimitedBroadcast d_m.header.dst ∨ v4IsZeroBroadcast d_m.header.dst ∨
      (hostAddresses (hostOf c e4 e6 g4 g6)).directedBroadcast d_m.header.dst ∨
      v4IsMulticast d_m.header.dst) ∧ ¬ v4IsThisNetwork d_m.header.dst →
      addr4 (spec_c.getD []) = d_m.header.dst)
    (hne3v : byteAt (payload4 (wire p.val)) 0 ≠ 3) (hne5v : byteAt (payload4 (wire p.val)) 0 ≠ 5)
    (hne8v : byteAt (payload4 (wire p.val)) 0 ≠ 8) (hne11v : byteAt (payload4 (wire p.val)) 0 ≠ 11)
    (hne12v : byteAt (payload4 (wire p.val)) 0 ≠ 12) :
    ∃ act, Answer4 (hostOf c e4 e6 g4 g6) ipChoices t q.paths (wire p.val) (castOf link) act [] q.paths := by
  by_cases hia : IcmpAccepted4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link)
  · by_cases herr : ∃ e, Icmp4HasError d_m.payload e
    · exact ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun hne => False.elim (let ⟨e, he⟩ := herr; hne e he),
        fun _ => ⟨rfl, rfl, rfl⟩⟩, fun h => absurd hia h⟩⟩
    · obtain ⟨_, _, hkind⟩ := hia.2.2 none
      obtain ⟨x, hx⟩ := valid_icmp4_meaning (payload4 (wire p.val)) h8 hkind
      rw [← hdm_pay] at hx
      cases hx_case : x with
      | echo _ _ _ _ =>
        rw [hx_case, hdm_pay] at hx
        exact absurd (icmp4Meaning_cases _ _ hx).2.2.1 hne8v
      | destinationUnreachable _ _ _ =>
        rw [hx_case, hdm_pay] at hx
        exact absurd (icmp4Meaning_cases _ _ hx).2.2.1 hne3v
      | timeExceeded _ _ =>
        rw [hx_case, hdm_pay] at hx
        exact absurd (icmp4Meaning_cases _ _ hx).2.2.1 hne11v
      | parameterProblem _ _ _ =>
        rw [hx_case, hdm_pay] at hx
        exact absurd (icmp4Meaning_cases _ _ hx).2.2.1 hne12v
      | redirect _ _ _ =>
        rw [hx_case, hdm_pay] at hx
        exact absurd (icmp4Meaning_cases _ _ hx).2.type_eq hne5v
      | echoReply c0 id0 sq0 data0 =>
        rw [hx_case] at hx
        exact ⟨.toIcmpUser (.echoReply c0 id0 sq0 data0), ⟨fun _ => ⟨d_m, hdm, fun _ =>
          Answer4ResponseFields.spec (now := t) {
              x := _, dest_spec := spec_c, meaning := hx,
              spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none,
              received_clock := 0, transmitted_clock := 0,
              allowed := ⟨hown_c, hdst_c, hx, Or.inl rfl⟩,
              outcome := ⟨rfl, rfl⟩ }, fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
      | sourceQuench c0 q0 =>
        rw [hx_case] at hx
        exact ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
          Answer4ResponseFields.spec (now := t) {
              x := _, dest_spec := spec_c, meaning := hx,
              spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none,
              received_clock := 0, transmitted_clock := 0,
              allowed := ⟨hown_c, hdst_c, hx, Or.inl rfl⟩,
              outcome := ⟨rfl, rfl⟩ }, fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
      | timestamp c0 id0 sq0 o0 r0 t0 =>
        rw [hx_case] at hx
        exact ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
          Answer4ResponseFields.spec (now := t) {
              x := _, dest_spec := spec_c, meaning := hx,
              spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none,
              received_clock := 0, transmitted_clock := 0,
              allowed := ⟨hown_c, hdst_c, hx, Or.inr ⟨rfl, Or.inl rfl⟩⟩,
              outcome := ⟨rfl, rfl⟩ }, fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
      | timestampReply c0 id0 sq0 o0 r0 t0 =>
        rw [hx_case] at hx
        exact ⟨.toIcmpUser (.timestampReply c0 id0 sq0 o0 r0 t0), ⟨fun _ => ⟨d_m, hdm, fun _ =>
          Answer4ResponseFields.spec (now := t) {
              x := _, dest_spec := spec_c, meaning := hx,
              spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none,
              received_clock := 0, transmitted_clock := 0,
              allowed := ⟨hown_c, hdst_c, hx, rfl⟩,
              outcome := ⟨rfl, rfl⟩ }, fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
      | informationRequest c0 id0 sq0 =>
        rw [hx_case] at hx
        exact ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
          Answer4ResponseFields.spec (now := t) {
              x := _, dest_spec := spec_c, meaning := hx,
              spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none,
              received_clock := 0, transmitted_clock := 0,
              allowed := ⟨hown_c, hdst_c, hx, Or.inl rfl⟩,
              outcome := ⟨rfl, rfl⟩ }, fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
      | informationReply c0 id0 sq0 =>
        rw [hx_case] at hx
        exact ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
          Answer4ResponseFields.spec (now := t) {
              x := _, dest_spec := spec_c, meaning := hx,
              spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none,
              received_clock := 0, transmitted_clock := 0,
              allowed := ⟨hown_c, hdst_c, hx, Or.inl rfl⟩,
              outcome := ⟨rfl, rfl⟩ }, fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
      | unknown t0 c0 rest0 =>
        rw [hx_case] at hx
        exact ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
          Answer4ResponseFields.spec (now := t) {
              x := _, dest_spec := spec_c, meaning := hx,
              spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none,
              received_clock := 0, transmitted_clock := 0,
              allowed := ⟨hown_c, hdst_c, hx, rfl⟩,
              outcome := ⟨rfl, rfl⟩ }, fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
  · exact ⟨.discard, ⟨fun h => absurd h hia, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩

end IpLayerV4
