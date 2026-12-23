import StackProofs.Top.Glue.PollAnyIpTakenAsHeld4
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4Icmp
import StackProofs.Top.Glue.PollAnyIpV4ArrivalTransport

/-! # An IPv4 ICMP message to an address the host only takes in

Every message but a Redirect and an Echo Request that is answered: one receipt of the host
that also holds the address. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The quote of a message to one of the host's own addresses reads the same in any host:
native code does not look at the addresses. -/
private theorem quoted_anywhere {M A4 A4' A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (mem' : memory.Memory M A4' A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (host' : Host M A4' A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : fictionet_proto_ip.ipv4.Header) (link : fictionet_interface_packets.LinkCast) (p : Slice U8) :
    v4.quoted mem host h { cast := .Ours, link := link } p = v4.quoted mem' host' h { cast := .Ours, link := link } p := by
  have same_ : v4.specific mem host true = v4.specific mem' host' true := by unfold v4.specific; rfl
  unfold v4.quoted
  simp only [bind_ok, same_]

/-- The memory with the address table `table`, and a host of it: only the addresses differ. -/
private def withTable {A4 A6 R4 R6 Sl Re Ms Mb P4 P6 M : Type} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (table : Slice Cidr4) : memory.Memory M Unit A6 R4 R6 Sl Re Ms Mb P4 P6 :=
  { mem with
    coreconvertAsRefSelf_Addresses4SliceCidr4Inst := { as_ref := fun _ => ok table }
    coreconvertAsMutSelf_Addresses4SliceCidr4Inst := { as_mut := fun _ => ok (table, fun _ => ()) } }

private def hostWithTable {A4 A6 R4 R6 Sl Re Ms Mb P4 P6 M : Type} (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (len : Usize) : Host M Unit A6 R4 R6 Sl Re Ms Mb P4 P6 :=
  { host with
    v4 := (), v4_len := len
    icmp := { queue := host.icmp.queue, bytes := host.icmp.bytes, count := host.icmp.count, size := host.icmp.size,
              start := host.icmp.start, len := host.icmp.len } }

/-- Native delivery of such a message to an address only taken in: the step is that of the
host which also holds the address. -/
theorem native_v4_deliver_icmp_taken
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) (t : Nat) (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv4.Header) (taken : v4.taken_ingress p = ok (some h)) (info : TakenPost p h)
    {d : U32} (named : (takenFor4 s.host (wire p.val)).v4 = some d)
    (addressed : Addressed4 (hostTaking4 c e4 e6 g4 g6 s.host (wire p.val)) (wire p.val) (castOf link))
    (whole : Whole4 (wire p.val)) (icmp : h.protocol = 1#u8) (time : t = max (callTime now) s.host.now.val)
    (quiet : ChecksumVerifies (payload4 (wire p.val)) → 8 ≤ (payload4 (wire p.val)).length →
      byteAt (payload4 (wire p.val)) 0 ≠ 5 ∧
      ¬ (byteAt (payload4 (wire p.val)) 0 = 8)) :
    ∃ a h', ∃ (out : FictionetSpec.Ip.Host.Upward), ∃ (act : Icmp4Action),
      v4.deliver (ipMem R MB) s.host now h { cast := .Ours, link := link } p = ok (a, h') ∧
      Whole.Step (hostConfigTaking (hostOf c e4 e6 g4 g6) { v4 := some d }) ipChoices q
        (.icmp4 t (wire p.val) (castOf link) out act []) q ∧
      h'.now.val = t ∧ IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } q ∧
      ((a = .Done ∧ out = .none) ∨
        ∃ u, a = .Up u ∧ ReadUp4 u (.upward out) ∧
          ∃ pr err, u = .Upward (.Error pr err)) := by
  obtain ⟨_, unicast⟩ := class4_taken inv info named addressed
  obtain ⟨is, takes, free, _⟩ := takenFor4_named.2.2 d named
  obtain ⟨_, unicastD, narrow⟩ := takenFor4_unicast named
  obtain ⟨_, _, addrs, _⟩ := inv.reading
  rw [addrs] at narrow
  have to_ : h.destination = d := by rw [is]; exact (word4_of info.destination_eq).symm
  have notHeld : (hostOf c e4 e6 g4 g6).local4 (natBytes 4 d.val) = false := by
    refine Bool.eq_false_iff.mpr fun held => ?_
    rw [local4_hostOf_iff] at held
    obtain ⟨e, inside, same_⟩ := held
    have holds : (ipAdmissionView s.host).holds4 d = true := by
      unfold IpAdmissionView.holds4
      rw [addrs, List.any_eq_true]
      exact ⟨e, inside, decide_eq_true (UScalar.eq_of_val_eq same_)⟩
    rw [holds] at free; cases free
  have cfgEq := hostOf_withTaken4 (c := c) (e4 := e4) (e6 := e6) (g4 := g4) (g6 := g6) notHeld
  -- Only `connected` is left out, which no test of the addresses reads.
  have addressed' : Addressed4 (hostOf (ownSources c) (withTaken4 e4 d) e6 g4 g6) (wire p.val) (castOf link) := by
    rw [cfgEq]
    unfold hostTaking4 at addressed
    cases address : takenFor4 s.host (wire p.val) with
    | mk v4 connected v6 =>
      have v4Is : v4 = some d := by rw [address] at named; exact named
      have v6Is : v6 = none := by have := (takenFor4_named (host := s.host) (p := wire p.val)).1; rw [address] at this; exact this
      subst v4Is v6Is
      rw [address] at addressed
      exact addressed
  have localDest : IsLocal4 (withTaken4 e4 d) h.destination := isLocal4_withTaken4.mpr (.inr (by rw [to_]))
  have wide : ¬ IsBcast4 (withTaken4 e4 d) h.destination := by
    rw [isBcast4_withTaken4, to_]
    simp only [unicastSource4, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at unicastD
    unfold bcastHop4 at narrow
    rw [Bool.or_eq_false_iff, List.any_eq_false] at narrow
    rintro (top | zero | ⟨cidr, inside, short, same⟩)
    · omega
    · exact unicastD.1.1 (by rw [zero]; rfl)
    · exact narrow.2 cidr inside (decide_eq_true ⟨short, same⟩)
  have ours : v4.Cast4.Ours = .Ours ↔ Addressed4 (hostOf (ownSources c) (withTaken4 e4 d) e6 g4 g6) (wire p.val)
      (castOf link) ∧ IsLocal4 (withTaken4 e4 d) h.destination ∧ link ≠ .Broadcast :=
    ⟨fun _ => ⟨addressed', localDest, unicast⟩, fun _ => rfl⟩
  have broadcast : v4.Cast4.Ours = .Broadcast ↔ Addressed4 (hostOf (ownSources c) (withTaken4 e4 d) e6 g4 g6)
      (wire p.val) (castOf link) ∧ IsBcast4 (withTaken4 e4 d) h.destination ∧
        ¬ IsLocal4 (withTaken4 e4 d) h.destination :=
    ⟨fun no => (by cases no), fun yes => absurd yes.2.1 wide⟩
  have valid : ConfigOk (ownSources { c with mtu := 1280#usize, any_ip := false }) (withTaken4 e4 d) e6 g4 g6 :=
    configOk_withTaken4 inv.cfgOk.asConfigOk unicastD narrow
  have result := native_v4_deliver_icmp_quiet (cs := ownSources c) (es := withTaken4 e4 d) inv now t link p h .Ours taken
    info.well_formed info.clean whole info.meaning info.header_len_eq info.total_len_eq info.protocol_eq
    info.destination_eq (by nofun) (by nofun) addressed' broadcast
    ⟨fun no => (by cases no), fun yes => absurd localDest yes.not_local⟩ icmp time
    (fun h8 host1 _ => by
      have fits : (withTaken4 e4 d).length ≤ Usize.max := by
        obtain ⟨s4, read, _, eq⟩ := inv.addr4
        obtain rfl : s4 = s.host.v4.to_slice := (Library.ok_inj read).symm
        have four : s.host.v4.to_slice.val.length = 4 := by simp
        have : e4.length ≤ 4 := by rw [← eq]; exact (List.length_take_le' _ _).trans four.le
        have : (4 : Nat) + 1 ≤ Usize.max := by scalar_tac
        unfold withTaken4; simp only [List.length_append, List.length_cons, List.length_nil]; omega
      let table : Slice Cidr4 := Slice.from (withTaken4 e4 d) fits
      have tableVal : table.val = withTaken4 e4 d := Data.ListN.ListN.from_to_inverse
      rw [quoted_anywhere (ipMem R MB) (withTable (ipMem R MB) table) host1 (hostWithTable host1 (Slice.len table))]
      obtain ⟨ou, run, meaning⟩ := ok_of_spec (quoted_spec (withTable (ipMem R MB) table)
        (ownSources { c with mtu := 1280#usize, any_ip := false }) (withTaken4 e4 d) e6 g4 g6 valid
        (hostWithTable host1 (Slice.len table)) table rfl (le_refl _)
        (by rw [tableVal]; exact List.take_of_length_le (by rw [← tableVal]; exact le_refl _)) h
        { cast := .Ours, link := link } p (wire p.val) rfl info.well_formed info.header_len_eq info.total_len_eq
        info.ttl_eq info.source_eq info.destination_eq h8 (by nofun) addressed' ours broadcast)
      rw [run, WP.spec_ok]
      cases ou with
      | none => exact meaning
      | some up =>
        obtain ⟨pr, spec, te, quoted⟩ := meaning
        exact ⟨pr, spec, te, quoted.delivered, quoted.not_icmp, quoted.spec_dest, quoted.up_eq, quoted.read⟩)
    (fun checksum length => ⟨(quiet checksum length).1, fun ⟨kind, _⟩ => (quiet checksum length).2 kind⟩)
  rw [cfgEq] at result
  obtain ⟨a, h', out, act, run, ⟨protocol, accepted, received, paths, owed, answer, rerouted, after⟩, rest⟩ := result
  exact ⟨a, h', out, act, run,
    ⟨protocol, accepted, received, paths, owed, answer4_loopback.mp answer,
      by simpa only [Rerouted, firstHop_loopback] using rerouted, after⟩, rest⟩

#print axioms native_v4_deliver_icmp_taken

end StackGlue.Poll
