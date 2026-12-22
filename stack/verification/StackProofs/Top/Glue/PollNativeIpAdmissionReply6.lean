import StackProofs.Top.Glue.PollNativeIpAdmissionSend6
import StackProofs.Top.Glue.PollNativeIpAdmissionTaken6

/-! The IPv6 replies and errors. An Echo Reply goes from the address the request went
to; an error from the destination when the node holds it, else from its first address.
Each call makes at most one message, which the host's own check keeps. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {view : IpAdmissionView}

/-- An IPv6 Echo Reply to a packet the host takes. -/
theorem made_v6_echo (laws : MemLaws mem) (reads : IpAdmissionReads mem host view)
    {header : fictionet_proto_ip.ipv6.Packet} {at_ : Usize} {request : fictionet_proto_ip.icmp.Echo}
    {packet : Slice U8} (source : view.sends6 header.destination = true)
    (run : v6.echo mem host header at_ request packet = ok after) :
    IpAdmissionMade mem view (Control6Of header.destination header.source) host after := by
  unfold v6.echo at run
  split at run
  · rw [← Library.ok_inj run]; exact .none reads
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  simp only [lift, bind_ok] at run
  exact made_v6_send laws reads source run

/-- The part of `v6::report` after the source is chosen: the route is asked for, then the
rate limit, and the packet is quoted. -/
private def quoted (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (invoking : Array (Slice U8) 3#usize)
    (first : Slice U8) (ends : U128 × U128) (error : fictionet_proto_ip.icmp.Message) :
    Result (Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) := do
  let o ← Host.next_hop6 mem host ends.1
  if core.option.Option.is_none o then ok host
  else if host.icmp.len >= host.icmp.count then ok host
  else do
    let (b, l) ← icmp.Limit.take host.limit now
    if b then do
      let i ← v6.MTU_MIN - v6.HEADER
      let room ← i - 8#usize
      let one ← v6.cut first room
      let s1 ← Array.index_usize invoking 1#usize
      let i2 ← room - Slice.len one
      let second ← v6.cut s1 i2
      let s2 ← Array.index_usize invoking 2#usize
      let i4 ← room - Slice.len one
      let i6 ← i4 - Slice.len second
      let third ← v6.cut s2 i6
      v6.send mem { host with limit := l } ends error (Array.make 3#usize [one, second, third]) room
    else ok { host with limit := l }

private theorem made_quoted (laws : MemLaws mem) (reads : IpAdmissionReads mem host view)
    {now : U64} {invoking : Array (Slice U8) 3#usize} {first : Slice U8} {ends : U128 × U128}
    {error : fictionet_proto_ip.icmp.Message} (source : view.sends6 ends.2 = true)
    (run : quoted mem host now invoking first ends error = ok after) :
    IpAdmissionMade mem view (Control6Of ends.2 ends.1) host after := by
  unfold quoted at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · rw [← Library.ok_inj run]; exact .none reads
  split at run
  · rw [← Library.ok_inj run]; exact .none reads
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  split at run
  · iterate 10 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    exact IpAdmissionMade.of_limits (made_v6_send laws (reads.limits _ host.limit4) source run)
  · rw [← Library.ok_inj run]
    exact IpAdmissionMade.of_limits (.none (reads.limits _ host.limit4))

/-- The Echo Reply to a packet that reassembly completed, for a unicast destination the host
sends from. -/
theorem made_v6_echo_whole_own (laws : MemLaws mem) (reads : IpAdmissionReads mem host view)
    {header : fictionet_proto_ip.ipv6.Packet} {at_ : Usize} {packet : Slice U8}
    (own : v6.multicast header.destination = ok false → view.sends6 header.destination = true)
    (run : v6.echo_whole mem host header at_ packet = ok after) :
    IpAdmissionMade mem view (Control6Of header.destination header.source) host after := by
  have nothing (run : ok host = ok after) :
      IpAdmissionMade mem view (Control6Of header.destination header.source) host after := by
    rw [← Library.ok_inj run]; exact .none reads
  unfold v6.echo_whole at run
  obtain ⟨read, _, run⟩ := Library.bind_ok_inv run
  cases read with
  | none => exact nothing run
  | some message =>
    cases message with
    | V6EchoRequest _ request =>
      obtain ⟨group, unicast, run⟩ := Library.bind_ok_inv run
      cases group with
      | true => exact nothing run
      | false => exact made_v6_echo laws reads (own unicast) run
    | _ => exact nothing run

/-- The Echo Reply to a packet that reassembly completed, for a destination the host takes. -/
theorem made_v6_echo_whole (laws : MemLaws mem) (reads : IpAdmissionReads mem host view)
    {header : fictionet_proto_ip.ipv6.Packet} {at_ : Usize} {packet : Slice U8}
    (taken : v6.Host.for_us6 mem host header.destination = ok true)
    (run : v6.echo_whole mem host header at_ packet = ok after) :
    IpAdmissionMade mem view (Control6Of header.destination header.source) host after :=
  made_v6_echo_whole_own laws reads (reads.sends6_of_for_us6 taken) run

/-- The ICMPv6 messages of a packet: only an Echo Request is answered, from the address it
went to, when the host sends from it. -/
theorem made_v6_icmp_own (laws : MemLaws mem) (reads : IpAdmissionReads mem host view)
    {now : U64} {fragments : Bool} {packet : Slice U8} {arrival : _}
    (own : ∀ header, fictionet_proto_ip.ipv6.decode
        fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes packet = ok (.Ok header) →
      v6.multicast header.destination = ok false → view.sends6 header.destination = true)
    (run : v6.icmp mem host now fragments packet = ok (arrival, after)) :
    IpAdmissionMade mem view (fun frame => ∃ header, fictionet_proto_ip.ipv6.decode
        fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes packet = ok (.Ok header) ∧
      Control6Of header.destination header.source frame) host after := by
  have nothing {about : StackBoundary.Frame → Prop} {other : _} (run : ok (other, host) = ok (arrival, after)) :
      IpAdmissionMade mem view about host after := by
    rw [← (Library.ok_pair_inj run).2]; exact .none reads
  unfold v6.icmp at run
  obtain ⟨decoded, parse, run⟩ := Library.bind_ok_inv run
  cases decoded with
  | Err _ => exact nothing run
  | Ok header =>
    dsimp only at run
    split at run
    swap
    · exact nothing run
    swap
    · exact nothing run
    swap
    · exact nothing run
    obtain ⟨read, _, run⟩ := Library.bind_ok_inv run
    cases read with
    | none => exact nothing run
    | some message =>
      cases message with
      | V6EchoRequest _ request =>
        obtain ⟨group, unicast, run⟩ := Library.bind_ok_inv run
        cases group with
        | true => exact nothing run
        | false =>
          obtain ⟨_, echoed, run⟩ := Library.bind_ok_inv run
          rw [← (Library.ok_pair_inj run).2]
          exact (made_v6_echo laws reads (own header parse unicast)
            echoed).mono fun _ is => ⟨header, parse, is⟩
      | _ =>
        dsimp only at run
        repeat' first
          | exact nothing run
          | split at run
          | obtain ⟨_, _, run⟩ := Library.bind_ok_inv run

/-- The ICMPv6 messages of a packet the host takes: only an Echo Request is answered, from
the address it went to. -/
theorem made_v6_icmp (laws : MemLaws mem) (reads : IpAdmissionReads mem host view)
    {now : U64} {fragments : Bool} {packet : Slice U8} {arrival : _}
    (taken : ∀ header, fictionet_proto_ip.ipv6.decode
        fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes packet = ok (.Ok header) →
      v6.Host.for_us6 mem host header.destination = ok true)
    (run : v6.icmp mem host now fragments packet = ok (arrival, after)) :
    IpAdmissionMade mem view (fun frame => ∃ header, fictionet_proto_ip.ipv6.decode
        fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes packet = ok (.Ok header) ∧
      Control6Of header.destination header.source frame) host after :=
  made_v6_icmp_own laws reads (fun header parse => reads.sends6_of_for_us6 (taken header parse)) run

/-- What an ICMPv6 error is: it goes to the source of the packet it is about, from that
packet's destination when the node holds it, and always from an address it holds. -/
def ErrorAbout6 (view : IpAdmissionView) (invoking : Array (Slice U8) 3#usize)
    (frame : StackBoundary.Frame) : Prop :=
  ∃ first fixed source, Array.index_usize invoking 0#usize = ok first ∧
    fictionet_proto_ip.ipv6.fixed first = ok (some fixed) ∧ view.holds6 source = true ∧
    (view.holds6 fixed.destination = true → source = fixed.destination) ∧
    Control6Of source fixed.source frame

/-- Every ICMPv6 error. -/
theorem made_v6_report (laws : MemLaws mem) (reads : IpAdmissionReads mem host view)
    {now : U64} {cast : fictionet_interface_packets.LinkCast} {invoking : Array (Slice U8) 3#usize}
    {report : v6.Report6} (run : v6.report mem host now cast invoking report = ok after) :
    IpAdmissionMade mem view (ErrorAbout6 view invoking) host after := by
  have nothing (run : ok host = ok after) :
      IpAdmissionMade mem view (ErrorAbout6 view invoking) host after := by
    rw [← Library.ok_inj run]; exact .none reads
  unfold v6.report at run
  obtain ⟨first, whole, run⟩ := Library.bind_ok_inv run
  obtain ⟨decoded, parse, run⟩ := Library.bind_ok_inv run
  cases decoded with
  | none => exact nothing run
  | some fixed =>
    have answered
        (run : (do
          let own ← v6.Host.own6 mem host fixed.destination
          if own then quoted mem host now invoking first (fixed.source, fixed.destination) report.error
          else if host.v6_len > 0#usize then do
            let s1 ← mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6
            let c ← Slice.index_usize s1 0#usize
            quoted mem host now invoking first (fixed.source, c.address) report.error
          else ok host) = ok after) :
        IpAdmissionMade mem view (ErrorAbout6 view invoking) host after := by
      rw [reads.own6_run, bind_ok] at run
      cases own : view.holds6 fixed.destination with
      | true =>
        simp only [own, ↓reduceIte] at run
        exact (made_quoted laws reads (ends := (fixed.source, fixed.destination))
          (IpAdmissionView.sends6_of_held own) run).mono fun _ is =>
            ⟨first, fixed, _, whole, parse, own, fun _ => rfl, is⟩
      | false =>
        simp only [own, Bool.false_eq_true, ↓reduceIte] at run
        split at run
        · rename_i some_
          obtain ⟨_, read, run⟩ := Library.bind_ok_inv run
          obtain ⟨cidr, found, run⟩ := Library.bind_ok_inv run
          have held := reads.holds6_of_place read some_ found
          exact (made_quoted laws reads (ends := (fixed.source, cidr.address))
            (IpAdmissionView.sends6_of_held held) run).mono fun _ is =>
              ⟨first, fixed, _, whole, parse, held, fun yes => absurd (own.symm.trans yes) Bool.false_ne_true, is⟩
        · exact nothing run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    by_cases bad : ((decide (fixed.source = 0#u128) || decide (fixed.source = 1#u128)) || ‹Bool›) = true
    · exact nothing ((ite_eq_left bad).symm.trans run)
    replace run := (ite_eq_right bad).symm.trans run
    obtain ⟨group, _, run⟩ := Library.bind_ok_inv run
    cases cast with
    | Unicast =>
      by_cases quiet : ((group || (¬ true)) && (¬ report.group)) = true
      · exact nothing ((ite_eq_left quiet).symm.trans run)
      · exact answered ((ite_eq_right quiet).symm.trans run)
    | Multicast | Broadcast =>
      by_cases quiet : ((group || (¬ false)) && (¬ report.group)) = true
      · exact nothing ((ite_eq_left quiet).symm.trans run)
      · exact answered ((ite_eq_right quiet).symm.trans run)

/-- An ICMPv6 error about a packet a transport refused. -/
theorem made_v6_refused (laws : MemLaws mem) (reads : IpAdmissionReads mem host view)
    {now : U64} {cast : fictionet_interface_packets.LinkCast} {packet : Slice U8} {why : Refused}
    (run : v6.refused mem host now cast packet why = ok after) :
    IpAdmissionMade mem view (fun frame => ∃ invoking, ErrorAbout6 view invoking frame) host after := by
  have nothing (run : ok host = ok after) : IpAdmissionMade mem view (fun frame => ∃ invoking, ErrorAbout6 view invoking frame) host after := by
    rw [← Library.ok_inj run]; exact .none reads
  unfold v6.refused at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  swap
  · exact nothing run
  split at run
  · split at run
    · exact nothing run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    simp only [lift, bind_ok] at run
    exact (made_v6_report laws reads run).mono fun _ is => ⟨_, is⟩
  all_goals exact nothing run

/-- An ICMPv6 Time Exceeded. -/
theorem made_v6_timed_out (laws : MemLaws mem) (reads : IpAdmissionReads mem host view)
    {gathered : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {slot : Usize} {now : U64}
    (run : v6.timed_out mem host gathered slot now = ok after) :
    IpAdmissionMade mem view (fun frame => ∃ invoking, ErrorAbout6 view invoking frame) host after := by
  have nothing (run : ok host = ok after) : IpAdmissionMade mem view (fun frame => ∃ invoking, ErrorAbout6 view invoking frame) host after := by
    rw [← Library.ok_inj run]; exact .none reads
  unfold v6.timed_out at run
  iterate 6 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  simp only [lift, bind_ok] at run
  split at run
  · exact (made_v6_report laws reads run).mono fun _ is => ⟨_, is⟩
  rename_i found _
  obtain ⟨_, _⟩ := found
  simp only [Std.uncurry_apply_pair] at run
  split at run
  · split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · exact nothing run
      · exact (made_v6_report laws reads run).mono fun _ is => ⟨_, is⟩
    · exact (made_v6_report laws reads run).mono fun _ is => ⟨_, is⟩
  · exact (made_v6_report laws reads run).mono fun _ is => ⟨_, is⟩

/-- An ICMPv6 Parameter Problem about a packet with a fault. -/
theorem made_v6_parameter (laws : MemLaws mem) (reads : IpAdmissionReads mem host view)
    {now : U64} {cast : fictionet_interface_packets.LinkCast} {packet : Slice U8} {problem : v6.Problem}
    (run : v6.parameter mem host now cast packet problem = ok after) :
    IpAdmissionMade mem view (fun frame => ∃ invoking, ErrorAbout6 view invoking frame) host after := by
  have nothing (run : ok host = ok after) : IpAdmissionMade mem view (fun frame => ∃ invoking, ErrorAbout6 view invoking frame) host after := by
    rw [← Library.ok_inj run]; exact .none reads
  unfold v6.parameter at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · exact nothing run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  simp only [lift, bind_ok] at run
  split at run
  · exact (made_v6_report laws reads run).mono fun _ is => ⟨_, is⟩
  rename_i found _
  obtain ⟨_, _⟩ := found
  simp only [Std.uncurry_apply_pair] at run
  split at run
  · split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · exact nothing run
      · exact (made_v6_report laws reads run).mono fun _ is => ⟨_, is⟩
    · exact (made_v6_report laws reads run).mono fun _ is => ⟨_, is⟩
  · exact (made_v6_report laws reads run).mono fun _ is => ⟨_, is⟩

#print axioms made_v6_echo
#print axioms made_v6_echo_whole
#print axioms made_v6_icmp
#print axioms made_v6_report
#print axioms made_v6_refused
#print axioms made_v6_timed_out
#print axioms made_v6_parameter

end StackGlue.Poll
