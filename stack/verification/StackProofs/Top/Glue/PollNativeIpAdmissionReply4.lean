import StackProofs.Top.Glue.PollNativeIpAdmissionSend4
import StackProofs.Top.Glue.PollNativeIpAdmissionTaken4

/-! The IPv4 replies and errors: Echo Reply, Destination Unreachable, Time Exceeded.
Each makes at most one message, which the host's own check keeps. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {view : IpAdmissionView}

/-- An IPv4 Echo Reply, for any header. -/
theorem made_v4_echo (laws : MemLaws mem) (reads : IpAdmissionReads mem host view)
    {header : fictionet_proto_ip.ipv4.Header} {request : fictionet_proto_ip.icmp.Echo} {packet : Slice U8}
    (run : v4.echo mem host header request packet = ok after) :
    IpAdmissionMade mem view (Datagram4Of 1 header.destination header.source) host after := by
  unfold v4.echo at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · rw [← Library.ok_inj run]; exact .none reads
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · rw [← Library.ok_inj run]; exact .none reads
  rw [reads.sends4_run, bind_ok] at run
  split at run
  swap
  · rw [← Library.ok_inj run]; exact .none reads
  rename_i source
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  simp only [lift, bind_ok] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  exact made_v4_send laws reads source run

private theorem may_report4_ours {source : U32} {cast : v4.Cast4}
    {link : fictionet_interface_packets.LinkCast} (run : v4.may_report4 source cast link = ok true) :
    cast = .Ours := by
  unfold v4.may_report4 at run
  cases cast with
  | Ours => rfl
  | _ =>
    simp only [bind_ok, Bool.false_and] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run

/-- Every IPv4 error about a datagram that came: from the datagram's destination. -/
theorem made_v4_report (laws : MemLaws mem) (reads : IpAdmissionReads mem host view)
    {now : U64} {cast : fictionet_interface_packets.LinkCast} {header : fictionet_proto_ip.ipv4.Header}
    {packet : Slice U8} {error : fictionet_proto_ip.icmp.Message}
    (run : v4.report mem host now cast header packet error = ok after) :
    IpAdmissionMade mem view (Datagram4Of 1 header.destination header.source) host after := by
  unfold v4.report at run
  obtain ⟨to_, classified, run⟩ := Library.bind_ok_inv run
  obtain ⟨may, allowed, run⟩ := Library.bind_ok_inv run
  split at run
  swap
  · rw [← Library.ok_inj run]; exact .none reads
  rename_i yes
  rw [yes] at allowed
  rw [may_report4_ours allowed] at classified
  have source := reads.sends4_of_ours classified
  have sent {limit : icmp.Limit} {quote : Slice U8}
      (run : v4.send mem { host with limit4 := limit } (header.destination, header.source) error quote =
        ok after) : IpAdmissionMade mem view (Datagram4Of 1 header.destination header.source) host after :=
    IpAdmissionMade.of_limits (made_v4_send laws (reads.limits host.limit limit) source run)
  have held {limit : icmp.Limit} (run : ok { host with limit4 := limit } = ok after) :
      IpAdmissionMade mem view (Datagram4Of 1 header.destination header.source) host after := by
    rw [← Library.ok_inj run]
    exact IpAdmissionMade.of_limits (.none (reads.limits host.limit limit))
  split at run
  · rw [← Library.ok_inj run]; exact .none reads
  split at run
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · rw [← Library.ok_inj run]; exact .none reads
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    split at run
    swap
    · exact held run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    exact sent run
  · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    split at run
    swap
    · exact held run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    exact sent run

/-- An IPv4 Destination Unreachable. -/
theorem made_v4_refused (laws : MemLaws mem) (reads : IpAdmissionReads mem host view)
    {now : U64} {cast : fictionet_interface_packets.LinkCast} {packet : Slice U8} {why : Refused}
    (run : v4.refused mem host now cast packet why = ok after) :
    IpAdmissionMade mem view (fun frame => ∃ header, v4.taken packet = ok (some header) ∧
      Datagram4Of 1 header.destination header.source frame) host after := by
  unfold v4.refused at run
  obtain ⟨decoded, parse, run⟩ := Library.bind_ok_inv run
  cases decoded with
  | none => rw [← Library.ok_inj run]; exact .none reads
  | some header =>
  dsimp only at run
  split at run
  · rw [← Library.ok_inj run]; exact .none reads
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  exact (made_v4_report laws reads run).mono fun _ is => ⟨header, parse, is⟩

/-- An IPv4 Time Exceeded, from the destination or from another held address. -/
theorem made_v4_timed_out (laws : MemLaws mem) (reads : IpAdmissionReads mem host view)
    {gathered : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {slot : Usize} {now : U64}
    (run : v4.timed_out mem host gathered slot now = ok after) :
    IpAdmissionMade mem view (fun frame => ∃ found source, reasm.Reassembly.slot mem gathered slot = ok found ∧
      (source = UScalar.cast .U32 found.key.destination ∨ view.holds4 source = true) ∧
      Datagram4Of 1 source (UScalar.cast .U32 found.key.source) frame)
      host after := by
  have nothing {about : StackBoundary.Frame → Prop} (run : ok host = ok after) :
      IpAdmissionMade mem view about host after := by
    rw [← Library.ok_inj run]; exact .none reads
  unfold v4.timed_out at run
  obtain ⟨found, read, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  split at run
  swap
  · exact nothing run
  split at run
  · exact nothing run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · exact nothing run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  simp only [lift, bind_ok] at run
  obtain ⟨cast, classified, run⟩ := Library.bind_ok_inv run
  obtain ⟨may, allowed, run⟩ := Library.bind_ok_inv run
  split at run
  swap
  · exact nothing run
  rename_i yes
  rw [yes] at allowed
  rw [may_report4_ours allowed] at classified
  have ours := reads.sends4_of_ours classified
  have sent {quote : Slice U8} (run : (do
      let source ← v4.source_for_error4 mem host (UScalar.cast .U32 found.key.destination)
        (UScalar.cast .U32 found.key.source)
      v4.send mem host (source, UScalar.cast .U32 found.key.source) (.V4TimeExceeded 1#u8) quote) =
        ok after) : IpAdmissionMade mem view (fun frame => ∃ found source, reasm.Reassembly.slot mem gathered slot = ok found ∧
        (source = UScalar.cast .U32 found.key.destination ∨ view.holds4 source = true) ∧
        Datagram4Of 1 source (UScalar.cast .U32 found.key.source) frame)
      host after := by
    obtain ⟨source, picked, run⟩ := Library.bind_ok_inv run
    have which := reads.source_for_error4_picks picked
    have sends : view.sends4 source = true := by
      rcases which with same | held
      · rw [same]; exact ours
      · exact IpAdmissionView.sends4_of_held held
    exact (made_v4_send laws reads sends run).mono fun _ is => ⟨found, source, read, which, is⟩
  split at run
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · exact nothing run
    exact sent run
  · exact sent run

#print axioms made_v4_echo
#print axioms made_v4_report
#print axioms made_v4_refused
#print axioms made_v4_timed_out

end StackGlue.Poll
