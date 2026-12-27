import UdpLayer.Effect.Own
import UdpLayer.Effect.Protocol
import UdpLayer.Effect.SocketReceivePort
import UdpLayer.Lemmas.Rfc.Checksum
import UdpLayer.Lemmas.Rfc.IpRecord
import UdpLayer.Lemmas.Sim.Errored
import UdpLayer.Lemmas.Sim.Quoted
import UdpLayer.Record.Build.Control
import UdpLayer.Record.Build.ReceivePort
import UdpLayer.Record.Build.TransportError
import DatagramsInterface.Effect.EndpointsAddresses

/-! # Effect of `Udp::report`

`ReportRuns`: every answer of `report` to an ICMP error: the reasons it drops
one, and the socket that sent the quoted datagram told of it. `report_spec`
and `report_up` are the only proofs that unfold `report`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc
open Machines Machines.Calls

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- What `report` reads of the datagram an error quotes, once nothing speaks
against acting on it: its addresses `source` and `destination`, its ports, and
that this host sent it. -/
structure QuotedRead (s : Udp X M P R AD) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (quoted : Slice U8) (source destination : fictionet_core.addresses.Address)
    (source_port destination_port : U16) : Prop where
  /-- The error is of UDP. -/
  protocol : e.protocol = PROTOCOL
  /-- It is no ICMPv4 Source Quench. -/
  not_quench : ¬ (Udp.Host.udpEndpointIsV6 e.control_endpoints = false ∧ e.icmp.kind = 4#u8)
  /-- The octets quoted. -/
  octets : fictionet_interface_datagrams.ErroredSharedASliceU8.quoted e = ok quoted
  /-- The addresses quoted. -/
  addresses : fictionet_interface_datagrams.DatagramEndpoints.addresses e.quoted_endpoints =
    ok (source, destination)
  /-- The source is this host's. -/
  own : Udp.own mem s source = ok true
  /-- No IPv6 datagram with a zero checksum is quoted. -/
  checksum : ¬ (Udp.Host.udpEndpointIsV6 e.control_endpoints = true ∧ zero_checksum quoted = ok true)
  /-- The ports, from the first four octets. -/
  ports : ∃ b0 b1 b2 b3 rest, quoted.val = b0 :: b1 :: b2 :: b3 :: rest ∧
    source_port.val = Udp.be16 ⟨b0.bv⟩ ⟨b1.bv⟩ ∧ destination_port.val = Udp.be16 ⟨b2.bv⟩ ⟨b3.bv⟩

/-- The error handed up is `e`, part by part. -/
structure ReportedAs (e : fictionet_interface_datagrams.Errored (Slice U8)) (quoted : Slice U8)
    (up : fictionet_interface_datagrams.TransportError (Slice U8) fictionet_interface_datagrams.IcmpMessage) :
    Prop where
  /-- The control message's source. -/
  source : fictionet_interface_datagrams.ErroredSharedASliceU8.source e = ok up.control.source
  /-- Its destination. -/
  destination : fictionet_interface_datagrams.ErroredSharedASliceU8.destination e = ok up.control.destination
  /-- The address it reached. -/
  specific : fictionet_interface_datagrams.ErroredSharedASliceU8.specific_destination e = ok up.control.spec_dest
  /-- Its IP header. -/
  header : fictionet_interface_datagrams.ErroredSharedASliceU8.header e = ok up.control.header
  /-- Its octets. -/
  bytes : fictionet_interface_datagrams.ErroredSharedASliceU8.bytes e = ok up.control.bytes
  /-- The quoted IP header. -/
  original : fictionet_interface_datagrams.ErroredSharedASliceU8.original_header e = ok up.original_header
  /-- Everything copied as it is. -/
  copied : up = UdpBuild.transportError
    (UdpBuild.control up.control.source up.control.destination e.hop_limit e.fragment_header
      up.control.header up.control.spec_dest up.control.bytes)
    e.protocol up.original_header quoted e.icmp

/-- The answers of `report`. -/
inductive ReportRuns (s : Udp X M P R AD) (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    fictionet_core.layer.Arrival
      (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
        fictionet_interface_datagrams.IcmpMessage)
      (fictionet_interface_datagrams.PortUnreachable (fictionet_interface_datagrams.Datagram (Slice U8))) → Prop
  /-- The error is not of UDP. -/
  | other_protocol (other : e.protocol ≠ PROTOCOL) : ReportRuns s e .Done
  /-- The error and the datagram quoted are of two IP versions. -/
  | mixed (differ : Udp.Host.udpEndpointIsV6 e.control_endpoints ≠ Udp.Host.udpEndpointIsV6 e.quoted_endpoints) :
      ReportRuns s e .Done
  /-- An ICMPv4 Source Quench. -/
  | quench (v4 : Udp.Host.udpEndpointIsV6 e.control_endpoints = false) (kind : e.icmp.kind = 4#u8) :
      ReportRuns s e .Done
  /-- The quoted source is not this host's. -/
  | elsewhere {source destination : fictionet_core.addresses.Address}
      (addresses : fictionet_interface_datagrams.DatagramEndpoints.addresses e.quoted_endpoints =
        ok (source, destination))
      (other : Udp.own mem s source = ok false) : ReportRuns s e .Done
  /-- Fewer than four octets are quoted. -/
  | short {quoted : Slice U8} (read : fictionet_interface_datagrams.ErroredSharedASliceU8.quoted e = ok quoted) (short : quoted.length < 4) :
      ReportRuns s e .Done
  /-- An IPv6 datagram with a zero checksum is quoted. -/
  | zero_checksum {quoted : Slice U8} (read : fictionet_interface_datagrams.ErroredSharedASliceU8.quoted e = ok quoted)
      (long : 4 ≤ quoted.length)
      (v6 : Udp.Host.udpEndpointIsV6 e.control_endpoints = true) (zero : zero_checksum quoted = ok true) :
      ReportRuns s e .Done
  /-- No socket sent the datagram quoted. -/
  | unsent {quoted : Slice U8} {source destination : fictionet_core.addresses.Address} {sp dp : U16}
      (read : QuotedRead mem s e quoted source destination sp dp)
      (sender : Udp.sender mem s sp source destination dp = ok none) : ReportRuns s e .Done
  /-- The socket that sent it is told. -/
  | up {quoted : Slice U8} {source destination : fictionet_core.addresses.Address} {sp dp : U16}
      {row : Usize} {sock : Socket M P}
      {err : fictionet_interface_datagrams.TransportError (Slice U8) fictionet_interface_datagrams.IcmpMessage}
      (read : QuotedRead mem s e quoted source destination sp dp)
      (sender : Udp.sender mem s sp source destination dp = ok (some row))
      (slot : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows row = ok (some sock)) (reported : ReportedAs e quoted err) :
      ReportRuns s e (.Up (.Icmp row
        (UdpBuild.receivePort sock.port (address := sock.address) (remote := sock.remote)) err))

/-- The port two octets make, as `report` reads it. -/
private theorem port_read (high low : U8) : ∃ z port : U16,
    core.convert.num.FromU16U8.from high <<< 8#i32 = ok z ∧
    z ||| core.convert.num.FromU16U8.from low = port ∧ port.val = Udp.be16 ⟨high.bv⟩ ⟨low.bv⟩ := by
  obtain ⟨z, shifted, value⟩ := shift8 (core.convert.num.FromU16U8.from high) (by
    rw [core.convert.num.FromU16U8.from_val_eq]; scalar_tac)
  rw [core.convert.num.FromU16U8.from_val_eq] at value
  exact ⟨z, _, shifted, rfl, by rw [or_low z low high.val value, be16_val]⟩

/-- Four octets or more, one by one. -/
theorem four_octets {quoted : Slice U8} (long : 4 ≤ quoted.length) :
    ∃ b0 b1 b2 b3 rest, quoted.val = b0 :: b1 :: b2 :: b3 :: rest := by
  have long' : 4 ≤ quoted.val.length := long
  generalize quoted.val = l at long'
  match l, long' with
  | b0 :: b1 :: b2 :: b3 :: rest, _ => exact ⟨b0, b1, b2, b3, rest, rfl⟩

/-- `report` answers every error, as `ReportRuns` says. -/
theorem report_spec (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {s : Udp X M P R AD} {n : Usize}
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n) {a : UdpEffect.AddressLists}
    (addresses : UdpEffect.ReadsAs mem.AddressListInst s.addresses a)
    (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    ∃ answer, Udp.report mem s e = ok answer ∧ ReportRuns mem s e answer := by
  by_cases protocol : e.protocol = PROTOCOL
  swap
  · exact ⟨.Done, by unfold Udp.report; simp [protocol], .other_protocol protocol⟩
  have isUdp : (e.protocol != PROTOCOL) = false := bne_eq_false_iff_eq.mpr protocol
  obtain ⟨header, readHeader, _⟩ := errored_header_total e
  obtain ⟨bytes, readBytes, _⟩ := errored_bytes_total e
  obtain ⟨original, readOriginal, _⟩ := errored_original_header_total e
  obtain ⟨quoted, readQuoted, _⟩ := errored_quoted_total e
  obtain ⟨⟨source, destination⟩, readAddresses⟩ :
      ∃ pair, fictionet_interface_datagrams.DatagramEndpoints.addresses e.quoted_endpoints = ok pair :=
    ⟨_, DatagramsEffect.endpoints_addresses_eq _⟩
  have own := UdpEffect.own_eq mem s addresses source
  obtain ⟨zero, readZero⟩ : ∃ zero, fictionet_layer_udp.zero_checksum quoted = ok zero :=
    ⟨_, zero_checksum_spec quoted⟩
  have same_ : ∀ control quotes, e.control_endpoints = control → e.quoted_endpoints = quotes →
      ({ e with control_endpoints := control, quoted_endpoints := quotes } :
        fictionet_interface_datagrams.Errored (Slice U8)) = e := by rintro _ _ rfl rfl; rfl
  have pair := readAddresses
  by_cases family : Udp.Host.udpEndpointIsV6 e.control_endpoints = Udp.Host.udpEndpointIsV6 e.quoted_endpoints
  swap
  · refine ⟨.Done, ?_, .mixed family⟩
    unfold Udp.report
    cases control : e.control_endpoints <;> cases quotes : e.quoted_endpoints <;>
      simp [control, quotes, Udp.Host.udpEndpointIsV6] at family <;>
      simp [isUdp, readHeader, readBytes, readOriginal, readQuoted]
  cases control : e.control_endpoints <;> cases quotes : e.quoted_endpoints <;>
    simp only [control, quotes, Udp.Host.udpEndpointIsV6, Bool.true_eq_false, Bool.false_eq_true] at family
  all_goals
    have same_ := same_ _ _ control quotes
    rw [quotes] at pair
    by_cases kind : e.icmp.kind = 4#u8
    all_goals try
      exact ⟨.Done, by unfold Udp.report; simp [isUdp, readHeader, readBytes, readOriginal, readQuoted, control, quotes, same_, errored_message_total, kind], .quench (by rw [control]; rfl) kind⟩
  all_goals
    have notQuench : ¬ (Udp.Host.udpEndpointIsV6 e.control_endpoints = false ∧ e.icmp.kind = 4#u8) := by
      simp [control, Udp.Host.udpEndpointIsV6, kind]
    by_cases held : UdpEffect.holdsOf s.source4 s.source6 a source = true
    swap
    · exact ⟨.Done, by unfold Udp.report; simp [isUdp, readHeader, readBytes, readOriginal, readQuoted, control, quotes, errored_message_total, kind, pair, own, held],
        .elsewhere readAddresses (by rw [own]; simp [held])⟩
    by_cases short : quoted.length < 4
    · exact ⟨.Done, by unfold Udp.report; simp [isUdp, readHeader, readBytes, readOriginal, readQuoted, control, quotes, same_, errored_message_total, kind, pair, own, held, short],
        .short readQuoted short⟩
    have long : 4 ≤ quoted.length := Nat.le_of_not_gt short
    cases zero
    all_goals try
      exact ⟨.Done, by
            unfold Udp.report; simp [isUdp, readHeader, readBytes, readOriginal, readQuoted, control, quotes, same_, errored_message_total, kind, pair, own, held, short, readZero],
          .zero_checksum readQuoted long (by rw [control]; rfl) readZero⟩
  all_goals
    have checksum : ¬ (Udp.Host.udpEndpointIsV6 e.control_endpoints = true ∧
        fictionet_layer_udp.zero_checksum quoted = ok true) := by
      simp [control, Udp.Host.udpEndpointIsV6, readZero]
    obtain ⟨b0, b1, b2, b3, rest, octets⟩ := four_octets long
    have at0 : Slice.index_usize quoted 0#usize = ok b0 := by
      rw [index_ok quoted 0#usize (by change 0 < _; omega)]; simp [octets]
    have at1 : Slice.index_usize quoted 1#usize = ok b1 := by
      rw [index_ok quoted 1#usize (by change 1 < _; omega)]; simp [octets]
    have at2 : Slice.index_usize quoted 2#usize = ok b2 := by
      rw [index_ok quoted 2#usize (by change 2 < _; omega)]; simp [octets]
    have at3 : Slice.index_usize quoted 3#usize = ok b3 := by
      rw [index_ok quoted 3#usize (by change 3 < _; omega)]; simp [octets]
    obtain ⟨z0, sp, shifted0, port0, spVal⟩ := port_read b0 b1
    obtain ⟨z2, dp, shifted2, port2, dpVal⟩ := port_read b2 b3
    have read : QuotedRead mem s e quoted source destination sp dp :=
      { protocol := protocol, not_quench := notQuench, octets := readQuoted, addresses := readAddresses
        own := by rw [own, held], checksum := checksum, ports := ⟨b0, b1, b2, b3, rest, octets, spVal, dpVal⟩ }
    obtain ⟨found, sender, at_⟩ := sender_spec (X := X) mem s sp source destination dp n count (fun i => by
      obtain ⟨value, _, access⟩ := laws.law.agree s.rows i
      exact ⟨value, access.row⟩)
    cases found with
    | none =>
      exact ⟨.Done, by
          unfold Udp.report
          simp [isUdp, readHeader, readBytes, readOriginal, readQuoted, control, quotes, same_, errored_message_total, kind, pair, own, held, short, readZero, at0, at1, at2, at3,
            lift, shifted0, shifted2, port0, port2, sender],
        .unsent read sender⟩
    | some row =>
      obtain ⟨_, sock, found⟩ := at_
      have slot := found.row
      obtain ⟨src, srcRead, _⟩ := errored_source_total e
      obtain ⟨dst, dstRead, _⟩ := errored_destination_total e
      obtain ⟨specific, specificRead, _⟩ := errored_specific_destination_total e
      refine ⟨_, ?_, .up (err := UdpBuild.transportError
        (UdpBuild.control src dst e.hop_limit e.fragment_header header specific bytes)
        e.protocol original quoted e.icmp) read sender slot
        { source := srcRead, destination := dstRead, specific := specificRead, header := readHeader
          bytes := readBytes, original := readOriginal, copied := rfl }⟩
      unfold Udp.report
      simp [isUdp, readHeader, readBytes, readOriginal, readQuoted, control, quotes, same_, errored_message_total, kind, pair, own, held, short, readZero, at0, at1, at2, at3,
        lift, shifted0, shifted2, port0, port2, sender, slot, srcRead, dstRead, specificRead,
        UdpEffect.socket_receive_port_eq]

/-- What `report` hands up is an ICMP error for a socket that has a port. -/
theorem report_up (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {s : Udp X M P R AD}
    {e : fictionet_interface_datagrams.Errored (Slice U8)} {report} (run : Udp.report mem s e = ok (.Up report)) :
    ∃ row sent error sock, report = .Icmp row sent error ∧
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows row = ok (some sock) ∧ sock.port ≠ 0#u16 := by
  unfold Udp.report at run
  split at run
  · nomatch Library.ok_inj run
  iterate 4 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  iterate 2 obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  split at run
  · nomatch Library.ok_inj run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · nomatch Library.ok_inj run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  swap; · nomatch Library.ok_inj run
  split at run
  · nomatch Library.ok_inj run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · nomatch Library.ok_inj run
  iterate 12 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨found, sender, run⟩ := Library.bind_ok_inv run
  split at run
  · nomatch Library.ok_inj run
  obtain ⟨sock, at_⟩ := sender_found mem (fun i =>
    let ⟨value, _, access⟩ := laws.law.agree s.rows i
    ⟨value, access.row⟩) sender
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · nomatch Library.ok_inj run
  iterate 4 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  exact ⟨_, _, _, sock, (fictionet_core.layer.Arrival.Up.inj (Library.ok_inj run)).symm, at_.row,
    at_.port_eq ▸ at_.port_ne⟩

end UdpLayerSim
