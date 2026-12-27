import FictionetLayerUdp.Groups.Udp_queue_arrival
import UdpLayer.Effect.ChecksumOk
import UdpLayer.Effect.SourceInvalid
import UdpLayer.Effect.FindAcquiring
import UdpLayer.Effect.Specific
import UdpLayer.Effect.QueueArrival
import Library
import FictionetLayerUdp.Groups.Udp_take
import FictionetLayerUdp.Groups.Udp_take_acquiring

/-! # `Udp.take_acquiring`, the one place proofs read it

`Udp.take_acquiring mem self d` handles an incoming datagram delivered while
acquiring an address (`Specific::Acquiring`): it extracts addresses and bytes,
parses the UDP header (`datagram::read`), checks the checksum (`checksum_ok`)
and source address (`source_invalid`), looks up a matching acquiring socket
(`Udp.find_acquiring`), computes `specific`, and queues the arrival
(`Udp.queue_arrival`).

`take_acquiring_effect` states its run as `TakeAcquiringRun`. This is the only file that unfolds
`Udp.take_acquiring`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- Result type returned by `Udp.take_acquiring`, `Udp.take`, and `Takes.arrive`. -/
abbrev TakeArrival :=
  fictionet_core.layer.Arrival
    (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
      fictionet_interface_datagrams.IcmpMessage)
    (fictionet_interface_datagrams.PortUnreachable
      (fictionet_interface_datagrams.Datagram (Slice U8)))

/-- Extracting the IP addresses, UDP datagram slice, and parsed UDP header from `d`. -/
structure TakeDecode (d : fictionet_interface_datagrams.Datagram (Slice U8))
    (source destination : fictionet_core.addresses.Address) (bytes : Slice U8)
    (r : core.result.Result (fictionet_proto_udp.datagram.Datagram)
      fictionet_proto_udp.datagram.Refusal) : Prop where
  /-- Source and destination addresses from the IP datagram. -/
  addrs : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses d =
    ok (source, destination)
  /-- UDP datagram octets from the IP datagram. -/
  datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram d = ok bytes
  /-- UDP header parse. -/
  read : fictionet_proto_udp.datagram.read bytes = ok r

/-- A parsed datagram that passed both `checksum_ok` and `source_invalid`. -/
structure TakeValid (d : fictionet_interface_datagrams.Datagram (Slice U8))
    (source destination : fictionet_core.addresses.Address) (bytes : Slice U8)
    (d1 : fictionet_proto_udp.datagram.Datagram) (s : Slice U8)
    : Prop where
  /-- Address, slice, and header decode. -/
  decode : TakeDecode d source destination bytes (.Ok d1)
  /-- Prefix slice matching the UDP length field. -/
  trim : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
    bytes { «end» := Slice.len d1.octets } = ok s
  /-- Checksum check accepted. -/
  checksum_run : ChecksumOkRun source destination s true
  /-- Source check accepted (`false` = not invalid). -/
  source_run : SourceInvalidRun source d false

/-- Reading the source and destination port numbers from a parsed UDP header. -/
structure TakePorts (d1 : fictionet_proto_udp.datagram.Datagram)
    (source_port port : U16) : Prop where
  /-- Source port read. -/
  src : fictionet_pz.byteorder.U16.get d1.header.source = ok source_port
  /-- Destination port read. -/
  dst : fictionet_pz.byteorder.U16.get d1.header.destination = ok port

/-- Computing `specific` and queueing a matched acquiring arrival onto row `at_`. -/
inductive TakeAcquiringQueue {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (self : Udp X M P R AD) (at_ : Usize)
    (d : fictionet_interface_datagrams.Datagram (Slice U8)) (s : Slice U8)
    (source destination : fictionet_core.addresses.Address) (source_port : U16) :
    Udp X M P R AD → Prop
  | mk {sp : Option fictionet_core.addresses.Address} {self1 : Udp X M P R AD}
      (spec_run : SpecificRun destination d sp)
      (queue_run : QueueArrivalRun mem self at_ d s (source, destination) source_port sp self1) :
      TakeAcquiringQueue mem self at_ d s source destination source_port self1

/-- What a run of `Udp.take_acquiring` answers. -/
inductive TakeAcquiringRun {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (self : Udp X M P R AD) (d : fictionet_interface_datagrams.Datagram (Slice U8)) :
    (TakeArrival × Udp X M P R AD) → Prop
  /-- UDP header parse failed: drops silently. -/
  | bad_header {source destination : fictionet_core.addresses.Address} {bytes : Slice U8}
      {err : fictionet_proto_udp.datagram.Refusal}
      (decode : TakeDecode d source destination bytes (.Err err)) :
      TakeAcquiringRun mem self d (.Done, self)
  /-- Checksum check failed: drops silently. -/
  | bad_checksum {source destination : fictionet_core.addresses.Address} {bytes : Slice U8}
      {d1 : fictionet_proto_udp.datagram.Datagram} {s : Slice U8}
      (decode : TakeDecode d source destination bytes (.Ok d1))
      (trim : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        bytes { «end» := Slice.len d1.octets } = ok s)
      (checksum_run : ChecksumOkRun source destination s false) :
      TakeAcquiringRun mem self d (.Done, self)
  /-- Source address invalid: drops silently. -/
  | bad_source {source destination : fictionet_core.addresses.Address} {bytes : Slice U8}
      {d1 : fictionet_proto_udp.datagram.Datagram} {s : Slice U8}
      (decode : TakeDecode d source destination bytes (.Ok d1))
      (trim : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        bytes { «end» := Slice.len d1.octets } = ok s)
      (checksum_run : ChecksumOkRun source destination s true)
      (source_run : SourceInvalidRun source d true) :
      TakeAcquiringRun mem self d (.Done, self)
  /-- No acquiring socket matched the destination port: drops silently. -/
  | unmatched {source destination : fictionet_core.addresses.Address} {bytes : Slice U8}
      {d1 : fictionet_proto_udp.datagram.Datagram} {s : Slice U8}
      {source_port port : U16}
      (valid : TakeValid d source destination bytes d1 s)
      (ports : TakePorts d1 source_port port)
      (find_run : FindAcquiringRun mem self port none) :
      TakeAcquiringRun mem self d (.Done, self)
  /-- Acquiring socket `at_` matched: computes `specific` and queues the arrival. -/
  | matched {source destination : fictionet_core.addresses.Address} {bytes : Slice U8}
      {d1 : fictionet_proto_udp.datagram.Datagram} {s : Slice U8}
      {source_port port : U16} {at_ : Usize} {self1 : Udp X M P R AD}
      (valid : TakeValid d source destination bytes d1 s)
      (ports : TakePorts d1 source_port port)
      (find_run : FindAcquiringRun mem self port (some at_))
      (queue_run : TakeAcquiringQueue mem self at_ d s source destination source_port self1) :
      TakeAcquiringRun mem self d (.Done, self1)

theorem take_acquiring_to_run {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {self : Udp X M P R AD} {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    {out : TakeArrival × Udp X M P R AD}
    (h : Udp.take_acquiring mem self d = ok out) :
    TakeAcquiringRun mem self d out := by
  unfold Udp.take_acquiring at h
  obtain ⟨⟨source, destination⟩, haddr, h1⟩ := Library.bind_ok_inv h
  simp only [uncurry_apply_pair] at h1
  obtain ⟨bytes, hdg, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨r, hread, h3⟩ := Library.bind_ok_inv h2
  match r with
  | .Err err =>
    cases Library.ok_inj h3
    exact .bad_header { addrs := haddr, datagram := hdg, read := hread }
  | .Ok d1 =>
    have hdec : TakeDecode d source destination bytes (.Ok d1) :=
      { addrs := haddr, datagram := hdg, read := hread }
    obtain ⟨s, htrim, h4⟩ := Library.bind_ok_inv h3
    obtain ⟨b, hck, h5⟩ := Library.bind_ok_inv h4
    have hrck := checksum_ok_to_run hck
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h5
      cases Library.ok_inj h5
      exact .bad_checksum hdec htrim hrck
    | true =>
      simp only [↓reduceIte] at h5
      obtain ⟨b1, hsi, h6⟩ := Library.bind_ok_inv h5
      have hrsi := source_invalid_to_run hsi
      cases b1 with
      | true =>
        simp only [↓reduceIte] at h6
        cases Library.ok_inj h6
        exact .bad_source hdec htrim hrck hrsi
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h6
        have hval := TakeValid.mk hdec htrim hrck hrsi
        obtain ⟨source_port, hsp, h7⟩ := Library.bind_ok_inv h6
        obtain ⟨port, hdp, h8⟩ := Library.bind_ok_inv h7
        have hpts : TakePorts d1 source_port port := { src := hsp, dst := hdp }
        obtain ⟨o, hfa, h9⟩ := Library.bind_ok_inv h8
        have hrfa := find_acquiring_to_run hfa
        cases o with
        | none =>
          cases Library.ok_inj h9
          exact .unmatched hval hpts hrfa
        | some at_ =>
          obtain ⟨o1, hspec, h10⟩ := Library.bind_ok_inv h9
          obtain ⟨self1, hqa, hret⟩ := Library.bind_ok_inv h10
          cases Library.ok_inj hret
          exact (.matched hval hpts hrfa
            (.mk (specific_to_run hspec) (queue_arrival_to_run hqa)))

theorem take_acquiring_of_run {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {self : Udp X M P R AD} {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    {out : TakeArrival × Udp X M P R AD}
    (run : TakeAcquiringRun mem self d out) :
    Udp.take_acquiring mem self d = ok out := by
  unfold Udp.take_acquiring
  match run with
  | .bad_header (decode := hd) =>
    rw [hd.addrs, bind_ok]
    simp only [uncurry_apply_pair]
    rw [hd.datagram, bind_ok, hd.read, bind_ok]
  | .bad_checksum (decode := hd) (trim := ht) (checksum_run := hc) =>
    rw [hd.addrs, bind_ok]
    simp only [uncurry_apply_pair]
    rw [hd.datagram, bind_ok, hd.read, bind_ok]
    dsimp only
    rw [ht, bind_ok, checksum_ok_of_run hc, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
  | .bad_source (decode := hd) (trim := ht) (checksum_run := hc) (source_run := hs) =>
    rw [hd.addrs, bind_ok]
    simp only [uncurry_apply_pair]
    rw [hd.datagram, bind_ok, hd.read, bind_ok]
    dsimp only
    rw [ht, bind_ok, checksum_ok_of_run hc, bind_ok]
    simp only [↓reduceIte]
    rw [source_invalid_of_run hs, bind_ok]
    simp only [↓reduceIte]
  | .unmatched (valid := hv) (ports := hp) (find_run := hf) =>
    rw [hv.decode.addrs, bind_ok]
    simp only [uncurry_apply_pair]
    rw [hv.decode.datagram, bind_ok, hv.decode.read, bind_ok]
    dsimp only
    rw [hv.trim, bind_ok, checksum_ok_of_run hv.checksum_run, bind_ok]
    simp only [↓reduceIte]
    rw [source_invalid_of_run hv.source_run, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hp.src, bind_ok, hp.dst, bind_ok, find_acquiring_of_run hf, bind_ok]
  | .matched (valid := hv) (ports := hp) (find_run := hf) (queue_run := hq) =>
    match hq with
    | .mk (spec_run := hsp) (queue_run := hqa) =>
      rw [hv.decode.addrs, bind_ok]
      simp only [uncurry_apply_pair]
      rw [hv.decode.datagram, bind_ok, hv.decode.read, bind_ok]
      dsimp only
      rw [hv.trim, bind_ok, checksum_ok_of_run hv.checksum_run, bind_ok]
      simp only [↓reduceIte]
      rw [source_invalid_of_run hv.source_run, bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hp.src, bind_ok, hp.dst, bind_ok, find_acquiring_of_run hf, bind_ok]
      dsimp only
      rw [specific_of_run hsp, bind_ok, queue_arrival_of_run hqa, bind_ok]

/-- `Udp.take_acquiring` returns `out` if and only if a `TakeAcquiringRun` yields `out`. -/
theorem take_acquiring_effect {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (self : Udp X M P R AD) (d : fictionet_interface_datagrams.Datagram (Slice U8))
    (out : TakeArrival × Udp X M P R AD) :
    Udp.take_acquiring mem self d = ok out ↔
      TakeAcquiringRun mem self d out :=
  ⟨take_acquiring_to_run, take_acquiring_of_run⟩

end UdpEffect
