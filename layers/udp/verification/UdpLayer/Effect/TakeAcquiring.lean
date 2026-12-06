import FictionetLayerUdp.Groups.Udp_queue_arrival
import UdpLayer.Effect.ChecksumOk
import UdpLayer.Effect.SourceInvalid
import UdpLayer.Effect.FindAcquiring
import UdpLayer.Effect.Specific
import UdpLayer.Effect.QueueArrival
import Library

/-! # `Udp.take_acquiring`, the one place proofs read it

`Udp.take_acquiring mem self d` handles an incoming datagram delivered while
acquiring an address (`Specific::Acquiring`): it extracts addresses and bytes,
parses the UDP header (`datagram::read`), checks the checksum (`checksum_ok`)
and source address (`source_invalid`), looks up a matching acquiring socket
(`Udp.find_acquiring`), computes `specific`, and queues the arrival
(`Udp.queue_arrival`).

`take_acquiring_effect` states its run as `TakeAcquiringRun`, summing the call
steps with every helper it executes. This is the only file that unfolds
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
    (w_ck w_si : Nat) : Prop where
  /-- Address, slice, and header decode. -/
  decode : TakeDecode d source destination bytes (.Ok d1)
  /-- Prefix slice matching the UDP length field. -/
  trim : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
    bytes { «end» := Slice.len d1.octets } = ok s
  /-- Checksum check accepted. -/
  checksum_run : ChecksumOkRun source destination s true w_ck
  /-- Source check accepted (`false` = not invalid). -/
  source_run : SourceInvalidRun source d false w_si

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
    Udp X M P R AD → Nat → Prop
  | mk {sp : Option fictionet_core.addresses.Address} {self1 : Udp X M P R AD}
      {w_sp w_qa : Nat}
      (spec_run : SpecificRun destination d sp w_sp)
      (queue_run : QueueArrivalRun mem self at_ d s (source, destination) source_port sp self1 w_qa) :
      TakeAcquiringQueue mem self at_ d s source destination source_port self1 (w_sp + w_qa)

/-- What a run of `Udp.take_acquiring` answers and the steps it takes. -/
inductive TakeAcquiringRun {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (self : Udp X M P R AD) (d : fictionet_interface_datagrams.Datagram (Slice U8)) :
    (TakeArrival × Udp X M P R AD) → Nat → Prop
  /-- UDP header parse failed: drops silently. -/
  | bad_header {source destination : fictionet_core.addresses.Address} {bytes : Slice U8}
      {err : fictionet_proto_udp.datagram.Refusal}
      (decode : TakeDecode d source destination bytes (.Err err)) :
      TakeAcquiringRun mem self d (.Done, self) (1 + 1 + 1 + 1)
  /-- Checksum check failed: drops silently. -/
  | bad_checksum {source destination : fictionet_core.addresses.Address} {bytes : Slice U8}
      {d1 : fictionet_proto_udp.datagram.Datagram} {s : Slice U8} {w_ck : Nat}
      (decode : TakeDecode d source destination bytes (.Ok d1))
      (trim : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        bytes { «end» := Slice.len d1.octets } = ok s)
      (checksum_run : ChecksumOkRun source destination s false w_ck) :
      TakeAcquiringRun mem self d (.Done, self) (1 + 1 + 1 + 1 + w_ck)
  /-- Source address invalid: drops silently. -/
  | bad_source {source destination : fictionet_core.addresses.Address} {bytes : Slice U8}
      {d1 : fictionet_proto_udp.datagram.Datagram} {s : Slice U8} {w_ck w_si : Nat}
      (decode : TakeDecode d source destination bytes (.Ok d1))
      (trim : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        bytes { «end» := Slice.len d1.octets } = ok s)
      (checksum_run : ChecksumOkRun source destination s true w_ck)
      (source_run : SourceInvalidRun source d true w_si) :
      TakeAcquiringRun mem self d (.Done, self) (1 + 1 + 1 + 1 + w_ck + w_si)
  /-- No acquiring socket matched the destination port: drops silently. -/
  | unmatched {source destination : fictionet_core.addresses.Address} {bytes : Slice U8}
      {d1 : fictionet_proto_udp.datagram.Datagram} {s : Slice U8}
      {source_port port : U16} {w_ck w_si w_fa : Nat}
      (valid : TakeValid d source destination bytes d1 s w_ck w_si)
      (ports : TakePorts d1 source_port port)
      (find_run : FindAcquiringRun mem self port none w_fa) :
      TakeAcquiringRun mem self d (.Done, self) (1 + 1 + 1 + 1 + w_ck + w_si + 1 + 1 + w_fa)
  /-- Acquiring socket `at_` matched: computes `specific` and queues the arrival. -/
  | matched {source destination : fictionet_core.addresses.Address} {bytes : Slice U8}
      {d1 : fictionet_proto_udp.datagram.Datagram} {s : Slice U8}
      {source_port port : U16} {at_ : Usize} {self1 : Udp X M P R AD}
      {w_ck w_si w_fa w_q : Nat}
      (valid : TakeValid d source destination bytes d1 s w_ck w_si)
      (ports : TakePorts d1 source_port port)
      (find_run : FindAcquiringRun mem self port (some at_) w_fa)
      (queue_run : TakeAcquiringQueue mem self at_ d s source destination source_port self1 w_q) :
      TakeAcquiringRun mem self d (.Done, self1)
        (1 + 1 + 1 + 1 + w_ck + w_si + 1 + 1 + w_fa + w_q)

/-- Every decode of the same datagram yields identical addresses, slice, and parse result. -/
theorem TakeDecode.det {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src1 src2 dst1 dst2 : fictionet_core.addresses.Address} {b1 b2 : Slice U8}
    {r1 r2 : core.result.Result (fictionet_proto_udp.datagram.Datagram)
      fictionet_proto_udp.datagram.Refusal}
    (d1 : TakeDecode d src1 dst1 b1 r1) (d2 : TakeDecode d src2 dst2 b2 r2) :
    src1 = src2 ∧ dst1 = dst2 ∧ b1 = b2 ∧ r1 = r2 := by
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (d1.addrs.symm.trans d2.addrs)
  cases Library.ok_inj (d1.datagram.symm.trans d2.datagram)
  cases Library.ok_inj (d1.read.symm.trans d2.read)
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Every valid check of the same datagram yields identical addresses and slice. -/
theorem TakeValid.det_decode {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src1 src2 dst1 dst2 : fictionet_core.addresses.Address} {b1 b2 : Slice U8}
    {d1 d2 : fictionet_proto_udp.datagram.Datagram} {s1 s2 : Slice U8}
    {wc1 wc2 ws1 ws2 : Nat}
    (v1 : TakeValid d src1 dst1 b1 d1 s1 wc1 ws1)
    (v2 : TakeValid d src2 dst2 b2 d2 s2 wc2 ws2) :
    src1 = src2 ∧ dst1 = dst2 ∧ b1 = b2 ∧ d1 = d2 := by
  obtain ⟨rfl, rfl, rfl, hr⟩ := TakeDecode.det v1.decode v2.decode
  cases hr
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Every valid check of the same datagram yields identical trimmed slice and step counts. -/
theorem TakeValid.det_steps {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {b : Slice U8}
    {d1 : fictionet_proto_udp.datagram.Datagram} {s1 s2 : Slice U8}
    {wc1 wc2 ws1 ws2 : Nat}
    (v1 : TakeValid d src dst b d1 s1 wc1 ws1)
    (v2 : TakeValid d src dst b d1 s2 wc2 ws2) :
    s1 = s2 ∧ wc1 = wc2 ∧ ws1 = ws2 := by
  cases Library.ok_inj (v1.trim.symm.trans v2.trim)
  obtain ⟨_, rfl⟩ := ChecksumOkRun.det v1.checksum_run v2.checksum_run
  obtain ⟨_, rfl⟩ := SourceInvalidRun.det v1.source_run v2.source_run
  exact ⟨rfl, rfl, rfl⟩

/-- Every port read on the same parsed header yields the same ports. -/
theorem TakePorts.det {d1 : fictionet_proto_udp.datagram.Datagram}
    {sp1 sp2 p1 p2 : U16}
    (r1 : TakePorts d1 sp1 p1) (r2 : TakePorts d1 sp2 p2) :
    sp1 = sp2 ∧ p1 = p2 := by
  cases Library.ok_inj (r1.src.symm.trans r2.src)
  cases Library.ok_inj (r1.dst.symm.trans r2.dst)
  exact ⟨rfl, rfl⟩

private theorem take_acquiring_queue_det {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {self out1 out2 : Udp X M P R AD} {at_ : Usize}
    {d : fictionet_interface_datagrams.Datagram (Slice U8)} {s : Slice U8}
    {source destination : fictionet_core.addresses.Address} {source_port : U16} {w1 w2 : Nat}
    (q1 : TakeAcquiringQueue mem self at_ d s source destination source_port out1 w1)
    (q2 : TakeAcquiringQueue mem self at_ d s source destination source_port out2 w2) :
    out1 = out2 ∧ w1 = w2 := by
  match q1 with
  | .mk (spec_run := hs1) (queue_run := hqa1) =>
    match q2 with
    | .mk (spec_run := hs2) (queue_run := hqa2) =>
      obtain ⟨rfl, rfl⟩ := SpecificRun.det hs1 hs2
      obtain ⟨rfl, rfl⟩ := QueueArrivalRun.det hqa1 hqa2
      exact ⟨rfl, rfl⟩

/-- Every run of `Udp.take_acquiring` produces the same result and step count. -/
theorem TakeAcquiringRun.det {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {self : Udp X M P R AD} {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    {o1 o2 : TakeArrival × Udp X M P R AD} {s1 s2 : Nat}
    (r1 : TakeAcquiringRun mem self d o1 s1) (r2 : TakeAcquiringRun mem self d o2 s2) :
    o1 = o2 ∧ s1 = s2 := by
  match r1 with
  | .bad_header (decode := hd1) =>
    match r2 with
    | .bad_header .. => exact ⟨rfl, rfl⟩
    | .bad_checksum (decode := hd2) .. | .bad_source (decode := hd2) .. =>
      obtain ⟨_, _, _, hr⟩ := TakeDecode.det hd1 hd2; cases hr
    | .unmatched (valid := hv2) .. | .matched (valid := hv2) .. =>
      obtain ⟨_, _, _, hr⟩ := TakeDecode.det hd1 hv2.decode; cases hr
  | .bad_checksum (decode := hd1) (trim := ht1) (checksum_run := hc1) =>
    match r2 with
    | .bad_header (decode := hd2) =>
      obtain ⟨_, _, _, hr⟩ := TakeDecode.det hd1 hd2; cases hr
    | .bad_checksum (decode := hd2) (trim := ht2) (checksum_run := hc2) =>
      obtain ⟨rfl, rfl, rfl, hr⟩ := TakeDecode.det hd1 hd2; cases hr
      cases Library.ok_inj (ht1.symm.trans ht2)
      obtain ⟨_, rfl⟩ := ChecksumOkRun.det hc1 hc2
      exact ⟨rfl, rfl⟩
    | .bad_source (decode := hd2) (trim := ht2) (checksum_run := hc2) .. =>
      obtain ⟨rfl, rfl, rfl, hr⟩ := TakeDecode.det hd1 hd2; cases hr
      cases Library.ok_inj (ht1.symm.trans ht2)
      obtain ⟨hb, _⟩ := ChecksumOkRun.det hc1 hc2; cases hb
    | .unmatched (valid := hv2) .. | .matched (valid := hv2) .. =>
      obtain ⟨rfl, rfl, rfl, hr⟩ := TakeDecode.det hd1 hv2.decode; cases hr
      cases Library.ok_inj (ht1.symm.trans hv2.trim)
      obtain ⟨hb, _⟩ := ChecksumOkRun.det hc1 hv2.checksum_run; cases hb
  | .bad_source (decode := hd1) (trim := ht1) (checksum_run := hc1) (source_run := hs1) =>
    match r2 with
    | .bad_header (decode := hd2) =>
      obtain ⟨_, _, _, hr⟩ := TakeDecode.det hd1 hd2; cases hr
    | .bad_checksum (decode := hd2) (trim := ht2) (checksum_run := hc2) =>
      obtain ⟨rfl, rfl, rfl, hr⟩ := TakeDecode.det hd1 hd2; cases hr
      cases Library.ok_inj (ht1.symm.trans ht2)
      obtain ⟨hb, _⟩ := ChecksumOkRun.det hc1 hc2; cases hb
    | .bad_source (decode := hd2) (trim := ht2) (checksum_run := hc2) (source_run := hs2) =>
      obtain ⟨rfl, rfl, rfl, hr⟩ := TakeDecode.det hd1 hd2; cases hr
      cases Library.ok_inj (ht1.symm.trans ht2)
      obtain ⟨_, rfl⟩ := ChecksumOkRun.det hc1 hc2
      obtain ⟨_, rfl⟩ := SourceInvalidRun.det hs1 hs2
      exact ⟨rfl, rfl⟩
    | .unmatched (valid := hv2) .. | .matched (valid := hv2) .. =>
      obtain ⟨rfl, rfl, rfl, hr⟩ := TakeDecode.det hd1 hv2.decode; cases hr
      cases Library.ok_inj (ht1.symm.trans hv2.trim)
      obtain ⟨hb, _⟩ := SourceInvalidRun.det hs1 hv2.source_run; cases hb
  | .unmatched (valid := hv1) (ports := hp1) (find_run := hf1) =>
    match r2 with
    | .bad_header (decode := hd2) =>
      obtain ⟨_, _, _, hr⟩ := TakeDecode.det hv1.decode hd2; cases hr
    | .bad_checksum (decode := hd2) (trim := ht2) (checksum_run := hc2) =>
      obtain ⟨rfl, rfl, rfl, hr⟩ := TakeDecode.det hv1.decode hd2; cases hr
      cases Library.ok_inj (hv1.trim.symm.trans ht2)
      obtain ⟨hb, _⟩ := ChecksumOkRun.det hv1.checksum_run hc2; cases hb
    | .bad_source (decode := hd2) (trim := ht2) (source_run := hs2) .. =>
      obtain ⟨rfl, rfl, rfl, hr⟩ := TakeDecode.det hv1.decode hd2; cases hr
      obtain ⟨hb, _⟩ := SourceInvalidRun.det hv1.source_run hs2; cases hb
    | .unmatched (valid := hv2) (ports := hp2) (find_run := hf2) =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := TakeValid.det_decode hv1 hv2
      obtain ⟨rfl, rfl, rfl⟩ := TakeValid.det_steps hv1 hv2
      obtain ⟨rfl, rfl⟩ := TakePorts.det hp1 hp2
      obtain ⟨_, rfl⟩ := FindAcquiringRun.det hf1 hf2
      exact ⟨rfl, rfl⟩
    | .matched (valid := hv2) (ports := hp2) (find_run := hf2) .. =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := TakeValid.det_decode hv1 hv2
      obtain ⟨rfl, rfl, rfl⟩ := TakeValid.det_steps hv1 hv2
      obtain ⟨rfl, rfl⟩ := TakePorts.det hp1 hp2
      obtain ⟨ho, _⟩ := FindAcquiringRun.det hf1 hf2; cases ho
  | .matched (valid := hv1) (ports := hp1) (find_run := hf1) (queue_run := hq1) =>
    match r2 with
    | .bad_header (decode := hd2) =>
      obtain ⟨_, _, _, hr⟩ := TakeDecode.det hv1.decode hd2; cases hr
    | .bad_checksum (decode := hd2) (trim := ht2) (checksum_run := hc2) =>
      obtain ⟨rfl, rfl, rfl, hr⟩ := TakeDecode.det hv1.decode hd2; cases hr
      cases Library.ok_inj (hv1.trim.symm.trans ht2)
      obtain ⟨hb, _⟩ := ChecksumOkRun.det hv1.checksum_run hc2; cases hb
    | .bad_source (decode := hd2) (trim := ht2) (source_run := hs2) .. =>
      obtain ⟨rfl, rfl, rfl, hr⟩ := TakeDecode.det hv1.decode hd2; cases hr
      obtain ⟨hb, _⟩ := SourceInvalidRun.det hv1.source_run hs2; cases hb
    | .unmatched (valid := hv2) (ports := hp2) (find_run := hf2) =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := TakeValid.det_decode hv1 hv2
      obtain ⟨rfl, rfl, rfl⟩ := TakeValid.det_steps hv1 hv2
      obtain ⟨rfl, rfl⟩ := TakePorts.det hp1 hp2
      obtain ⟨ho, _⟩ := FindAcquiringRun.det hf1 hf2; cases ho
    | .matched (valid := hv2) (ports := hp2) (find_run := hf2) (queue_run := hq2) =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := TakeValid.det_decode hv1 hv2
      obtain ⟨rfl, rfl, rfl⟩ := TakeValid.det_steps hv1 hv2
      obtain ⟨rfl, rfl⟩ := TakePorts.det hp1 hp2
      obtain ⟨ho, rfl⟩ := FindAcquiringRun.det hf1 hf2
      cases Option.some.inj ho
      obtain ⟨rfl, rfl⟩ := take_acquiring_queue_det hq1 hq2
      exact ⟨rfl, rfl⟩

/-- Exact step count of `Udp.take_acquiring` from its inputs. -/
noncomputable def takeAcquiringSteps {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (self : Udp X M P R AD) (d : fictionet_interface_datagrams.Datagram (Slice U8)) : Nat :=
  open Classical in
  if h : ∃ out w, TakeAcquiringRun mem self d out w then
    h.choose_spec.choose
  else 0

theorem take_acquiring_to_run {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {self : Udp X M P R AD} {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    {out : TakeArrival × Udp X M P R AD}
    (h : Udp.take_acquiring mem self d = ok out) :
    TakeAcquiringRun mem self d out (takeAcquiringSteps mem self d) := by
  unfold Udp.take_acquiring at h
  obtain ⟨⟨source, destination⟩, haddr, h1⟩ := Library.bind_ok_inv h
  simp only [uncurry_apply_pair] at h1
  obtain ⟨bytes, hdg, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨r, hread, h3⟩ := Library.bind_ok_inv h2
  have hrun : ∃ w, TakeAcquiringRun mem self d out w := by
    match r with
    | .Err err =>
      cases Library.ok_inj h3
      exact ⟨_, .bad_header { addrs := haddr, datagram := hdg, read := hread }⟩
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
        exact ⟨_, .bad_checksum hdec htrim hrck⟩
      | true =>
        simp only [↓reduceIte] at h5
        obtain ⟨b1, hsi, h6⟩ := Library.bind_ok_inv h5
        have hrsi := source_invalid_to_run hsi
        cases b1 with
        | true =>
          simp only [↓reduceIte] at h6
          cases Library.ok_inj h6
          exact ⟨_, .bad_source hdec htrim hrck hrsi⟩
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
            exact ⟨_, .unmatched hval hpts hrfa⟩
          | some at_ =>
            obtain ⟨o1, hspec, h10⟩ := Library.bind_ok_inv h9
            obtain ⟨self1, hqa, hret⟩ := Library.bind_ok_inv h10
            cases Library.ok_inj hret
            exact ⟨_, .matched hval hpts hrfa
              (.mk (specific_to_run hspec) (queue_arrival_to_run hqa))⟩
  obtain ⟨w, run⟩ := hrun
  have hst : takeAcquiringSteps mem self d = w := by
    unfold takeAcquiringSteps
    have hex : ∃ o s, TakeAcquiringRun mem self d o s := ⟨out, w, run⟩
    rw [dite_eq_left hex]
    exact (TakeAcquiringRun.det hex.choose_spec.choose_spec run).2
  rwa [hst]

theorem take_acquiring_of_run {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {self : Udp X M P R AD} {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    {out : TakeArrival × Udp X M P R AD} {steps : Nat}
    (run : TakeAcquiringRun mem self d out steps) :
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
      TakeAcquiringRun mem self d out (takeAcquiringSteps mem self d) :=
  ⟨take_acquiring_to_run, take_acquiring_of_run⟩

end UdpEffect
