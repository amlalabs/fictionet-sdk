import FictionetLayerUdp.Groups.Udp_queue_arrival
import UdpLayer.Effect.Acquiring
import UdpLayer.Effect.TakeAcquiring
import UdpLayer.Effect.Find
import UdpLayer.Effect.Unanswerable
import UdpLayer.Record.Build.PortUnreachable
import Library
import FictionetLayerUdp.Groups.Udp_take
import FictionetLayerUdp.Groups.Udp_take_acquiring

/-! # `Udp.take`, the one place proofs read it

`Udp.take mem self d` routes acquiring datagrams (`acquiring d.specific`) to
`Udp.take_acquiring`, and otherwise decodes the UDP header (`datagram::read`),
checks checksum (`checksum_ok`) and source (`source_invalid`), computes
`specific` and looks up a socket (`Udp.find`): either queueing the arrival
(`Udp.queue_arrival`) or checking `unanswerable` to drop silently or refuse
with Port Unreachable.

`take_effect` states its run as `TakeRun`. This is the only file that unfolds `Udp.take`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- A parsed datagram whose checksum passed but whose source address is invalid. -/
structure TakeBadSource (d : fictionet_interface_datagrams.Datagram (Slice U8))
    (source destination : fictionet_core.addresses.Address) (s : Slice U8)
    : Prop where
  /-- Checksum check accepted. -/
  checksum_run : ChecksumOkRun source destination s true
  /-- Source check rejected (`true` = invalid). -/
  source_run : SourceInvalidRun source d true

/-- Reading the UDP header ports, computing `specific`, and running `Udp.find`. -/
structure TakeLookup {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (udp : Udp X M P R AD) (d : fictionet_interface_datagrams.Datagram (Slice U8))
    (d1 : fictionet_proto_udp.datagram.Datagram)
    (source destination : fictionet_core.addresses.Address)
    (source_port port : U16) (sp : Option fictionet_core.addresses.Address)
    (found : Option Usize) : Prop where
  /-- Source and destination ports from the UDP header. -/
  ports : TakePorts d1 source_port port
  /-- Specific destination computed by `specific`. -/
  spec_run : SpecificRun destination d sp
  /-- Socket table lookup by `Udp.find`. -/
  find_run : FindRun mem udp port sp source source_port found

/-- What a run of `Udp.take` answers. -/
inductive TakeRun {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (self : Udp X M P R AD) (d : fictionet_interface_datagrams.Datagram (Slice U8)) :
    (TakeArrival × Udp X M P R AD) → Prop
  /-- Acquiring datagram: delegates to `Udp.take_acquiring`. -/
  | acquiring_branch {out : TakeArrival × Udp X M P R AD}
      (acq : acquiring d.specific = ok true)
      (take_acq_run : TakeAcquiringRun mem self d out) :
      TakeRun mem self d out
  /-- Non-acquiring datagram with unparseable UDP header: drops silently. -/
  | bad_header {source destination : fictionet_core.addresses.Address} {bytes : Slice U8}
      {err : fictionet_proto_udp.datagram.Refusal}
      (not_acq : acquiring d.specific = ok false)
      (decode : TakeDecode d source destination bytes (.Err err)) :
      TakeRun mem self d (.Done, self)
  /-- Non-acquiring datagram failing checksum check: drops silently. -/
  | bad_checksum {source destination : fictionet_core.addresses.Address} {bytes : Slice U8}
      {d1 : fictionet_proto_udp.datagram.Datagram} {s : Slice U8}
      (not_acq : acquiring d.specific = ok false)
      (decode : TakeDecode d source destination bytes (.Ok d1))
      (trim : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        bytes { «end» := Slice.len d1.octets } = ok s)
      (checksum_run : ChecksumOkRun source destination s false) :
      TakeRun mem self d (.Done, self)
  /-- Non-acquiring datagram with invalid source: drops silently. -/
  | bad_source {source destination : fictionet_core.addresses.Address} {bytes : Slice U8}
      {d1 : fictionet_proto_udp.datagram.Datagram} {s : Slice U8}
      (not_acq : acquiring d.specific = ok false)
      (decode : TakeDecode d source destination bytes (.Ok d1))
      (trim : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        bytes { «end» := Slice.len d1.octets } = ok s)
      (checks : TakeBadSource d source destination s) :
      TakeRun mem self d (.Done, self)
  /-- Unmatched datagram that is `unanswerable`: drops silently. -/
  | unmatched_silent {source destination : fictionet_core.addresses.Address} {bytes : Slice U8}
      {d1 : fictionet_proto_udp.datagram.Datagram} {s : Slice U8}
      {source_port port : U16} {sp : Option fictionet_core.addresses.Address}
      (not_acq : acquiring d.specific = ok false)
      (valid : TakeValid d source destination bytes d1 s)
      (lookup : TakeLookup mem self d d1 source destination source_port port sp none)
      (unans_run : UnanswerableRun source destination d true) :
      TakeRun mem self d (.Done, self)
  /-- Unmatched datagram that is answerable: refuses with Port Unreachable. -/
  | unmatched_refused {source destination : fictionet_core.addresses.Address} {bytes : Slice U8}
      {d1 : fictionet_proto_udp.datagram.Datagram} {s : Slice U8}
      {source_port port : U16} {sp : Option fictionet_core.addresses.Address}
      (not_acq : acquiring d.specific = ok false)
      (valid : TakeValid d source destination bytes d1 s)
      (lookup : TakeLookup mem self d d1 source destination source_port port sp none)
      (unans_run : UnanswerableRun source destination d false) :
      TakeRun mem self d (.Refused (UdpBuild.portUnreachable d), self)
  /-- Matched socket `at_`: queues the arrival onto `at_`. -/
  | matched {source destination : fictionet_core.addresses.Address} {bytes : Slice U8}
      {d1 : fictionet_proto_udp.datagram.Datagram} {s : Slice U8}
      {source_port port : U16} {sp : Option fictionet_core.addresses.Address}
      {at_ : Usize} {self1 : Udp X M P R AD}
      (not_acq : acquiring d.specific = ok false)
      (valid : TakeValid d source destination bytes d1 s)
      (lookup : TakeLookup mem self d d1 source destination source_port port sp (some at_))
      (queue_run : QueueArrivalRun mem self at_ d s (source, destination) source_port sp self1) :
      TakeRun mem self d (.Done, self1)

theorem take_to_run {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {self : Udp X M P R AD} {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    {out : TakeArrival × Udp X M P R AD}
    (h : Udp.take mem self d = ok out) :
    TakeRun mem self d out := by
  unfold Udp.take at h
  obtain ⟨b, hacq, h0⟩ := Library.bind_ok_inv h
  cases b with
  | true =>
    simp only [↓reduceIte] at h0
    exact (.acquiring_branch hacq (take_acquiring_to_run h0))
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h0
    obtain ⟨⟨source, destination⟩, haddr, h1⟩ := Library.bind_ok_inv h0
    simp only [uncurry_apply_pair] at h1
    obtain ⟨bytes, hdg, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨r, hread, h3⟩ := Library.bind_ok_inv h2
    match r with
    | .Err err =>
      cases Library.ok_inj h3
      exact .bad_header hacq { addrs := haddr, datagram := hdg, read := hread }
    | .Ok d1 =>
      have hdec : TakeDecode d source destination bytes (.Ok d1) :=
        { addrs := haddr, datagram := hdg, read := hread }
      obtain ⟨s, htrim, h4⟩ := Library.bind_ok_inv h3
      obtain ⟨b1, hck, h5⟩ := Library.bind_ok_inv h4
      have hrck := checksum_ok_to_run hck
      cases b1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h5
        cases Library.ok_inj h5
        exact .bad_checksum hacq hdec htrim hrck
      | true =>
        simp only [↓reduceIte] at h5
        obtain ⟨b2, hsi, h6⟩ := Library.bind_ok_inv h5
        have hrsi := source_invalid_to_run hsi
        cases b2 with
        | true =>
          simp only [↓reduceIte] at h6
          cases Library.ok_inj h6
          exact (.bad_source hacq hdec htrim
            { checksum_run := hrck, source_run := hrsi })
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h6
          have hval := TakeValid.mk hdec htrim hrck hrsi
          obtain ⟨source_port, hsp, h7⟩ := Library.bind_ok_inv h6
          obtain ⟨port, hdp, h8⟩ := Library.bind_ok_inv h7
          obtain ⟨sp, hspec, h9⟩ := Library.bind_ok_inv h8
          obtain ⟨o, hfind, h10⟩ := Library.bind_ok_inv h9
          have hlk := TakeLookup.mk { src := hsp, dst := hdp }
            (specific_to_run hspec) (find_to_run hfind)
          cases o with
          | none =>
            obtain ⟨b3, hun, h11⟩ := Library.bind_ok_inv h10
            have hrun_un := unanswerable_to_run hun
            cases b3 with
            | true =>
              simp only [↓reduceIte] at h11
              cases Library.ok_inj h11
              exact .unmatched_silent hacq hval hlk hrun_un
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h11
              cases Library.ok_inj h11
              exact .unmatched_refused hacq hval hlk hrun_un
          | some at_ =>
            obtain ⟨self1, hqa, hret⟩ := Library.bind_ok_inv h10
            cases Library.ok_inj hret
            exact (.matched hacq hval hlk (queue_arrival_to_run hqa))

theorem take_of_run {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {self : Udp X M P R AD} {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    {out : TakeArrival × Udp X M P R AD}
    (run : TakeRun mem self d out) :
    Udp.take mem self d = ok out := by
  unfold Udp.take
  match run with
  | .acquiring_branch (acq := hacq) (take_acq_run := hta) =>
    rw [hacq, bind_ok]
    simp only [↓reduceIte]
    exact take_acquiring_of_run hta
  | .bad_header (not_acq := hacq) (decode := hd) =>
    rw [hacq, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hd.addrs, bind_ok]
    simp only [uncurry_apply_pair]
    rw [hd.datagram, bind_ok, hd.read, bind_ok]
  | .bad_checksum (not_acq := hacq) (decode := hd) (trim := ht) (checksum_run := hc) =>
    rw [hacq, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hd.addrs, bind_ok]
    simp only [uncurry_apply_pair]
    rw [hd.datagram, bind_ok, hd.read, bind_ok]
    dsimp only
    rw [ht, bind_ok, checksum_ok_of_run hc, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
  | .bad_source (not_acq := hacq) (decode := hd) (trim := ht) (checks := hch) =>
    rw [hacq, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hd.addrs, bind_ok]
    simp only [uncurry_apply_pair]
    rw [hd.datagram, bind_ok, hd.read, bind_ok]
    dsimp only
    rw [ht, bind_ok, checksum_ok_of_run hch.checksum_run, bind_ok]
    simp only [↓reduceIte]
    rw [source_invalid_of_run hch.source_run, bind_ok]
    simp only [↓reduceIte]
  | .unmatched_silent (not_acq := hacq) (valid := hv) (lookup := hl) (unans_run := hu) =>
    rw [hacq, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hv.decode.addrs, bind_ok]
    simp only [uncurry_apply_pair]
    rw [hv.decode.datagram, bind_ok, hv.decode.read, bind_ok]
    dsimp only
    rw [hv.trim, bind_ok, checksum_ok_of_run hv.checksum_run, bind_ok]
    simp only [↓reduceIte]
    rw [source_invalid_of_run hv.source_run, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hl.ports.src, bind_ok, hl.ports.dst, bind_ok, specific_of_run hl.spec_run, bind_ok,
      find_of_run hl.find_run, bind_ok]
    dsimp only
    rw [unanswerable_of_run hu, bind_ok]
    simp only [↓reduceIte]
  | .unmatched_refused (not_acq := hacq) (valid := hv) (lookup := hl) (unans_run := hu) =>
    rw [hacq, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hv.decode.addrs, bind_ok]
    simp only [uncurry_apply_pair]
    rw [hv.decode.datagram, bind_ok, hv.decode.read, bind_ok]
    dsimp only
    rw [hv.trim, bind_ok, checksum_ok_of_run hv.checksum_run, bind_ok]
    simp only [↓reduceIte]
    rw [source_invalid_of_run hv.source_run, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hl.ports.src, bind_ok, hl.ports.dst, bind_ok, specific_of_run hl.spec_run, bind_ok,
      find_of_run hl.find_run, bind_ok]
    dsimp only
    rw [unanswerable_of_run hu, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
  | .matched (not_acq := hacq) (valid := hv) (lookup := hl) (queue_run := hqa) =>
    rw [hacq, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hv.decode.addrs, bind_ok]
    simp only [uncurry_apply_pair]
    rw [hv.decode.datagram, bind_ok, hv.decode.read, bind_ok]
    dsimp only
    rw [hv.trim, bind_ok, checksum_ok_of_run hv.checksum_run, bind_ok]
    simp only [↓reduceIte]
    rw [source_invalid_of_run hv.source_run, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hl.ports.src, bind_ok, hl.ports.dst, bind_ok, specific_of_run hl.spec_run, bind_ok,
      find_of_run hl.find_run, bind_ok]
    dsimp only
    rw [queue_arrival_of_run hqa, bind_ok]

/-- `Udp.take` returns `out` if and only if a `TakeRun` yields `out`. -/
theorem take_effect {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (self : Udp X M P R AD) (d : fictionet_interface_datagrams.Datagram (Slice U8))
    (out : TakeArrival × Udp X M P R AD) :
    Udp.take mem self d = ok out ↔ TakeRun mem self d out :=
  ⟨take_to_run, take_of_run⟩

end UdpEffect
