import FictionetLayerUdp.Groups.Udp_queue_arrival
import UdpLayer.Effect.Acquiring
import UdpLayer.Effect.TakeAcquiring
import UdpLayer.Effect.Find
import UdpLayer.Effect.Unanswerable
import UdpLayer.Record.Build.PortUnreachable
import Library

/-! # `Udp.take`, the one place proofs read it

`Udp.take mem self d` routes acquiring datagrams (`acquiring d.specific`) to
`Udp.take_acquiring`, and otherwise decodes the UDP header (`datagram::read`),
checks checksum (`checksum_ok`) and source (`source_invalid`), computes
`specific` and looks up a socket (`Udp.find`): either queueing the arrival
(`Udp.queue_arrival`) or checking `unanswerable` to drop silently or refuse
with Port Unreachable.

`take_effect` states its run as `TakeRun`, summing the call steps with every
helper it executes. This is the only file that unfolds `Udp.take`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- A parsed datagram whose checksum passed but whose source address is invalid. -/
structure TakeBadSource (d : fictionet_interface_datagrams.Datagram (Slice U8))
    (source destination : fictionet_core.addresses.Address) (s : Slice U8)
    (w_ck w_si : Nat) : Prop where
  /-- Checksum check accepted. -/
  checksum_run : ChecksumOkRun source destination s true w_ck
  /-- Source check rejected (`true` = invalid). -/
  source_run : SourceInvalidRun source d true w_si

/-- Reading the UDP header ports, computing `specific`, and running `Udp.find`. -/
structure TakeLookup {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (udp : Udp X M P R AD) (d : fictionet_interface_datagrams.Datagram (Slice U8))
    (d1 : fictionet_proto_udp.datagram.Datagram)
    (source destination : fictionet_core.addresses.Address)
    (source_port port : U16) (sp : Option fictionet_core.addresses.Address)
    (found : Option Usize) (w_sp w_f : Nat) : Prop where
  /-- Source and destination ports from the UDP header. -/
  ports : TakePorts d1 source_port port
  /-- Specific destination computed by `specific`. -/
  spec_run : SpecificRun destination d sp w_sp
  /-- Socket table lookup by `Udp.find`. -/
  find_run : FindRun mem udp port sp source source_port found w_f

/-- What a run of `Udp.take` answers and the steps it takes. -/
inductive TakeRun {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (self : Udp X M P R AD) (d : fictionet_interface_datagrams.Datagram (Slice U8)) :
    (TakeArrival × Udp X M P R AD) → Nat → Prop
  /-- Acquiring datagram: delegates to `Udp.take_acquiring`. -/
  | acquiring_branch {out : TakeArrival × Udp X M P R AD} {w_ta : Nat}
      (acq : acquiring d.specific = ok true)
      (take_acq_run : TakeAcquiringRun mem self d out w_ta) :
      TakeRun mem self d out (1 + 1 + w_ta)
  /-- Non-acquiring datagram with unparseable UDP header: drops silently. -/
  | bad_header {source destination : fictionet_core.addresses.Address} {bytes : Slice U8}
      {err : fictionet_proto_udp.datagram.Refusal}
      (not_acq : acquiring d.specific = ok false)
      (decode : TakeDecode d source destination bytes (.Err err)) :
      TakeRun mem self d (.Done, self) (1 + 1 + 1 + 1 + 1)
  /-- Non-acquiring datagram failing checksum check: drops silently. -/
  | bad_checksum {source destination : fictionet_core.addresses.Address} {bytes : Slice U8}
      {d1 : fictionet_proto_udp.datagram.Datagram} {s : Slice U8} {w_ck : Nat}
      (not_acq : acquiring d.specific = ok false)
      (decode : TakeDecode d source destination bytes (.Ok d1))
      (trim : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        bytes { «end» := Slice.len d1.octets } = ok s)
      (checksum_run : ChecksumOkRun source destination s false w_ck) :
      TakeRun mem self d (.Done, self) (1 + 1 + 1 + 1 + 1 + w_ck)
  /-- Non-acquiring datagram with invalid source: drops silently. -/
  | bad_source {source destination : fictionet_core.addresses.Address} {bytes : Slice U8}
      {d1 : fictionet_proto_udp.datagram.Datagram} {s : Slice U8} {w_ck w_si : Nat}
      (not_acq : acquiring d.specific = ok false)
      (decode : TakeDecode d source destination bytes (.Ok d1))
      (trim : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        bytes { «end» := Slice.len d1.octets } = ok s)
      (checks : TakeBadSource d source destination s w_ck w_si) :
      TakeRun mem self d (.Done, self) (1 + 1 + 1 + 1 + 1 + w_ck + w_si)
  /-- Unmatched datagram that is `unanswerable`: drops silently. -/
  | unmatched_silent {source destination : fictionet_core.addresses.Address} {bytes : Slice U8}
      {d1 : fictionet_proto_udp.datagram.Datagram} {s : Slice U8}
      {source_port port : U16} {sp : Option fictionet_core.addresses.Address}
      {w_ck w_si w_sp w_f w_un : Nat}
      (not_acq : acquiring d.specific = ok false)
      (valid : TakeValid d source destination bytes d1 s w_ck w_si)
      (lookup : TakeLookup mem self d d1 source destination source_port port sp none w_sp w_f)
      (unans_run : UnanswerableRun source destination d true w_un) :
      TakeRun mem self d (.Done, self)
        (1 + 1 + 1 + 1 + 1 + w_ck + w_si + 1 + 1 + w_sp + w_f + w_un)
  /-- Unmatched datagram that is answerable: refuses with Port Unreachable. -/
  | unmatched_refused {source destination : fictionet_core.addresses.Address} {bytes : Slice U8}
      {d1 : fictionet_proto_udp.datagram.Datagram} {s : Slice U8}
      {source_port port : U16} {sp : Option fictionet_core.addresses.Address}
      {w_ck w_si w_sp w_f w_un : Nat}
      (not_acq : acquiring d.specific = ok false)
      (valid : TakeValid d source destination bytes d1 s w_ck w_si)
      (lookup : TakeLookup mem self d d1 source destination source_port port sp none w_sp w_f)
      (unans_run : UnanswerableRun source destination d false w_un) :
      TakeRun mem self d (.Refused (UdpBuild.portUnreachable d), self)
        (1 + 1 + 1 + 1 + 1 + w_ck + w_si + 1 + 1 + w_sp + w_f + w_un)
  /-- Matched socket `at_`: queues the arrival onto `at_`. -/
  | matched {source destination : fictionet_core.addresses.Address} {bytes : Slice U8}
      {d1 : fictionet_proto_udp.datagram.Datagram} {s : Slice U8}
      {source_port port : U16} {sp : Option fictionet_core.addresses.Address}
      {at_ : Usize} {self1 : Udp X M P R AD} {w_ck w_si w_sp w_f w_qa : Nat}
      (not_acq : acquiring d.specific = ok false)
      (valid : TakeValid d source destination bytes d1 s w_ck w_si)
      (lookup : TakeLookup mem self d d1 source destination source_port port sp (some at_) w_sp w_f)
      (queue_run : QueueArrivalRun mem self at_ d s (source, destination) source_port sp self1 w_qa) :
      TakeRun mem self d (.Done, self1)
        (1 + 1 + 1 + 1 + 1 + w_ck + w_si + 1 + 1 + w_sp + w_f + w_qa)

private theorem take_lookup_det_ports {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {self : Udp X M P R AD} {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    {d1 : fictionet_proto_udp.datagram.Datagram}
    {source destination : fictionet_core.addresses.Address}
    {sp1 sp2 p1 p2 : U16} {sd1 sd2 : Option fictionet_core.addresses.Address}
    {f1 f2 : Option Usize} {ws1 ws2 wf1 wf2 : Nat}
    (l1 : TakeLookup mem self d d1 source destination sp1 p1 sd1 f1 ws1 wf1)
    (l2 : TakeLookup mem self d d1 source destination sp2 p2 sd2 f2 ws2 wf2) :
    sp1 = sp2 ∧ p1 = p2 ∧ sd1 = sd2 ∧ ws1 = ws2 := by
  obtain ⟨rfl, rfl⟩ := TakePorts.det l1.ports l2.ports
  obtain ⟨rfl, rfl⟩ := SpecificRun.det l1.spec_run l2.spec_run
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Every run of `Udp.take` produces the same result and step count. -/
theorem TakeRun.det {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {self : Udp X M P R AD} {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    {o1 o2 : TakeArrival × Udp X M P R AD} {s1 s2 : Nat}
    (r1 : TakeRun mem self d o1 s1) (r2 : TakeRun mem self d o2 s2) :
    o1 = o2 ∧ s1 = s2 := by
  match r1 with
  | .acquiring_branch (acq := ha1) (take_acq_run := hta1) =>
    match r2 with
    | .acquiring_branch (take_acq_run := hta2) .. =>
      obtain ⟨rfl, rfl⟩ := TakeAcquiringRun.det hta1 hta2
      exact ⟨rfl, rfl⟩
    | bad_header ha2 _ | bad_checksum ha2 _ _ _ | bad_source ha2 _ _ _
    | .unmatched_silent (not_acq := ha2) .. | .unmatched_refused (not_acq := ha2) .. | .matched (not_acq := ha2) .. =>
      cases Library.ok_inj (ha1.symm.trans ha2)
  | .bad_header (not_acq := ha1) (decode := hd1) =>
    match r2 with
    | .acquiring_branch (acq := ha2) .. => cases Library.ok_inj (ha1.symm.trans ha2)
    | .bad_header .. => exact ⟨rfl, rfl⟩
    | .bad_checksum (decode := hd2) .. | .bad_source (decode := hd2) .. =>
      obtain ⟨_, _, _, hr⟩ := TakeDecode.det hd1 hd2; cases hr
    | .unmatched_silent (valid := hv2) .. | .unmatched_refused (valid := hv2) .. | .matched (valid := hv2) .. =>
      obtain ⟨_, _, _, hr⟩ := TakeDecode.det hd1 hv2.decode; cases hr
  | .bad_checksum (not_acq := ha1) (decode := hd1) (trim := ht1) (checksum_run := hc1) =>
    match r2 with
    | .acquiring_branch (acq := ha2) .. => cases Library.ok_inj (ha1.symm.trans ha2)
    | .bad_header (decode := hd2) .. =>
      obtain ⟨_, _, _, hr⟩ := TakeDecode.det hd1 hd2; cases hr
    | .bad_checksum (decode := hd2) (trim := ht2) (checksum_run := hc2) .. =>
      obtain ⟨rfl, rfl, rfl, hr⟩ := TakeDecode.det hd1 hd2; cases hr
      cases Library.ok_inj (ht1.symm.trans ht2)
      obtain ⟨_, rfl⟩ := ChecksumOkRun.det hc1 hc2
      exact ⟨rfl, rfl⟩
    | .bad_source (decode := hd2) (trim := ht2) (checks := hch2) .. =>
      obtain ⟨rfl, rfl, rfl, hr⟩ := TakeDecode.det hd1 hd2; cases hr
      cases Library.ok_inj (ht1.symm.trans ht2)
      obtain ⟨hb, _⟩ := ChecksumOkRun.det hc1 hch2.checksum_run; cases hb
    | .unmatched_silent (valid := hv2) .. | .unmatched_refused (valid := hv2) .. | .matched (valid := hv2) .. =>
      obtain ⟨rfl, rfl, rfl, hr⟩ := TakeDecode.det hd1 hv2.decode; cases hr
      cases Library.ok_inj (ht1.symm.trans hv2.trim)
      obtain ⟨hb, _⟩ := ChecksumOkRun.det hc1 hv2.checksum_run; cases hb
  | .bad_source (not_acq := ha1) (decode := hd1) (trim := ht1) (checks := hch1) =>
    match r2 with
    | .acquiring_branch (acq := ha2) .. => cases Library.ok_inj (ha1.symm.trans ha2)
    | .bad_header (decode := hd2) .. =>
      obtain ⟨_, _, _, hr⟩ := TakeDecode.det hd1 hd2; cases hr
    | .bad_checksum (decode := hd2) (trim := ht2) (checksum_run := hc2) .. =>
      obtain ⟨rfl, rfl, rfl, hr⟩ := TakeDecode.det hd1 hd2; cases hr
      cases Library.ok_inj (ht1.symm.trans ht2)
      obtain ⟨hb, _⟩ := ChecksumOkRun.det hch1.checksum_run hc2; cases hb
    | .bad_source (decode := hd2) (trim := ht2) (checks := hch2) .. =>
      obtain ⟨rfl, rfl, rfl, hr⟩ := TakeDecode.det hd1 hd2; cases hr
      cases Library.ok_inj (ht1.symm.trans ht2)
      obtain ⟨_, rfl⟩ := ChecksumOkRun.det hch1.checksum_run hch2.checksum_run
      obtain ⟨_, rfl⟩ := SourceInvalidRun.det hch1.source_run hch2.source_run
      exact ⟨rfl, rfl⟩
    | .unmatched_silent (valid := hv2) .. | .unmatched_refused (valid := hv2) .. | .matched (valid := hv2) .. =>
      obtain ⟨rfl, rfl, rfl, hr⟩ := TakeDecode.det hd1 hv2.decode; cases hr
      obtain ⟨hb, _⟩ := SourceInvalidRun.det hch1.source_run hv2.source_run; cases hb
  | .unmatched_silent (not_acq := ha1) (valid := hv1) (lookup := hl1) (unans_run := hu1) =>
    match r2 with
    | .acquiring_branch (acq := ha2) .. => cases Library.ok_inj (ha1.symm.trans ha2)
    | .bad_header (decode := hd2) .. =>
      obtain ⟨_, _, _, hr⟩ := TakeDecode.det hv1.decode hd2; cases hr
    | .bad_checksum (decode := hd2) (trim := ht2) (checksum_run := hc2) .. =>
      obtain ⟨rfl, rfl, rfl, hr⟩ := TakeDecode.det hv1.decode hd2; cases hr
      cases Library.ok_inj (hv1.trim.symm.trans ht2)
      obtain ⟨hb, _⟩ := ChecksumOkRun.det hv1.checksum_run hc2; cases hb
    | .bad_source (decode := hd2) (checks := hch2) .. =>
      obtain ⟨rfl, rfl, rfl, hr⟩ := TakeDecode.det hv1.decode hd2; cases hr
      obtain ⟨hb, _⟩ := SourceInvalidRun.det hv1.source_run hch2.source_run; cases hb
    | .unmatched_silent (valid := hv2) (lookup := hl2) (unans_run := hu2) .. =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := TakeValid.det_decode hv1 hv2
      obtain ⟨rfl, rfl, rfl⟩ := TakeValid.det_steps hv1 hv2
      obtain ⟨rfl, rfl, rfl, rfl⟩ := take_lookup_det_ports hl1 hl2
      obtain ⟨_, rfl⟩ := FindRun.det hl1.find_run hl2.find_run
      obtain ⟨_, rfl⟩ := UnanswerableRun.det hu1 hu2
      exact ⟨rfl, rfl⟩
    | .unmatched_refused (valid := hv2) (unans_run := hu2) .. =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := TakeValid.det_decode hv1 hv2
      obtain ⟨rfl, rfl, rfl⟩ := TakeValid.det_steps hv1 hv2
      obtain ⟨hb, _⟩ := UnanswerableRun.det hu1 hu2; cases hb
    | .matched (valid := hv2) (lookup := hl2) .. =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := TakeValid.det_decode hv1 hv2
      obtain ⟨rfl, rfl, rfl⟩ := TakeValid.det_steps hv1 hv2
      obtain ⟨rfl, rfl, rfl, rfl⟩ := take_lookup_det_ports hl1 hl2
      obtain ⟨hf, _⟩ := FindRun.det hl1.find_run hl2.find_run; cases hf
  | .unmatched_refused (not_acq := ha1) (valid := hv1) (lookup := hl1) (unans_run := hu1) =>
    match r2 with
    | .acquiring_branch (acq := ha2) .. => cases Library.ok_inj (ha1.symm.trans ha2)
    | .bad_header (decode := hd2) .. =>
      obtain ⟨_, _, _, hr⟩ := TakeDecode.det hv1.decode hd2; cases hr
    | .bad_checksum (decode := hd2) (trim := ht2) (checksum_run := hc2) .. =>
      obtain ⟨rfl, rfl, rfl, hr⟩ := TakeDecode.det hv1.decode hd2; cases hr
      cases Library.ok_inj (hv1.trim.symm.trans ht2)
      obtain ⟨hb, _⟩ := ChecksumOkRun.det hv1.checksum_run hc2; cases hb
    | .bad_source (decode := hd2) (checks := hch2) .. =>
      obtain ⟨rfl, rfl, rfl, hr⟩ := TakeDecode.det hv1.decode hd2; cases hr
      obtain ⟨hb, _⟩ := SourceInvalidRun.det hv1.source_run hch2.source_run; cases hb
    | .unmatched_silent (valid := hv2) (unans_run := hu2) .. =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := TakeValid.det_decode hv1 hv2
      obtain ⟨rfl, rfl, rfl⟩ := TakeValid.det_steps hv1 hv2
      obtain ⟨hb, _⟩ := UnanswerableRun.det hu1 hu2; cases hb
    | .unmatched_refused (valid := hv2) (lookup := hl2) (unans_run := hu2) .. =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := TakeValid.det_decode hv1 hv2
      obtain ⟨rfl, rfl, rfl⟩ := TakeValid.det_steps hv1 hv2
      obtain ⟨rfl, rfl, rfl, rfl⟩ := take_lookup_det_ports hl1 hl2
      obtain ⟨_, rfl⟩ := FindRun.det hl1.find_run hl2.find_run
      obtain ⟨_, rfl⟩ := UnanswerableRun.det hu1 hu2
      exact ⟨rfl, rfl⟩
    | .matched (valid := hv2) (lookup := hl2) .. =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := TakeValid.det_decode hv1 hv2
      obtain ⟨rfl, rfl, rfl⟩ := TakeValid.det_steps hv1 hv2
      obtain ⟨rfl, rfl, rfl, rfl⟩ := take_lookup_det_ports hl1 hl2
      obtain ⟨hf, _⟩ := FindRun.det hl1.find_run hl2.find_run; cases hf
  | .matched (not_acq := ha1) (valid := hv1) (lookup := hl1) (queue_run := hq1) =>
    match r2 with
    | .acquiring_branch (acq := ha2) .. => cases Library.ok_inj (ha1.symm.trans ha2)
    | .bad_header (decode := hd2) .. =>
      obtain ⟨_, _, _, hr⟩ := TakeDecode.det hv1.decode hd2; cases hr
    | .bad_checksum (decode := hd2) (trim := ht2) (checksum_run := hc2) .. =>
      obtain ⟨rfl, rfl, rfl, hr⟩ := TakeDecode.det hv1.decode hd2; cases hr
      cases Library.ok_inj (hv1.trim.symm.trans ht2)
      obtain ⟨hb, _⟩ := ChecksumOkRun.det hv1.checksum_run hc2; cases hb
    | .bad_source (decode := hd2) (checks := hch2) .. =>
      obtain ⟨rfl, rfl, rfl, hr⟩ := TakeDecode.det hv1.decode hd2; cases hr
      obtain ⟨hb, _⟩ := SourceInvalidRun.det hv1.source_run hch2.source_run; cases hb
    | .unmatched_silent (valid := hv2) (lookup := hl2) .. | .unmatched_refused (valid := hv2) (lookup := hl2) .. =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := TakeValid.det_decode hv1 hv2
      obtain ⟨rfl, rfl, rfl⟩ := TakeValid.det_steps hv1 hv2
      obtain ⟨rfl, rfl, rfl, rfl⟩ := take_lookup_det_ports hl1 hl2
      obtain ⟨hf, _⟩ := FindRun.det hl1.find_run hl2.find_run; cases hf
    | .matched (valid := hv2) (lookup := hl2) (queue_run := hq2) .. =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := TakeValid.det_decode hv1 hv2
      obtain ⟨rfl, rfl, rfl⟩ := TakeValid.det_steps hv1 hv2
      obtain ⟨rfl, rfl, rfl, rfl⟩ := take_lookup_det_ports hl1 hl2
      obtain ⟨hf, rfl⟩ := FindRun.det hl1.find_run hl2.find_run
      cases Option.some.inj hf
      obtain ⟨rfl, rfl⟩ := QueueArrivalRun.det hq1 hq2
      exact ⟨rfl, rfl⟩

/-- Exact step count of `Udp.take` from its inputs. -/
noncomputable def takeSteps {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (self : Udp X M P R AD) (d : fictionet_interface_datagrams.Datagram (Slice U8)) : Nat :=
  open Classical in
  if h : ∃ out w, TakeRun mem self d out w then
    h.choose_spec.choose
  else 0

theorem take_to_run {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {self : Udp X M P R AD} {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    {out : TakeArrival × Udp X M P R AD}
    (h : Udp.take mem self d = ok out) :
    TakeRun mem self d out (takeSteps mem self d) := by
  unfold Udp.take at h
  obtain ⟨b, hacq, h0⟩ := Library.bind_ok_inv h
  have hrun : ∃ w, TakeRun mem self d out w := by
    cases b with
    | true =>
      simp only [↓reduceIte] at h0
      exact ⟨_, .acquiring_branch hacq (take_acquiring_to_run h0)⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h0
      obtain ⟨⟨source, destination⟩, haddr, h1⟩ := Library.bind_ok_inv h0
      simp only [uncurry_apply_pair] at h1
      obtain ⟨bytes, hdg, h2⟩ := Library.bind_ok_inv h1
      obtain ⟨r, hread, h3⟩ := Library.bind_ok_inv h2
      match r with
      | .Err err =>
        cases Library.ok_inj h3
        exact ⟨_, .bad_header hacq { addrs := haddr, datagram := hdg, read := hread }⟩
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
          exact ⟨_, .bad_checksum hacq hdec htrim hrck⟩
        | true =>
          simp only [↓reduceIte] at h5
          obtain ⟨b2, hsi, h6⟩ := Library.bind_ok_inv h5
          have hrsi := source_invalid_to_run hsi
          cases b2 with
          | true =>
            simp only [↓reduceIte] at h6
            cases Library.ok_inj h6
            exact ⟨_, .bad_source hacq hdec htrim
              { checksum_run := hrck, source_run := hrsi }⟩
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
                exact ⟨_, .unmatched_silent hacq hval hlk hrun_un⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at h11
                cases Library.ok_inj h11
                exact ⟨_, .unmatched_refused hacq hval hlk hrun_un⟩
            | some at_ =>
              obtain ⟨self1, hqa, hret⟩ := Library.bind_ok_inv h10
              cases Library.ok_inj hret
              exact ⟨_, .matched hacq hval hlk (queue_arrival_to_run hqa)⟩
  obtain ⟨w, run⟩ := hrun
  have hst : takeSteps mem self d = w := by
    unfold takeSteps
    have hex : ∃ o s, TakeRun mem self d o s := ⟨out, w, run⟩
    rw [dite_eq_left hex]
    exact (TakeRun.det hex.choose_spec.choose_spec run).2
  rwa [hst]

theorem take_of_run {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {self : Udp X M P R AD} {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    {out : TakeArrival × Udp X M P R AD} {steps : Nat}
    (run : TakeRun mem self d out steps) :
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
    Udp.take mem self d = ok out ↔ TakeRun mem self d out (takeSteps mem self d) :=
  ⟨take_to_run, take_of_run⟩

end UdpEffect
