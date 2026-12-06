import FictionetLayerUdp.Groups.Udp_queue_arrival
import UdpLayer.Effect.OptionsIn
import UdpLayer.Effect.Checksummed
import UdpLayer.Effect.QueuePushParts
import UdpLayer.Record.Build.Meta
import Library

/-! # `Udp.queue_arrival`, the one place proofs read it

`Udp.queue_arrival mem self at_ d octets p source_port specific1` reads the
datagram's IP options (`options_in`) and checksum status (`checksummed`), opens
socket row `at_` mutably, and when occupied pushes the options and UDP payload
(`octets[HEADER..]`) onto the socket's receive queue (`Queue.push_parts`).

`queue_arrival_effect` states its run as `QueueArrivalRun`, summing the call
step with `options_in`, `checksummed`, and `Queue.push_parts` when the slot is
occupied. This is the only file that unfolds `Udp.queue_arrival`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- Reading the datagram's IP options and UDP checksum status before mutating
the socket row. -/
structure QueueArrivalPrep (d : fictionet_interface_datagrams.Datagram (Slice U8))
    (octets options : Slice U8) (c : Checksummed) (w_opt w_chk : Nat) : Prop where
  /-- Options read from the IP header. -/
  options_run : OptionsInRun d options w_opt
  /-- Checksum status read from the UDP header. -/
  checksum_run : ChecksummedRun octets c w_chk

/-- Slicing the UDP payload after the header and pushing options and payload
onto the socket's receive queue. -/
inductive QueueArrivalPush {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (s : Socket M P) (octets options : Slice U8)
    (p : fictionet_core.addresses.Address × fictionet_core.addresses.Address)
    (source_port : U16) (specific1 : Option fictionet_core.addresses.Address)
    (c : Checksummed) : Bool → Queue M P → Nat → Prop
  | mk {payload : Slice U8} {b : Bool} {q : Queue M P} {w_push : Nat}
      (slice : core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice U8) octets { start := HEADER } =
        ok payload)
      (push : QueuePushPartsRun
        mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        mem.coreconvertAsMutSelf_PayloadSliceU8Inst
        s.rx
        (UdpBuild.queueMeta p.2 p.1 source_port 0#usize 0#usize
          (.Datagram specific1 c (Slice.len options)))
        options payload b q w_push) :
      QueueArrivalPush mem s octets options p source_port specific1 c b q w_push

/-- What a run of `Udp.queue_arrival` answers and the steps it takes. -/
inductive QueueArrivalRun {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (self : Udp X M P R AD) (at_ : Usize)
    (d : fictionet_interface_datagrams.Datagram (Slice U8)) (octets : Slice U8)
    (p : fictionet_core.addresses.Address × fictionet_core.addresses.Address)
    (source_port : U16) (specific1 : Option fictionet_core.addresses.Address) :
    Udp X M P R AD → Nat → Prop
  /-- Target row is empty: writes `none` back unchanged. -/
  | empty {options : Slice U8} {c : Checksummed} {w_opt w_chk : Nat}
      {row_mut_back : Option (Socket M P) → R}
      (prep : QueueArrivalPrep d octets options c w_opt w_chk)
      (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut self.rows at_ =
        ok (none, row_mut_back)) :
      QueueArrivalRun mem self at_ d octets p source_port specific1
        { self with rows := row_mut_back none } (1 + w_opt + w_chk)
  /-- Target row holds a socket: pushes options and payload onto its `rx` queue. -/
  | queued {options : Slice U8} {c : Checksummed} {w_opt w_chk w_push : Nat}
      {s : Socket M P} {row_mut_back : Option (Socket M P) → R}
      {b : Bool} {q : Queue M P}
      (prep : QueueArrivalPrep d octets options c w_opt w_chk)
      (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut self.rows at_ =
        ok (some s, row_mut_back))
      (push : QueueArrivalPush mem s octets options p source_port specific1 c b q w_push) :
      QueueArrivalRun mem self at_ d octets p source_port specific1
        { self with rows := row_mut_back (some { s with rx := q }) }
        (1 + w_opt + w_chk + w_push)

private theorem queue_arrival_prep_det {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    {octets opts1 opts2 : Slice U8} {c1 c2 : Checksummed} {wo1 wo2 wc1 wc2 : Nat}
    (p1 : QueueArrivalPrep d octets opts1 c1 wo1 wc1)
    (p2 : QueueArrivalPrep d octets opts2 c2 wo2 wc2) :
    opts1 = opts2 ∧ c1 = c2 ∧ wo1 = wo2 ∧ wc1 = wc2 := by
  obtain ⟨rfl, rfl⟩ := OptionsInRun.det p1.options_run p2.options_run
  obtain ⟨rfl, rfl⟩ := ChecksummedRun.det p1.checksum_run p2.checksum_run
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem queue_arrival_push_det {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {s : Socket M P} {octets options : Slice U8}
    {p : fictionet_core.addresses.Address × fictionet_core.addresses.Address}
    {source_port : U16} {specific1 : Option fictionet_core.addresses.Address}
    {c : Checksummed} {b1 b2 : Bool} {q1 q2 : Queue M P} {w1 w2 : Nat}
    (r1 : QueueArrivalPush mem s octets options p source_port specific1 c b1 q1 w1)
    (r2 : QueueArrivalPush mem s octets options p source_port specific1 c b2 q2 w2) :
    b1 = b2 ∧ q1 = q2 ∧ w1 = w2 := by
  match r1 with
  | .mk (slice := hs1) (push := hp1) =>
    match r2 with
    | .mk (slice := hs2) (push := hp2) =>
      cases Library.ok_inj (hs1.symm.trans hs2)
      obtain ⟨rfl, rfl, rfl⟩ := QueuePushPartsRun.det hp1 hp2
      exact ⟨rfl, rfl, rfl⟩

/-- Every run of `Udp.queue_arrival` produces the same state and step count. -/
theorem QueueArrivalRun.det {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {self out1 out2 : Udp X M P R AD} {at_ : Usize}
    {d : fictionet_interface_datagrams.Datagram (Slice U8)} {octets : Slice U8}
    {p : fictionet_core.addresses.Address × fictionet_core.addresses.Address}
    {source_port : U16} {specific1 : Option fictionet_core.addresses.Address}
    {s1 s2 : Nat}
    (r1 : QueueArrivalRun mem self at_ d octets p source_port specific1 out1 s1)
    (r2 : QueueArrivalRun mem self at_ d octets p source_port specific1 out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1 with
  | .empty (prep := hp1) (row := hr1) =>
    match r2 with
    | .empty (prep := hp2) (row := hr2) =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := queue_arrival_prep_det hp1 hp2
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj (hr1.symm.trans hr2)
      exact ⟨rfl, rfl⟩
    | .queued (row := hr2) .. =>
      obtain ⟨ho, _⟩ := Library.ok_pair_inj (hr1.symm.trans hr2)
      cases ho
  | .queued (prep := hp1) (row := hr1) (push := hpu1) =>
    match r2 with
    | .empty (row := hr2) .. =>
      obtain ⟨ho, _⟩ := Library.ok_pair_inj (hr1.symm.trans hr2)
      cases ho
    | .queued (prep := hp2) (row := hr2) (push := hpu2) =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := queue_arrival_prep_det hp1 hp2
      obtain ⟨ho, rfl⟩ := Library.ok_pair_inj (hr1.symm.trans hr2)
      cases Option.some.inj ho
      obtain ⟨rfl, rfl, rfl⟩ := queue_arrival_push_det hpu1 hpu2
      exact ⟨rfl, rfl⟩

/-- Exact step count of `Udp.queue_arrival` from its inputs. -/
noncomputable def queueArrivalSteps {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (self : Udp X M P R AD) (at_ : Usize)
    (d : fictionet_interface_datagrams.Datagram (Slice U8)) (octets : Slice U8)
    (p : fictionet_core.addresses.Address × fictionet_core.addresses.Address)
    (source_port : U16) (specific1 : Option fictionet_core.addresses.Address) : Nat :=
  open Classical in
  if h : ∃ out w, QueueArrivalRun mem self at_ d octets p source_port specific1 out w then
    h.choose_spec.choose
  else 0

theorem queue_arrival_to_run {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {self out : Udp X M P R AD} {at_ : Usize}
    {d : fictionet_interface_datagrams.Datagram (Slice U8)} {octets : Slice U8}
    {p : fictionet_core.addresses.Address × fictionet_core.addresses.Address}
    {source_port : U16} {specific1 : Option fictionet_core.addresses.Address}
    (h : Udp.queue_arrival mem self at_ d octets p source_port specific1 = ok out) :
    QueueArrivalRun mem self at_ d octets p source_port specific1 out
      (queueArrivalSteps mem self at_ d octets p source_port specific1) := by
  match p with
  | (source, destination) =>
    unfold Udp.queue_arrival at h
    obtain ⟨options, hopts, h1⟩ := Library.bind_ok_inv h
    obtain ⟨c, hchk, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨⟨o, row_mut_back⟩, hrm, h3⟩ := Library.bind_ok_inv h2
    simp only [uncurry_apply_pair] at h3
    have hprep := QueueArrivalPrep.mk (options_in_to_run hopts) (checksummed_to_run hchk)
    have hrun : ∃ w, QueueArrivalRun mem self at_ d octets (source, destination) source_port
        specific1 out w := by
      cases o with
      | none =>
        cases Library.ok_inj h3
        exact ⟨_, .empty hprep hrm⟩
      | some s =>
        obtain ⟨payload, hsl, h4⟩ := Library.bind_ok_inv h3
        obtain ⟨⟨b, q⟩, hpush, hret⟩ := Library.bind_ok_inv h4
        simp only [uncurry_apply_pair] at hret
        cases Library.ok_inj hret
        exact ⟨_, .queued hprep hrm (.mk hsl (queue_push_parts_to_run hpush))⟩
    obtain ⟨w, run⟩ := hrun
    have hst : queueArrivalSteps mem self at_ d octets (source, destination) source_port
        specific1 = w := by
      unfold queueArrivalSteps
      have hex : ∃ o s, QueueArrivalRun mem self at_ d octets (source, destination) source_port
          specific1 o s := ⟨out, w, run⟩
      rw [dite_eq_left hex]
      exact (QueueArrivalRun.det hex.choose_spec.choose_spec run).2
    rwa [hst]

theorem queue_arrival_of_run {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {self out : Udp X M P R AD} {at_ : Usize}
    {d : fictionet_interface_datagrams.Datagram (Slice U8)} {octets : Slice U8}
    {p : fictionet_core.addresses.Address × fictionet_core.addresses.Address}
    {source_port : U16} {specific1 : Option fictionet_core.addresses.Address}
    {steps : Nat}
    (run : QueueArrivalRun mem self at_ d octets p source_port specific1 out steps) :
    Udp.queue_arrival mem self at_ d octets p source_port specific1 = ok out := by
  match p with
  | (source, destination) =>
    unfold Udp.queue_arrival
    simp only [uncurry_apply_pair]
    match run with
    | .empty (prep := hp) (row := hrm) =>
      rw [options_in_of_run hp.options_run, bind_ok, checksummed_of_run hp.checksum_run, bind_ok,
        hrm, bind_ok]
      simp only [uncurry_apply_pair]
    | .queued (prep := hp) (row := hrm) (push := hpu) =>
      match hpu with
      | .mk (slice := hsl) (push := hpush) =>
        rw [options_in_of_run hp.options_run, bind_ok, checksummed_of_run hp.checksum_run, bind_ok,
          hrm, bind_ok]
        simp only [uncurry_apply_pair]
        have hq := queue_push_parts_of_run hpush
        dsimp only [UdpBuild.queueMeta] at hq
        rw [hsl, bind_ok, hq, bind_ok]
        simp only [uncurry_apply_pair]

/-- `Udp.queue_arrival` returns `out` if and only if a `QueueArrivalRun` yields `out`. -/
theorem queue_arrival_effect {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (self : Udp X M P R AD) (at_ : Usize)
    (d : fictionet_interface_datagrams.Datagram (Slice U8)) (octets : Slice U8)
    (p : fictionet_core.addresses.Address × fictionet_core.addresses.Address)
    (source_port : U16) (specific1 : Option fictionet_core.addresses.Address)
    (out : Udp X M P R AD) :
    Udp.queue_arrival mem self at_ d octets p source_port specific1 = ok out ↔
      QueueArrivalRun mem self at_ d octets p source_port specific1 out
        (queueArrivalSteps mem self at_ d octets p source_port specific1) :=
  ⟨queue_arrival_to_run, queue_arrival_of_run⟩

end UdpEffect
