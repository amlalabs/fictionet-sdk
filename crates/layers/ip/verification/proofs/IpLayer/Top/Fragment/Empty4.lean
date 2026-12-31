import FictionetLayerIp.Groups.v4_fragment
import IpLayer.Lemmas.Reassemble.ReasmFind
import IpLayer.Lemmas.Reassemble.ReasmFreeWfExc
import IpLayer.Lemmas.SpecFields.StepReasm4
import IpLayer.Lemmas.V4.Base.Acquired4
import IpLayer.Lemmas.V4.Base.Taken
import Library

/-! # An IPv4 fragment with no data

`v4_fragment_no_data`: `v4.fragment` ends the reassembly of the fragment's key, or changes nothing when the
key has none. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {s s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now eff : U64} {p : Slice U8}
  {h : fictionet_proto_ip.ipv4.Header} {key : reasm.Key}

/-- What `v4.fragment` runs for a fragment with no data: after `Ip::expire_key` it frees the slot `find`
names for its key, or does no more. -/
private theorem no_data_run {data : Slice U8} {start at_ : Usize} (link : fictionet_interface_packets.LinkCast)
    (taken : v4.taken_ingress p = ok (some h))
    (offset : (UScalar.cast .Usize h.fragment_offset : Usize) * 8#usize = ok start)
    (octets : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) p
      { start := h.header_len, «end» := h.total_len } = ok data)
    (none_ : data.length = 0) (within : start.val ≤ s.reasm.data_max.val)
    (clock : (if now > s.host.now then (ok now : Result U64) else ok s.host.now) = ok eff)
    (named : key =
      { source := core.convert.num.FromU128U32.from h.source,
        destination := core.convert.num.FromU128U32.from h.destination,
        id := core.convert.num.FromU32U16.from h.identification, version := .V4, protocol := h.protocol })
    (expire : Ip.expire_key mem s key eff = ok s1) (found : reasm.Reassembly.find mem s1.reasm key = ok at_) :
    v4.fragment mem s now link p =
      if at_ < s1.reasm.count then do
        let r ← reasm.Reassembly.free mem s1.reasm at_
        ok (fictionet_core.layer.Arrival.Done, { s1 with host := { s1.host with now := eff }, reasm := r })
      else ok (fictionet_core.layer.Arrival.Done, s1) := by
  subst named
  have len : (Slice.len data).val = 0 := by rw [Slice.len_val]; exact none_
  obtain ⟨multiple, multipleRun, multipleIff⟩ :=
    Library.ok_of_spec (core.num.Usize.is_multiple_of.spec (Slice.len data) 8#usize)
  have aligned : (h.more_fragments && (¬ multiple)) = false := by
    have : multiple = true := multipleIff.mpr (by rw [len]; rfl)
    simp [this]
  have fits : ¬ Slice.len data > s.reasm.data_max := fun over => by scalar_tac
  obtain ⟨room, roomRun, roomEq, _⟩ :=
    Library.ok_of_spec (UScalar.sub_spec (x := s.reasm.data_max) (y := Slice.len data) (by scalar_tac))
  have inside : ¬ start > room := fun over => by scalar_tac
  obtain ⟨stop, stopRun, _⟩ :=
    Library.ok_of_spec (UScalar.add_spec (x := start) (y := Slice.len data) (by scalar_tac))
  have empty : core.slice.Slice.is_empty data = ok true := by
    simp only [core.slice.Slice.is_empty, none_, decide_true]
  unfold v4.fragment
  rewrite [taken, bind_ok]; simp only [lift, bind_ok]
  rewrite [offset, bind_ok]; rewrite [octets, bind_ok]
  rewrite [multipleRun, bind_ok]; simp only [aligned, Bool.false_eq_true, ↓reduceIte, fits]
  rewrite [roomRun, bind_ok]; simp only [inside, ↓reduceIte]
  rewrite [clock, bind_ok]; rewrite [stopRun, bind_ok]
  rewrite [expire, bind_ok]; rewrite [empty, bind_ok]; simp only [↓reduceIte]
  rewrite [found, bind_ok]; rfl

/-- A fragment with no data that starts inside the reassembly room, once `Ip::expire_key` ran for its key.
With no reassembly of the key the fragment is dropped and nothing changes. Otherwise that reassembly ends
(`discardOverlap4`): its slot is free, and the table keeps every other one. -/
theorem v4_fragment_no_data {cfg tables : HostConfig} {q : Whole.State} {link : fictionet_interface_packets.LinkCast}
    (taken : v4.taken_ingress p = ok (some h))
    (input : Frag4Input cfg (wire p.val) (castOf link) ipChoices.timestampOption)
    (empty : (piece4 (wire p.val)).bytes = []) (within : (piece4 (wire p.val)).start ≤ s.reasm.data_max.val)
    (clock : (if now > s.host.now then (ok now : Result U64) else ok s.host.now) = ok eff)
    (named : key =
      { source := core.convert.num.FromU128U32.from h.source,
        destination := core.convert.num.FromU128U32.from h.destination,
        id := core.convert.num.FromU32U16.from h.identification, version := .V4, protocol := h.protocol })
    (canonical : KeyCanonical key) (keyIs : keyOf key = Host.key4 (wire p.val))
    (expire : Ip.expire_key mem s key eff = ok s1) (table : ReasmInv mem tables s1.reasm q.reasm)
    (unheld : q.held = none) (unexpired : ∀ r, (keyOf key, r) ∈ q.reasm → eff.val < r.deadline) :
    (v4.fragment mem s now link p = ok (.Done, s1) ∧
      Whole.Step cfg ipChoices q (.recv4 (wire p.val) (castOf link) .none) q) ∨
    ∃ r, v4.fragment mem s now link p =
        ok (.Done, { s1 with host := { s1.host with now := eff }, reasm := r }) ∧
      Whole.Step cfg ipChoices q (.discardOverlap4 eff.val (wire p.val) (castOf link))
        { q with reasm := q.reasm.filter fun e => decide (e.1 ≠ Host.key4 (wire p.val)) } ∧
      ReasmInv mem tables r (q.reasm.filter fun e => decide (e.1 ≠ Host.key4 (wire p.val))) ∧
      r.count = s1.reasm.count ∧ r.data_max = s1.reasm.data_max ∧ r.holding = s1.reasm.holding := by
  have allowed := taken_source_route_allowed taken
  have header := taken_ingress_spec p
  rw [taken, WP.spec_ok] at header
  obtain ⟨start, offset, startIs⟩ := Library.ok_of_spec
    (UScalar.mul_spec (x := (UScalar.cast .Usize h.fragment_offset : Usize)) (y := 8#usize) (by scalar_tac))
  have starts : start.val = (piece4 (wire p.val)).start := by
    rw [startIs, U16.cast_Usize_val_eq, header.1.fragment_offset_eq]; exact Nat.mul_comm _ _
  have headerFits : h.header_len.val ≤ h.total_len.val := by
    rw [header.1.header_len_eq, header.1.total_len_eq]; exact input.1.fields.header_le_total
  have totalFits : h.total_len.val ≤ p.length := by
    rw [header.1.total_len_eq]; exact input.1.fields.total_le_len.trans_eq (wire_length p.val)
  obtain ⟨data, octets, dataIs, _⟩ := Library.ok_of_spec (show
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) p
        { start := h.header_len, «end» := h.total_len } ⦃ sl =>
        sl.val = p.val.slice h.header_len.val h.total_len.val ∧
        sl.length = h.total_len.val - h.header_len.val ⦄ by
    step as ⟨sl, h1, h2⟩; exact ⟨h1, h2⟩)
  have none_ : data.length = 0 := by
    have carries : wire data.val = payload4 (wire p.val) := by
      rw [dataIs, header.1.header_len_eq, header.1.total_len_eq]
      unfold payload4 slice v4HeaderLen; simp [List.slice, wire_take, wire_drop]
    exact (wire_length data.val).symm.trans (congrArg List.length (carries.trans empty))
  obtain ⟨slots, _, at_, find⟩ := reasm_find_spec mem tables s1.reasm q.reasm key table canonical
  have run := no_data_run link taken offset octets none_ (starts ▸ within) clock named expire find.ok_eq
  by_cases below : at_ < s1.reasm.count
  · obtain ⟨inside, base, slot⟩ := find.found below
    obtain ⟨_, _, wf⟩ := table.wf.memSlices
    have notHeld : s1.reasm.holding.val ≠ at_.val := fun same => by
      have active := slot.active
      obtain rfl := Library.ok_inj (find.slots_ref.symm.trans wf.slots_ref)
      rw [(wf.held_iff at_.val below).mpr same.symm] at active; cases active
    obtain ⟨_, r, freed⟩ := reasm_free_spec mem tables s1.reasm q.reasm at_ table below notHeld slots find.slots_ref
    have kept := freed.inv
    simp only [slot.active, ↓reduceIte, slot.key_eq, keyIs] at kept
    exact .inr ⟨r, by rw [run]; simp only [below, ↓reduceIte, freed.ok_eq, bind_ok],
      StepDiscardOverlap4Facts.step {
        held_none := unheld
        input := input
        source_route_allowed := allowed
        aligned := fun _ => by rw [empty]; rfl
        reassembly := base
        mem := keyIs ▸ slot.mem
        before_deadline := unexpired base slot.mem
        ends := .inl empty
        state_eq := rfl },
      kept, freed.count_eq, freed.data_max_eq, freed.holding_eq⟩
  · have gone : ∀ r, (Host.key4 (wire p.val), r) ∉ q.reasm := fun r held =>
      find.missing (UScalar.eq_of_val_eq (by have := find.le_count; scalar_tac)) r (keyIs ▸ held)
    have part := input.2.2.2
    exact .inl ⟨by rw [run]; simp only [below, ↓reduceIte],
      .inl ⟨allowed,
        ⟨fun whole => part whole.left.right.left, fun whole => part (acceptedAcquiring4_whole whole.left)⟩,
        fun whole => part whole.right.right.left, fun _ => .inr (.inr (.inr ⟨empty, gone⟩))⟩, rfl⟩

end IpLayerV4
