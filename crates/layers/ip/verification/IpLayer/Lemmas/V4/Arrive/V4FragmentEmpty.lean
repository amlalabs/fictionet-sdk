import FictionetLayerIp.Groups.v4_fragment
import IpLayer.Inv.IpInv.FrameTactic
import IpLayer.Lemmas.FrontFitting
import IpLayer.Lemmas.Reassemble.ReasmFind
import IpLayer.Lemmas.Reassemble.ReasmFreeWfExc
import Library

/-! # An IPv4 fragment with no data ends its reassembly

`v4_fragment_no_data_run`: what `v4.fragment` runs for a fragment with no data, once the reassemblies
past their deadline have ended. `v4_fragment_ends`: the slot `find` names for the fragment's key is
freed at `eff`, and the table is left without that key's reassembly. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- `v4.fragment` on a fragment with no data that starts inside the reassembly room: after
`Ip::expire_key` it frees the slot `find` names for its key, or does no more. -/
theorem v4_fragment_no_data_run {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {s s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now eff : U64} (link : fictionet_interface_packets.LinkCast)
    {p data : Slice U8} {h : fictionet_proto_ip.ipv4.Header} {start at_ : Usize}
    (taken : v4.taken_ingress p = ok (some h))
    (offset : (UScalar.cast .Usize h.fragment_offset : Usize) * 8#usize = ok start)
    (octets : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) p
      { start := h.header_len, «end» := h.total_len } = ok data)
    (none_ : data.length = 0) (within : start.val ≤ s.reasm.data_max.val)
    (clock : (if now > s.host.now then (ok now : Result U64) else ok s.host.now) = ok eff)
    (expire : Ip.expire_key mem s
      { source := core.convert.num.FromU128U32.from h.source,
        destination := core.convert.num.FromU128U32.from h.destination,
        id := core.convert.num.FromU32U16.from h.identification, version := .V4, protocol := h.protocol } eff = ok s1)
    (found : reasm.Reassembly.find mem s1.reasm
      { source := core.convert.num.FromU128U32.from h.source,
        destination := core.convert.num.FromU128U32.from h.destination,
        id := core.convert.num.FromU32U16.from h.identification, version := .V4, protocol := h.protocol } = ok at_) :
    v4.fragment mem s now link p =
      if at_ < s1.reasm.count then do
        let r ← reasm.Reassembly.free mem s1.reasm at_
        ok (fictionet_core.layer.Arrival.Done, { s1 with host := { s1.host with now := eff }, reasm := r })
      else ok (fictionet_core.layer.Arrival.Done, s1) := by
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

/-- Freeing at `eff` the slot `find` names for a key keeps the invariant, with that key's reassembly gone
from the table. -/
theorem v4_fragment_ends {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} (hinv : IpInv mem c e4 e6 g4 g6 s q)
    {key : reasm.Key} {k : Key} (keyIs : keyOf key = k)
    {eff : U64} (later : s.host.now.val ≤ eff.val) (small : eff.val < U64.max)
    {at_ : Usize} (found : reasm.Reassembly.find mem s.reasm key = ok at_) (below : at_.val < s.reasm.count.val) :
    ∃ r base, reasm.Reassembly.free mem s.reasm at_ = ok r ∧ (k, base) ∈ q.reasm ∧
      IpInv mem c e4 e6 g4 g6 { s with host := { s.host with now := eff }, reasm := r }
        { q with reasm := q.reasm.filter fun e => decide (e.1 ≠ k) } := by
  obtain ⟨slots, octets, slices⟩ := hinv.reasm.wf.memSlices
  obtain ⟨_, find⟩ := reasm_find_wf_spec mem s.reasm key hinv.reasm.wf slots slices.slots_ref
  obtain rfl := Library.ok_inj (found.symm.trans find.ok_eq)
  obtain ⟨inside, active, keyEq⟩ := find.found below
  obtain ⟨_, entryOf, _⟩ := hinv.reasm.matchSlices slots octets slices.slots_ref slices.memory_ref
  obtain ⟨base, entry, _⟩ := entryOf at_.val below inside active
  rw [keyEq, keyIs] at entry
  have notHeld : s.reasm.holding.val ≠ at_.val := fun same => by
    rw [(slices.held_iff at_.val below).mpr same.symm] at active; cases active
  obtain ⟨_, r, freed⟩ :=
    reasm_free_spec mem (hostOf c e4 e6 g4 g6) s.reasm q.reasm at_ hinv.reasm below notHeld slots slices.slots_ref
  have table := freed.inv
  simp only [active, ↓reduceIte, keyEq, keyIs] at table
  have kept : ∀ e ∈ q.reasm.filter (fun e => decide (e.1 ≠ k)), e ∈ q.reasm := fun _ he => (List.mem_filter.mp he).1
  have atEff := ipInv_with_now hinv eff later small
  exact ⟨r, base, freed.ok_eq, entry,
    IpInvFrame.inv_frame atEff [.reasmMemory, .reasmSlots, .reasmHolding, .reasmEarliest] [.reasm]
      (by ip_frame_same [freed.count_eq, freed.data_max_eq])
      (by ip_frame_same)
      (by
        ip_frame_rest
        case reasm => exact table
        case reasmV4Ok => exact fun k0 r0 hm => atEff.reasmV4Ok k0 r0 (kept _ hm)
        case sound => exact fun k0 r0 hm => atEff.sound k0 r0 (kept _ hm)
        case v4Live => exact fun s0 d0 p0 i0 r0 hm => atEff.v4Live s0 d0 p0 i0 r0 (kept _ hm)
        case holdNone =>
          show r.holding = r.count
          rw [freed.holding_eq, freed.count_eq]; exact hinv.holdNone)⟩

end IpLayerV4
