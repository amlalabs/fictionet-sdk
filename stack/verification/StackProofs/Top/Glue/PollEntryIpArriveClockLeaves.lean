import StackProofs.Top.Glue.PollEntryIpConfigClockLeaves
import StackProofs.Lemmas.Driven.IpMemory
import IpLayer.Lemmas.V6.Base.ForUs6Loop
import IpLayer.Top.Arrive.Clock
import FictionetLayerIp.Groups.v6_arrive

/-! What the arrival of a fragment runs, and IP's clock over an arrival, against a bound. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

section FragmentCalls

open fictionet_layer_ip IpLayerWire IpLayerV6
open fictionet_core.layer (Arrival)

/-! What a fragment's arrival runs: the expiry before it, and its place in a slot. -/

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The branches `Ip.expire_key` takes, by the slot its search gives. Every proof of the stack about it reads this. -/
theorem ip_expire_key_eq (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (key : reasm.Key) (eff : U64) :
    Ip.expire_key mem s key eff = (do
      let idx ← reasm.Reassembly.find mem s.reasm key
      if idx = s.reasm.count then Ip.expire mem s eff
      else
        let b ← reasm.Reassembly.expired mem s.reasm idx eff
        if b then Ip.end_slot mem s idx eff else ok s) := by
  unfold Ip.expire_key; rfl

theorem ip_expire_key_run
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (key : reasm.Key) (eff : U64) (idx : Usize) (hfind : reasm.Reassembly.find mem s.reasm key = ok idx) :
    Ip.expire_key mem s key eff =
      if idx = s.reasm.count then Ip.expire mem s eff
      else (do
        let b ← reasm.Reassembly.expired mem s.reasm idx eff
        if b then Ip.end_slot mem s idx eff else ok s) := by
  rw [ip_expire_key_eq, hfind, bind_ok]

/-- What a run of `Ip::expire_key` was: the end of every reassembly that is due, nothing, or the end of one. -/
theorem ip_expire_key_cases
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {key : reasm.Key} {now : U64} (ran : Ip.expire_key mem s key now = ok s') :
    Ip.expire mem s now = ok s' ∨ s' = s ∨ ∃ i, Ip.end_slot mem s i now = ok s' := by
  rw [ip_expire_key_eq] at ran
  obtain ⟨idx, _, ran⟩ := Library.bind_ok_inv ran
  split at ran
  · exact .inl ran
  · obtain ⟨b, _, ran⟩ := Library.bind_ok_inv ran
    cases b with
    | false => exact .inr (.inl (Result.ok_injective ran).symm)
    | true => exact .inr (.inr ⟨idx, ran⟩)

/-- A change `f` of the host that `Ip::expire` and `Ip::end_slot` carry along, `Ip::expire_key` carries along. -/
theorem ip_expire_key_carries
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (f : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (key : reasm.Key) (now : U64)
    (table : (f s).reasm = s.reasm)
    (expire : Ip.expire mem (f s) now = Std.bind (Ip.expire mem s now) fun r => ok (f r))
    (end_slot : ∀ i, Ip.end_slot mem (f s) i now = Std.bind (Ip.end_slot mem s i now) fun r => ok (f r)) :
    Ip.expire_key mem (f s) key now = Std.bind (Ip.expire_key mem s key now) fun r => ok (f r) := by
  simp only [ip_expire_key_eq, table, Std.bind_assoc]
  congr 1; funext idx
  split_ifs
  · exact expire
  · simp only [Std.bind_assoc]
    congr 1; funext b
    cases b with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    | true => simpa only [↓reduceIte] using end_slot idx

/-- What `v6.gather` reads of a fragment: its header `f`, the first octet `start` of its data in the datagram, the
octet `from_` of the packet where the data starts, and the `data`. -/
structure FragmentReads6 (p : Slice U8) (h : fictionet_proto_ip.ipv6.Packet) (at_f : Usize)
    (f : fictionet_proto_ip.ipv6.Fragment) (start from_ : Usize) (data : Slice U8) : Prop where
  fragment : fictionet_proto_ip.ipv6.fragment_at p at_f = ok (some f)
  start : UScalar.cast .Usize f.offset * 8#usize = ok start
  data_at : at_f + 8#usize = ok from_
  data : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) p
    { start := from_, «end» := h.end } = ok data

/-- The key of the datagram that the fragment is of. -/
abbrev fragmentKey6 (h : fictionet_proto_ip.ipv6.Packet) (f : fictionet_proto_ip.ipv6.Fragment) : reasm.Key :=
  { source := h.source, destination := h.destination, id := f.identification, version := .V6, protocol := 0#u8 }

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {s s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {cast : fictionet_interface_packets.LinkCast} {p : Slice U8} {h : fictionet_proto_ip.ipv6.Packet} {at_f : Usize}
  {f : fictionet_proto_ip.ipv6.Fragment} {start from_ : Usize} {data : Slice U8}

private theorem head_val : (reasm.HEAD : Usize).val = 128 := by simp [reasm.HEAD]

private theorem clock_run {now x eff : U64} (clock : (if now > x then now else x) = eff) :
    (if now > x then ok now else ok x) = (ok eff : Result U64) := by
  rw [← clock]; split_ifs <;> rfl

/-- One with no data, with its header past octet 128, or with data past what a slot holds, changes nothing. -/
theorem v6_gather_drop (now : U64) (reads : FragmentReads6 p h at_f f start from_ data)
    (why : data.length = 0 ∨ 128 < at_f.val ∨ s.reasm.data_max.val < start.val + data.length) :
    v6.gather mem s now cast p h at_f = ok (Arrival.Done, s) := by
  obtain ⟨empty, empty_run, empty_iff⟩ := ok_of_spec (core.slice.Slice.is_empty_spec data)
  unfold v6.gather
  refine v6_step_bind reads.fragment ?_; simp only [lift, bind_ok]
  refine v6_step_bind reads.start (v6_step_bind reads.data_at (v6_step_bind reads.data (v6_step_bind empty_run ?_)))
  by_cases none_ : empty = true
  · exact ite_eq_left none_
  rw [ite_eq_right none_]
  have some_ : data.length ≠ 0 := fun no => none_ (empty_iff.mpr no)
  by_cases far : at_f > reasm.HEAD
  · exact ite_eq_left far
  rw [ite_eq_right far]
  have near : ¬ 128 < at_f.val := fun more => far (by show (reasm.HEAD : Usize).val < at_f.val; rw [head_val]; exact more)
  by_cases long : Slice.len data > s.reasm.data_max
  · exact ite_eq_left long
  rw [ite_eq_right long]
  obtain ⟨rest, rest_run, rest_val, _⟩ := ok_of_spec
    (UScalar.sub_spec (x := s.reasm.data_max) (y := Slice.len data) (by scalar_tac))
  refine v6_step_bind rest_run ?_
  have size := Slice.len_val data
  exact ite_eq_left (show rest.val < start.val by omega)

/-- Any other is gathered after the expiry before it, in the slot that `slot_for` finds, or dropped with every slot
in use. -/
theorem v6_gather_slot {now eff : U64} (reads : FragmentReads6 p h at_f f start from_ data)
    (some_ : 0 < data.length) (near : at_f.val ≤ 128) (room : start.val + data.length ≤ s.reasm.data_max.val)
    (clock : (if now > s.host.now then now else s.host.now) = eff)
    {end_ : Usize} (end_run : start + Slice.len data = ok end_)
    (expired : Ip.expire_key mem s (fragmentKey6 h f) eff = ok s1) {slot : Usize} {r0 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (found : v4.slot_for mem s1.reasm (fragmentKey6 h f) eff v6.REASSEMBLY_MS = ok (slot, r0))
    (host1 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (stamped : host1 = { s1.host with now := eff }) :
    v6.gather mem s now cast p h at_f =
      if slot = r0.count then ok (Arrival.Done, { s1 with host := host1, reasm := r0 }) else (do
        let (p1, r1) ← reasm.Reassembly.place mem r0 slot start data reasm.Overlaps.Refused
        let b3 ← match p1 with | .In => ok false | .Overlap => ok true
        if b3 then
          let r4 ← reasm.Reassembly.abandon mem r1 slot
          ok (Arrival.Done, { s1 with host := host1, reasm := r4 })
        else
          let (b1, r2) ← reasm.Reassembly.ends mem r1 slot end_ f.more
          if b1 then
            let i6 ← fictionet_proto_ip.ipv6.ecn p
            let (b2, r3) ← reasm.Reassembly.mark_ecn mem r2 slot i6
            if b2 then
              if start = 0#usize then
                let slots ← mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r3.slots
                let own ← Slice.index_usize slots slot
                if own.head = 0#usize then
                  let s2 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) p { «end» := at_f }
                  let r4 ← reasm.Reassembly.keep_headers mem r3 slot s2
                  let (s3, as_mut_back) ← mem.coreconvertAsMutSelf_SlotsSliceSlotInst.as_mut r4.slots
                  let (own1, index_mut_back) ← Slice.index_mut_usize s3 slot
                  let i7 := Slice.len data
                  let (s4, to_slice_mut_back) ← lift (Array.to_slice_mut own1.zero_quote)
                  let s5 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) p { start := at_f, «end» := from_ }
                  let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s4 s5
                  let a := to_slice_mut_back s6
                  let s7 := index_mut_back { own1 with zero := i7, cast := cast, next := f.next_header, field := h.field, zero_quote := a }
                  let t_sl := as_mut_back s7
                  let b4 ← reasm.Reassembly.complete mem { r4 with slots := t_sl } slot
                  if b4 then v6.reassembled mem { s1 with host := host1, reasm := { r4 with slots := t_sl } } eff slot
                  else ok (Arrival.Done, { s1 with host := host1, reasm := { r4 with slots := t_sl } })
                else
                  let b4 ← reasm.Reassembly.complete mem r3 slot
                  if b4 then v6.reassembled mem { s1 with host := host1, reasm := r3 } eff slot
                  else ok (Arrival.Done, { s1 with host := host1, reasm := r3 })
              else
                let b4 ← reasm.Reassembly.complete mem r3 slot
                if b4 then v6.reassembled mem { s1 with host := host1, reasm := r3 } eff slot
                else ok (Arrival.Done, { s1 with host := host1, reasm := r3 })
            else
              let r4 ← reasm.Reassembly.free mem r3 slot
              ok (Arrival.Done, { s1 with host := host1, reasm := r4 })
          else
            let r3 ← reasm.Reassembly.free mem r2 slot
            ok (Arrival.Done, { s1 with host := host1, reasm := r3 })) := by
  subst stamped
  obtain ⟨empty, empty_run, empty_iff⟩ := ok_of_spec (core.slice.Slice.is_empty_spec data)
  have empty_ : empty = false := Bool.eq_false_iff.mpr fun yes => by have := empty_iff.mp yes; omega
  have far : ¬ at_f > reasm.HEAD := fun more => by
    have : (reasm.HEAD : Usize).val < at_f.val := more
    rw [head_val] at this; omega
  have long : ¬ Slice.len data > s.reasm.data_max := by scalar_tac
  obtain ⟨rest, rest_run, rest_val, _⟩ := ok_of_spec
    (UScalar.sub_spec (x := s.reasm.data_max) (y := Slice.len data) (by scalar_tac))
  rw [Slice.len_val] at rest_val
  have past : ¬ start > rest := fun more => by have : rest.val < start.val := more; omega
  unfold v6.gather
  refine v6_step_bind reads.fragment ?_; simp only [lift, bind_ok]
  refine v6_step_bind reads.start (v6_step_bind reads.data_at (v6_step_bind reads.data (v6_step_bind empty_run ?_)))
  simp only [empty_, Bool.false_eq_true, ↓reduceIte, far, long]
  refine v6_step_bind rest_run ?_; simp only [past, ↓reduceIte]
  exact v6_step_bind (clock_run clock) (v6_step_bind end_run (v6_step_bind expired (v6_step_bind found rfl)))

/-- Any other is gathered the same once the expiry before it has been made. -/
theorem v6_gather_ended {now eff : U64} (reads : FragmentReads6 p h at_f f start from_ data)
    (some_ : 0 < data.length) (near : at_f.val ≤ 128) (room : start.val + data.length ≤ s.reasm.data_max.val)
    (clock : (if now > s.host.now then now else s.host.now) = eff)
    (clock1 : (if now > s1.host.now then now else s1.host.now) = eff) (same : s1.reasm.data_max = s.reasm.data_max)
    (first : Ip.expire_key mem s (fragmentKey6 h f) eff = ok s1) (again : Ip.expire_key mem s1 (fragmentKey6 h f) eff = ok s1) :
    v6.gather mem s now cast p h at_f = v6.gather mem s1 now cast p h at_f := by
  obtain ⟨empty, empty_run, empty_iff⟩ := ok_of_spec (core.slice.Slice.is_empty_spec data)
  have empty_ : empty = false := Bool.eq_false_iff.mpr fun yes => by have := empty_iff.mp yes; omega
  have far : ¬ at_f > reasm.HEAD := fun more => by
    have : (reasm.HEAD : Usize).val < at_f.val := more
    rw [head_val] at this; omega
  have long : ¬ Slice.len data > s.reasm.data_max := by scalar_tac
  obtain ⟨rest, rest_run, rest_val, _⟩ := ok_of_spec
    (UScalar.sub_spec (x := s.reasm.data_max) (y := Slice.len data) (by scalar_tac))
  rw [Slice.len_val] at rest_val
  have past : ¬ start > rest := fun more => by have : rest.val < start.val := more; omega
  unfold v6.gather
  simp only [reads.fragment, bind_ok, lift, reads.start, reads.data_at, reads.data, empty_run, empty_, Bool.false_eq_true,
    ↓reduceIte, far, same, long, rest_run, past, clock_run clock, clock_run clock1, first, again]

end FragmentCalls

theorem ip_arrive_clock_le {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {now bound : U64}
    {below : fictionet_interface_packets.ToIp (Slice U8)} {a}
    (ha : (StackDriven.Prepare.ipTakes R MB).arrive ip now below = ok (a, ip'))
    (hcur : ip.host.now.val ≤ bound.val) (hnow : now.val ≤ bound.val) :
    ip'.host.now.val ≤ bound.val := by
  have := (IpLayerTop.arrive_clock StackDriven.ipMem_laws ha).2
  omega

end StackGlue.Poll
