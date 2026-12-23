import StackProofs.Top.Glue.PollEntryIpConfigClockLeaves
import IpLayer.Top.LaterClock
import IpLayer.Lemmas.V6.Base.ForUs6Loop
import FictionetLayerIp.Groups.cast6
import FictionetLayerIp.Groups.v4_Host_acquired4_loop
import FictionetLayerIp.Groups.v6_solicited_node
import FictionetLayerIp.Groups.v4_arrive
import FictionetLayerIp.Groups.v6_arrive
import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8Err_f4d41eff4a1c01bb

/-! Pure native IP clock-bound leaf for `Ip.Takes.arrive`: IPv4/IPv6 packet
delivery, ICMP replies/redirects, fragmentation reassembly, and link-up notices. -/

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

private abbrev ipMem (R MB : Usize) :=
  IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage4ArrayU8MBArrayPathMtu461ArrayPmtu661
    R MB

private theorem if_eq_ok_cases {α : Type _} {c : Prop} [Decidable c] {t e : Result α} {r : α}
    (h : (if c then t else e) = ok r) : t = ok r ∨ e = ok r := by
  by_cases hc : c
  · left; simp only [hc, ↓reduceIte] at h; exact h
  · right; simp only [hc, ↓reduceIte] at h; exact h

private theorem v4_echo_keeps_now {R MB : Usize}
    {h h' : StackIpHost R MB} {hdr : fictionet_proto_ip.ipv4.Header}
    {req : fictionet_proto_ip.icmp.Echo} {p : Slice U8}
    (he : fictionet_layer_ip.v4.echo (ipMem R MB) h hdr req p = ok h') : h'.now = h.now := by
  have hEq : fictionet_layer_ip.v4.echo (ipMem R MB) h hdr req p =
      Std.bind (fictionet_layer_ip.v4.echo (ipMem R MB) h hdr req p)
        (fun r => ok (IpLayerTop.withOwed h (IpLayerTop.hostOwed r))) := by
    unfold fictionet_layer_ip.v4.echo
    frame_steps closing (IpLayerTop.v4_send_owed _ _ _ _ _)
  exact owed_only_keeps_now hEq he

private theorem v4_handle_redirect_keeps_now {R MB : Usize}
    {h h' : StackIpHost R MB} {sender : U32} {msg : Slice U8}
    (hr : fictionet_layer_ip.v4.handle_redirect (ipMem R MB) h sender msg = ok h') : h'.now = h.now := by
  have hEq : fictionet_layer_ip.v4.handle_redirect (ipMem R MB) h sender msg =
      Std.bind (fictionet_layer_ip.v4.handle_redirect (ipMem R MB) h sender msg)
        (fun r => ok { r with now := h.now }) := by
    unfold fictionet_layer_ip.v4.handle_redirect
    frame_steps
  rw [hr, Std.bind_ok, ok.injEq] at hEq
  exact congrArg (·.now) hEq

private theorem v6_echo_keeps_now {R MB : Usize}
    {h h' : StackIpHost R MB} {pkt : fictionet_proto_ip.ipv6.Packet}
    {at_ : Usize} {req : fictionet_proto_ip.icmp.Echo} {p : Slice U8}
    (he : fictionet_layer_ip.v6.echo (ipMem R MB) h pkt at_ req p = ok h') : h'.now = h.now := by
  have hEq : fictionet_layer_ip.v6.echo (ipMem R MB) h pkt at_ req p =
      Std.bind (fictionet_layer_ip.v6.echo (ipMem R MB) h pkt at_ req p)
        (fun r => ok (IpLayerTop.withOwed h (IpLayerTop.hostOwed r))) := by
    unfold fictionet_layer_ip.v6.echo
    frame_steps closing (IpLayerTop.v6_send_owed _ _ _ _ _ _)
  exact owed_only_keeps_now hEq he

private theorem v6_echo_whole_keeps_now {R MB : Usize}
    {h h' : StackIpHost R MB} {pkt : fictionet_proto_ip.ipv6.Packet}
    {at_ : Usize} {p : Slice U8}
    (he : fictionet_layer_ip.v6.echo_whole (ipMem R MB) h pkt at_ p = ok h') : h'.now = h.now := by
  unfold fictionet_layer_ip.v6.echo_whole at he
  obtain ⟨o, -, he⟩ := Library.bind_ok_inv he
  cases o with
  | none => cases Library.ok_inj he; rfl
  | some m =>
    cases m with
    | V6EchoRequest _ _ =>
      obtain ⟨b, -, he⟩ := Library.bind_ok_inv he
      cases b with
      | true => cases Library.ok_inj he; rfl
      | false => exact v6_echo_keeps_now he
    | _ => cases Library.ok_inj he; rfl

private theorem v6_parameter_keeps_now {R MB : Usize}
    {h h' : StackIpHost R MB} {now : U64}
    {cast : fictionet_interface_packets.LinkCast} {p : Slice U8}
    {prob : fictionet_layer_ip.v6.Problem}
    (hp : fictionet_layer_ip.v6.parameter (ipMem R MB) h now cast p prob = ok h') : h'.now = h.now := by
  have hEq : fictionet_layer_ip.v6.parameter (ipMem R MB) h now cast p prob =
      Std.bind (fictionet_layer_ip.v6.parameter (ipMem R MB) h now cast p prob)
        (fun r => ok (IpLayerTop.withOwed h (IpLayerTop.hostOwed r))) := by
    unfold fictionet_layer_ip.v6.parameter
    frame_steps closing (IpLayerTop.v6_report_owed _ _ _ _ _ _)
  exact owed_only_keeps_now hEq hp

private theorem v4_timed_out_keeps_now {R MB : Usize}
    {h h' : StackIpHost R MB} {rsm} {at_ : Usize} {now : U64}
    (ht : fictionet_layer_ip.v4.timed_out (ipMem R MB) h rsm at_ now = ok h') : h'.now = h.now := by
  have hEq : fictionet_layer_ip.v4.timed_out (ipMem R MB) h rsm at_ now =
      Std.bind (fictionet_layer_ip.v4.timed_out (ipMem R MB) h rsm at_ now)
        (fun r => ok (IpLayerTop.withOwed h (IpLayerTop.hostOwed r))) := by
    unfold fictionet_layer_ip.v4.timed_out
    frame_steps closing (IpLayerTop.v4_send_owed _ _ _ _ _)
  exact owed_only_keeps_now hEq ht

private theorem v6_timed_out_keeps_now {R MB : Usize}
    {h h' : StackIpHost R MB} {rsm} {at_ : Usize} {now : U64}
    (ht : fictionet_layer_ip.v6.timed_out (ipMem R MB) h rsm at_ now = ok h') : h'.now = h.now := by
  have hEq : fictionet_layer_ip.v6.timed_out (ipMem R MB) h rsm at_ now =
      Std.bind (fictionet_layer_ip.v6.timed_out (ipMem R MB) h rsm at_ now)
        (fun r => ok (IpLayerTop.withOwed h (IpLayerTop.hostOwed r))) := by
    unfold fictionet_layer_ip.v6.timed_out
    frame_steps closing (IpLayerTop.v6_report_owed _ _ _ _ _ _)
  exact owed_only_keeps_now hEq ht

private theorem ip_end_slot_clock_le {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {at_ : Usize} {now bound : U64}
    (he : fictionet_layer_ip.Ip.end_slot (ipMem R MB) ip at_ now = ok ip')
    (hcur : ip.host.now.val ≤ bound.val) (hnow : now.val ≤ bound.val) :
    ip'.host.now.val ≤ bound.val := by
  unfold fictionet_layer_ip.Ip.end_slot at he
  obtain ⟨now1, hct, he⟩ := Library.bind_ok_inv he
  have h1le : now1.val ≤ bound.val := (call_time_val_le hct).trans hnow
  obtain ⟨clock, pick, he⟩ := Library.bind_ok_inv he
  have hclock : clock.val ≤ bound.val := by rw [IpLayerHost.later_clock_val pick]; omega
  obtain ⟨slot, -, he⟩ := Library.bind_ok_inv he
  obtain ⟨_, -, he⟩ := Library.bind_ok_inv he
  obtain ⟨h1, hh1, he⟩ := Library.bind_ok_inv he
  obtain ⟨_, -, he⟩ := Library.bind_ok_inv he
  cases Library.ok_inj he
  rcases if_eq_ok_cases hh1 with hh1 | hh1
  · cases hver : slot.key.version with
    | V4 => simp only [hver] at hh1; rw [v4_timed_out_keeps_now hh1]; exact hclock
    | V6 => simp only [hver] at hh1; rw [v6_timed_out_keeps_now hh1]; exact hclock
  · cases Library.ok_inj hh1; exact hclock

private theorem ip_expire_key_clock_le {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {key : fictionet_layer_ip.reasm.Key} {now bound : U64}
    (he : fictionet_layer_ip.Ip.expire_key (ipMem R MB) ip key now = ok ip')
    (hcur : ip.host.now.val ≤ bound.val) (hnow : now.val ≤ bound.val) :
    ip'.host.now.val ≤ bound.val := by
  rcases ip_expire_key_cases he with he | rfl | ⟨_, he⟩
  · exact (ip_expire_keeps he hcur hnow).1
  · exact hcur
  · exact ip_end_slot_clock_le he hcur hnow

private theorem v4_reassembled_keeps_now {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {now : U64} {at_ : Usize} {a}
    (hr : fictionet_layer_ip.v4.reassembled (ipMem R MB) ip now at_ = ok (a, ip')) :
    ip'.host.now = ip.host.now := by
  unfold fictionet_layer_ip.v4.reassembled at hr
  obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
  obtain ⟨⟨_, _⟩, -, hr⟩ := Library.bind_ok_inv hr
  simp only [Std.uncurry_apply_pair] at hr
  iterate 2 obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
  obtain ⟨⟨b, _⟩, -, hr⟩ := Library.bind_ok_inv hr
  simp only [Std.uncurry_apply_pair] at hr
  cases b with
  | false =>
    obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
    cases (Library.ok_pair_inj hr).2; rfl
  | true =>
    iterate 2 obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
    split at hr
    · obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
      cases (Library.ok_pair_inj hr).2; rfl
    · obtain ⟨o1, -, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨h1, hh1, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
      cases (Library.ok_pair_inj hr).2
      cases o1 with
      | none => cases Library.ok_inj hh1; rfl
      | some _ =>
        dsimp only at hh1
        rcases if_eq_ok_cases hh1 with hh1 | hh1
        · obtain ⟨_, -, hh1⟩ := Library.bind_ok_inv hh1
          obtain ⟨b2, -, hh1⟩ := Library.bind_ok_inv hh1
          cases b2 with
          | true => cases Library.ok_inj hh1; rfl
          | false =>
            iterate 2 obtain ⟨_, -, hh1⟩ := Library.bind_ok_inv hh1
            rcases if_eq_ok_cases hh1 with hh1 | hh1
            · iterate 2 obtain ⟨_, -, hh1⟩ := Library.bind_ok_inv hh1
              rcases if_eq_ok_cases hh1 with hh1 | hh1
              · iterate 6 obtain ⟨_, -, hh1⟩ := Library.bind_ok_inv hh1
                exact v4_echo_keeps_now hh1
              · rcases if_eq_ok_cases hh1 with hh1 | hh1
                · exact v4_handle_redirect_keeps_now hh1
                · cases Library.ok_inj hh1; rfl
            · cases Library.ok_inj hh1; rfl
        · cases Library.ok_inj hh1; rfl

private theorem v6_reassembled_keeps_now {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {now : U64} {at_ : Usize} {a}
    (hr : fictionet_layer_ip.v6.reassembled (ipMem R MB) ip now at_ = ok (a, ip')) :
    ip'.host.now = ip.host.now := by
  unfold fictionet_layer_ip.v6.reassembled at hr
  obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
  obtain ⟨⟨_, _⟩, -, hr⟩ := Library.bind_ok_inv hr
  simp only [Std.uncurry_apply_pair] at hr
  iterate 2 obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
  obtain ⟨⟨b, _⟩, -, hr⟩ := Library.bind_ok_inv hr
  simp only [Std.uncurry_apply_pair] at hr
  cases b with
  | false =>
    obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
    cases (Library.ok_pair_inj hr).2; rfl
  | true =>
    iterate 2 obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
    split at hr
    · obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
      cases (Library.ok_pair_inj hr).2; rfl
    · obtain ⟨r1, -, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨h1, hh1, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
      cases (Library.ok_pair_inj hr).2
      cases r1 with
      | Ok hdec =>
        cases htail : hdec.tail with
        | Upper _ _ =>
          simp only [htail] at hh1
          split at hh1
          · exact v6_echo_whole_keeps_now hh1
          · cases Library.ok_inj hh1; rfl
        | Ipsec _ _ | NoNext _ | Fragment _ =>
          simp only [htail] at hh1; cases Library.ok_inj hh1; rfl
      | Err _ =>
        obtain ⟨o1, -, hh1⟩ := Library.bind_ok_inv hh1
        cases o1 with
        | none => cases Library.ok_inj hh1; rfl
        | some _ => exact v6_parameter_keeps_now hh1

private theorem v4_icmp_clock_le {R MB : Usize}
    {h h' : StackIpHost R MB} {now bound : U64}
    {arr : fictionet_layer_ip.v4.Arrived} {d : Slice U8} {a}
    (hi : fictionet_layer_ip.v4.icmp (ipMem R MB) h now arr d = ok (a, h'))
    (hcur : h.now.val ≤ bound.val) (hnow : now.val ≤ bound.val) :
    h'.now.val ≤ bound.val := by
  have htickOpt : ∀ {h0 h2 : StackIpHost R MB} {now1 : U64},
      h0.now.val ≤ bound.val → now1.val ≤ bound.val →
      (if h0.routes4_len != 0#usize then fictionet_layer_ip.Host.set_now (ipMem R MB) h0 now1 else ok h0) =
        ok h2 → h2.now.val ≤ bound.val := by
    intro h0 h2 now1 h0le hn1 hrun
    split at hrun
    · exact host_set_now_clock_le hrun h0le hn1
    · cases Library.ok_inj hrun; exact h0le
  unfold fictionet_layer_ip.v4.icmp at hi
  obtain ⟨o, -, hi⟩ := Library.bind_ok_inv hi
  cases o with
  | none => cases (Library.ok_pair_inj hi).2; exact hcur
  | some _ =>
    iterate 2 obtain ⟨_, -, hi⟩ := Library.bind_ok_inv hi
    split at hi
    · obtain ⟨⟨now1, h1⟩, ht, hi⟩ := Library.bind_ok_inv hi
      simp only [Std.uncurry_apply_pair] at hi
      obtain ⟨hn1, hh1⟩ := host_tick_clock_le ht hcur hnow
      split at hi
      · obtain ⟨h2, hs, hi⟩ := Library.bind_ok_inv hi
        cases (Library.ok_pair_inj hi).2; exact host_set_now_clock_le hs hh1 hn1
      · cases (Library.ok_pair_inj hi).2; exact hh1
    · obtain ⟨_, -, hi⟩ := Library.bind_ok_inv hi
      split at hi
      · obtain ⟨_, -, hi⟩ := Library.bind_ok_inv hi
        split at hi
        · split at hi
          · obtain ⟨h1, hset, hi⟩ := Library.bind_ok_inv hi
            have h1le := host_settle_owed_clock_le hset hcur hnow
            split at hi
            · cases (Library.ok_pair_inj hi).2; exact h1le
            · obtain ⟨⟨now1, h2⟩, ht, hi⟩ := Library.bind_ok_inv hi
              simp only [Std.uncurry_apply_pair] at hi
              obtain ⟨hn1, hh2⟩ := host_tick_clock_le ht h1le hnow
              obtain ⟨h3, hh3, hi⟩ := Library.bind_ok_inv hi
              iterate 6 obtain ⟨_, -, hi⟩ := Library.bind_ok_inv hi
              obtain ⟨h4, hecho, hi⟩ := Library.bind_ok_inv hi
              cases (Library.ok_pair_inj hi).2
              rw [v4_echo_keeps_now hecho]; exact htickOpt hh2 hn1 hh3
          · obtain ⟨⟨now1, h1⟩, ht, hi⟩ := Library.bind_ok_inv hi
            simp only [Std.uncurry_apply_pair] at hi
            obtain ⟨hn1, hh1⟩ := host_tick_clock_le ht hcur hnow
            obtain ⟨h2, hh2, hi⟩ := Library.bind_ok_inv hi
            iterate 6 obtain ⟨_, -, hi⟩ := Library.bind_ok_inv hi
            obtain ⟨h3, hecho, hi⟩ := Library.bind_ok_inv hi
            cases (Library.ok_pair_inj hi).2
            rw [v4_echo_keeps_now hecho]; exact htickOpt hh1 hn1 hh2
        · obtain ⟨⟨now1, h1⟩, ht, hi⟩ := Library.bind_ok_inv hi
          simp only [Std.uncurry_apply_pair] at hi
          obtain ⟨hn1, hh1⟩ := host_tick_clock_le ht hcur hnow
          split at hi
          · obtain ⟨h2, hs, hi⟩ := Library.bind_ok_inv hi
            cases (Library.ok_pair_inj hi).2; exact host_set_now_clock_le hs hh1 hn1
          · cases (Library.ok_pair_inj hi).2; exact hh1
      · split at hi
        · split at hi
          · obtain ⟨h1, hset, hi⟩ := Library.bind_ok_inv hi
            have h1le := host_settle_owed_clock_le hset hcur hnow
            split at hi
            · cases (Library.ok_pair_inj hi).2; exact h1le
            · obtain ⟨⟨now1, h2⟩, ht, hi⟩ := Library.bind_ok_inv hi
              simp only [Std.uncurry_apply_pair] at hi
              obtain ⟨hn1, hh2⟩ := host_tick_clock_le ht h1le hnow
              obtain ⟨h3, hh3, hi⟩ := Library.bind_ok_inv hi
              obtain ⟨h4, hred, hi⟩ := Library.bind_ok_inv hi
              cases (Library.ok_pair_inj hi).2
              rw [v4_handle_redirect_keeps_now hred]; exact htickOpt hh2 hn1 hh3
          · obtain ⟨⟨now1, h1⟩, ht, hi⟩ := Library.bind_ok_inv hi
            simp only [Std.uncurry_apply_pair] at hi
            obtain ⟨hn1, hh1⟩ := host_tick_clock_le ht hcur hnow
            obtain ⟨h2, hh2, hi⟩ := Library.bind_ok_inv hi
            obtain ⟨h3, hred, hi⟩ := Library.bind_ok_inv hi
            cases (Library.ok_pair_inj hi).2
            rw [v4_handle_redirect_keeps_now hred]; exact htickOpt hh1 hn1 hh2
        · obtain ⟨⟨now1, h1⟩, ht, hi⟩ := Library.bind_ok_inv hi
          simp only [Std.uncurry_apply_pair] at hi
          obtain ⟨hn1, hh1⟩ := host_tick_clock_le ht hcur hnow
          obtain ⟨h2, hh2, hi⟩ := Library.bind_ok_inv hi
          have h2le := htickOpt hh1 hn1 hh2
          split at hi
          · cases (Library.ok_pair_inj hi).2; exact h2le
          · obtain ⟨o1, -, hi⟩ := Library.bind_ok_inv hi
            cases o1 <;> (cases (Library.ok_pair_inj hi).2; exact h2le)

private theorem v6_icmp_keeps_now {R MB : Usize}
    {h h' : StackIpHost R MB} {now : U64} {frags : Bool} {d : Slice U8} {a}
    (hi : fictionet_layer_ip.v6.icmp (ipMem R MB) h now frags d = ok (a, h')) :
    h'.now = h.now := by
  unfold fictionet_layer_ip.v6.icmp at hi
  obtain ⟨r, -, hi⟩ := Library.bind_ok_inv hi
  cases r with
  | Err _ => cases (Library.ok_pair_inj hi).2; rfl
  | Ok pkt =>
    cases htail : pkt.tail with
    | Ipsec _ _ | NoNext _ | Fragment _ =>
      simp only [htail] at hi; cases (Library.ok_pair_inj hi).2; rfl
    | Upper _ _ =>
      simp only [htail] at hi
      obtain ⟨o, -, hi⟩ := Library.bind_ok_inv hi
      cases o with
      | none => cases (Library.ok_pair_inj hi).2; rfl
      | some msg =>
        cases msg with
        | V6EchoRequest _ _ =>
          obtain ⟨b, -, hi⟩ := Library.bind_ok_inv hi
          cases b with
          | true => cases (Library.ok_pair_inj hi).2; rfl
          | false =>
            obtain ⟨h1, hecho, hi⟩ := Library.bind_ok_inv hi
            cases (Library.ok_pair_inj hi).2
            exact v6_echo_keeps_now hecho
        | V6PacketTooBig _ =>
          obtain ⟨b, -, hi⟩ := Library.bind_ok_inv hi
          cases b with
          | false => cases (Library.ok_pair_inj hi).2; rfl
          | true =>
            obtain ⟨_, -, hi⟩ := Library.bind_ok_inv hi
            split at hi
            · cases (Library.ok_pair_inj hi).2; rfl
            · obtain ⟨o1, -, hi⟩ := Library.bind_ok_inv hi
              cases o1 <;> (cases (Library.ok_pair_inj hi).2; rfl)
        | _ =>
          obtain ⟨b, -, hi⟩ := Library.bind_ok_inv hi
          cases b with
          | false => cases (Library.ok_pair_inj hi).2; rfl
          | true =>
            obtain ⟨o1, -, hi⟩ := Library.bind_ok_inv hi
            cases o1 <;> (cases (Library.ok_pair_inj hi).2; rfl)

private theorem v4_fragment_clock_le {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {now bound : U64}
    {link : fictionet_interface_packets.LinkCast} {p : Slice U8} {a}
    (hf : fictionet_layer_ip.v4.fragment (ipMem R MB) ip now link p = ok (a, ip'))
    (hcur : ip.host.now.val ≤ bound.val) (hnow : now.val ≤ bound.val) :
    ip'.host.now.val ≤ bound.val := by
  unfold fictionet_layer_ip.v4.fragment at hf
  obtain ⟨o, -, hf⟩ := Library.bind_ok_inv hf
  cases o with
  | none => cases (Library.ok_pair_inj hf).2; exact hcur
  | some _ =>
    iterate 4 obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
    rcases if_eq_ok_cases hf with hf | hf
    · cases (Library.ok_pair_inj hf).2; exact hcur
    · rcases if_eq_ok_cases hf with hf | hf
      · cases (Library.ok_pair_inj hf).2; exact hcur
      · obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
        rcases if_eq_ok_cases hf with hf | hf
        · cases (Library.ok_pair_inj hf).2; exact hcur
        · obtain ⟨eff, heff, hf⟩ := Library.bind_ok_inv hf
          have heffLe : eff.val ≤ bound.val := by
            rcases if_eq_ok_cases heff with heff | heff <;> (cases Library.ok_inj heff; assumption)
          iterate 4 obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
          obtain ⟨ip1, hexp, hf⟩ := Library.bind_ok_inv hf
          have h1le := ip_expire_key_clock_le hexp hcur heffLe
          obtain ⟨⟨_, _⟩, -, hf⟩ := Library.bind_ok_inv hf
          simp only [Std.uncurry_apply_pair] at hf
          rcases if_eq_ok_cases hf with hf | hf
          · cases (Library.ok_pair_inj hf).2; exact heffLe
          · obtain ⟨⟨b1, _⟩, -, hf⟩ := Library.bind_ok_inv hf
            simp only [Std.uncurry_apply_pair] at hf
            cases b1 with
            | false =>
              obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
              cases (Library.ok_pair_inj hf).2; exact heffLe
            | true =>
              obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
              obtain ⟨⟨b2, _⟩, -, hf⟩ := Library.bind_ok_inv hf
              simp only [Std.uncurry_apply_pair] at hf
              cases b2 with
              | false =>
                obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
                cases (Library.ok_pair_inj hf).2; exact heffLe
              | true =>
                obtain ⟨⟨_, _⟩, -, hf⟩ := Library.bind_ok_inv hf
                simp only [Std.uncurry_apply_pair] at hf
                obtain ⟨b3, -, hf⟩ := Library.bind_ok_inv hf
                cases b3 with
                | true =>
                  obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
                  cases (Library.ok_pair_inj hf).2; exact heffLe
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hf
                  rcases if_eq_ok_cases hf with hf | hf
                  · iterate 2 obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
                    rcases if_eq_ok_cases hf with hf | hf
                    · iterate 2 obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
                      iterate 2 (obtain ⟨⟨_, _⟩, -, hf⟩ := Library.bind_ok_inv hf; simp only [Std.uncurry_apply_pair] at hf)
                      obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
                      obtain ⟨⟨_, _⟩, -, hf⟩ := Library.bind_ok_inv hf
                      simp only [Std.uncurry_apply_pair] at hf
                      iterate 3 obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
                      rcases if_eq_ok_cases hf with hf | hf
                      · rw [v4_reassembled_keeps_now hf]; exact heffLe
                      · cases (Library.ok_pair_inj hf).2; exact heffLe
                    · obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
                      rcases if_eq_ok_cases hf with hf | hf
                      · rw [v4_reassembled_keeps_now hf]; exact heffLe
                      · cases (Library.ok_pair_inj hf).2; exact heffLe
                  · obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
                    rcases if_eq_ok_cases hf with hf | hf
                    · rw [v4_reassembled_keeps_now hf]; exact heffLe
                    · cases (Library.ok_pair_inj hf).2; exact heffLe

private theorem v6_gather_clock_le {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {now bound : U64}
    {cast : fictionet_interface_packets.LinkCast} {p : Slice U8}
    {pkt : fictionet_proto_ip.ipv6.Packet} {at_f : Usize} {a}
    (hg : fictionet_layer_ip.v6.gather (ipMem R MB) ip now cast p pkt at_f = ok (a, ip'))
    (hcur : ip.host.now.val ≤ bound.val) (hnow : now.val ≤ bound.val) :
    ip'.host.now.val ≤ bound.val := by
  unfold fictionet_layer_ip.v6.gather at hg
  obtain ⟨o, -, hg⟩ := Library.bind_ok_inv hg
  cases o with
  | none => cases (Library.ok_pair_inj hg).2; exact hcur
  | some _ =>
    iterate 5 obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
    rcases if_eq_ok_cases hg with hg | hg
    · cases (Library.ok_pair_inj hg).2; exact hcur
    · rcases if_eq_ok_cases hg with hg | hg
      · cases (Library.ok_pair_inj hg).2; exact hcur
      · rcases if_eq_ok_cases hg with hg | hg
        · cases (Library.ok_pair_inj hg).2; exact hcur
        · obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
          rcases if_eq_ok_cases hg with hg | hg
          · cases (Library.ok_pair_inj hg).2; exact hcur
          · obtain ⟨eff, heff, hg⟩ := Library.bind_ok_inv hg
            have heffLe : eff.val ≤ bound.val := by
              rcases if_eq_ok_cases heff with heff | heff <;> (cases Library.ok_inj heff; assumption)
            obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
            obtain ⟨ip1, hexp, hg⟩ := Library.bind_ok_inv hg
            have h1le := ip_expire_key_clock_le hexp hcur heffLe
            obtain ⟨⟨_, _⟩, -, hg⟩ := Library.bind_ok_inv hg
            simp only [Std.uncurry_apply_pair] at hg
            rcases if_eq_ok_cases hg with hg | hg
            · cases (Library.ok_pair_inj hg).2; exact heffLe
            · obtain ⟨⟨_, _⟩, -, hg⟩ := Library.bind_ok_inv hg
              simp only [Std.uncurry_apply_pair] at hg
              obtain ⟨b1, -, hg⟩ := Library.bind_ok_inv hg
              cases b1 with
              | true =>
                obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
                cases (Library.ok_pair_inj hg).2; exact heffLe
              | false =>
                obtain ⟨⟨b2, _⟩, -, hg⟩ := Library.bind_ok_inv hg
                simp only [Std.uncurry_apply_pair] at hg
                cases b2 with
                | false =>
                  obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
                  cases (Library.ok_pair_inj hg).2; exact heffLe
                | true =>
                  obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
                  obtain ⟨⟨b3, _⟩, -, hg⟩ := Library.bind_ok_inv hg
                  simp only [Std.uncurry_apply_pair] at hg
                  cases b3 with
                  | false =>
                    obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
                    cases (Library.ok_pair_inj hg).2; exact heffLe
                  | true =>
                    simp only [↓reduceIte] at hg
                    rcases if_eq_ok_cases hg with hg | hg
                    · iterate 2 obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
                      rcases if_eq_ok_cases hg with hg | hg
                      · iterate 2 obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
                        iterate 3 (obtain ⟨⟨_, _⟩, -, hg⟩ := Library.bind_ok_inv hg; simp only [Std.uncurry_apply_pair] at hg)
                        iterate 3 obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
                        rcases if_eq_ok_cases hg with hg | hg
                        · rw [v6_reassembled_keeps_now hg]; exact heffLe
                        · cases (Library.ok_pair_inj hg).2; exact heffLe
                      · obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
                        rcases if_eq_ok_cases hg with hg | hg
                        · rw [v6_reassembled_keeps_now hg]; exact heffLe
                        · cases (Library.ok_pair_inj hg).2; exact heffLe
                    · obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
                      rcases if_eq_ok_cases hg with hg | hg
                      · rw [v6_reassembled_keeps_now hg]; exact heffLe
                      · cases (Library.ok_pair_inj hg).2; exact heffLe

theorem ip_arrive_clock_le {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {now bound : U64}
    {below : fictionet_interface_packets.ToIp (Slice U8)} {a}
    (ha : (StackDriven.Prepare.ipTakes R MB).arrive ip now below = ok (a, ip'))
    (hcur : ip.host.now.val ≤ bound.val) (hnow : now.val ≤ bound.val) :
    ip'.host.now.val ≤ bound.val := by
  dsimp only [StackDriven.Prepare.ipTakes] at ha
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive at ha
  obtain ⟨now1, hct, ha⟩ := Library.bind_ok_inv ha
  have h1le : now1.val ≤ bound.val := (call_time_val_le hct).trans hnow
  cases below with
  | Packet ii =>
    cases ii with
    | Ipv4 _ _ =>
      obtain ⟨h1, hh1, ha⟩ := Library.bind_ok_inv ha
      have h1cur : h1.now.val ≤ bound.val := by
        split at hh1
        · exact host_set_now_clock_le hh1 hcur h1le
        · cases Library.ok_inj hh1; exact hcur
      unfold fictionet_layer_ip.v4.arrive at ha
      obtain ⟨o, -, ha⟩ := Library.bind_ok_inv ha
      cases o with
      | none => cases (Library.ok_pair_inj ha).2; exact h1cur
      | some _ =>
        obtain ⟨_, -, ha⟩ := Library.bind_ok_inv ha
        obtain ⟨b, -, ha⟩ := Library.bind_ok_inv ha
        cases b with
        | true =>
          obtain ⟨⟨_, b1⟩, -, ha⟩ := Library.bind_ok_inv ha
          simp only [Std.uncurry_apply_pair] at ha
          cases b1 with
          | true =>
            obtain ⟨_, -, ha⟩ := Library.bind_ok_inv ha
            cases (Library.ok_pair_inj ha).2; exact h1cur
          | false => cases (Library.ok_pair_inj ha).2; exact h1cur
        | false =>
          obtain ⟨frag, -, ha⟩ := Library.bind_ok_inv ha
          cases frag with
          | true => exact v4_fragment_clock_le ha h1cur h1le
          | false =>
            obtain ⟨⟨_, h1⟩, hdel, ha⟩ := Library.bind_ok_inv ha
            cases (Library.ok_pair_inj ha).2
            unfold fictionet_layer_ip.v4.deliver at hdel
            split at hdel
            · exact v4_icmp_clock_le hdel h1cur h1le
            · iterate 2 obtain ⟨_, -, hdel⟩ := Library.bind_ok_inv hdel
              cases (Library.ok_pair_inj hdel).2; exact h1cur
    | Ipv6 _ _ =>
      obtain ⟨h1, hh1, ha⟩ := Library.bind_ok_inv ha
      have h1cur : h1.now.val ≤ bound.val := by
        split at hh1
        · exact host_set_now_clock_le hh1 hcur h1le
        · cases Library.ok_inj hh1; exact hcur
      obtain ⟨_, -, ha⟩ := Library.bind_ok_inv ha
      unfold fictionet_layer_ip.v6.arrive at ha
      obtain ⟨dec, -, ha⟩ := Library.bind_ok_inv ha
      obtain ⟨o, -, ha⟩ := Library.bind_ok_inv ha
      cases o with
      | none => cases (Library.ok_pair_inj ha).2; exact h1cur
      | some _ =>
        obtain ⟨b, -, ha⟩ := Library.bind_ok_inv ha
        cases b with
        | false => cases (Library.ok_pair_inj ha).2; exact h1cur
        | true =>
          obtain ⟨b1, -, ha⟩ := Library.bind_ok_inv ha
          cases b1 with
          | false => cases (Library.ok_pair_inj ha).2; exact h1cur
          | true =>
            cases dec with
            | Ok pkt =>
              have hdel : ∀ {h2 : StackIpHost R MB} {link d a'},
                  fictionet_layer_ip.v6.deliver (ipMem R MB) h1 now1 pkt link false d = ok (a', h2) →
                  h2.now.val ≤ bound.val := by
                intro h2 link d a' hd
                unfold fictionet_layer_ip.v6.deliver at hd
                cases htail : pkt.tail with
                | Ipsec _ _ | NoNext _ | Fragment _ =>
                  simp only [htail] at hd; cases (Library.ok_pair_inj hd).2; exact h1cur
                | Upper _ _ =>
                  simp only [htail] at hd
                  obtain ⟨_, -, hd⟩ := Library.bind_ok_inv hd
                  rcases if_eq_ok_cases hd with hd | hd
                  · cases (Library.ok_pair_inj hd).2; exact h1cur
                  · rcases if_eq_ok_cases hd with hd | hd
                    · obtain ⟨_, -, hd⟩ := Library.bind_ok_inv hd
                      rcases if_eq_ok_cases hd with hd | hd
                      · obtain ⟨h3, hset, hd⟩ := Library.bind_ok_inv hd
                        have h3le := host_settle_owed_clock_le hset h1cur h1le
                        rcases if_eq_ok_cases hd with hd | hd
                        · cases (Library.ok_pair_inj hd).2; exact h3le
                        · obtain ⟨⟨_, h4⟩, ht, hd⟩ := Library.bind_ok_inv hd
                          simp only [Std.uncurry_apply_pair] at hd
                          rw [v6_icmp_keeps_now hd]
                          exact (host_tick_clock_le ht h3le h1le).2
                      · obtain ⟨⟨_, h3⟩, ht, hd⟩ := Library.bind_ok_inv hd
                        simp only [Std.uncurry_apply_pair] at hd
                        rw [v6_icmp_keeps_now hd]
                        exact (host_tick_clock_le ht h1cur h1le).2
                    · obtain ⟨_, -, hd⟩ := Library.bind_ok_inv hd
                      cases (Library.ok_pair_inj hd).2; exact h1cur
              cases htail : pkt.tail with
              | Upper _ _ | Ipsec _ _ | NoNext _ =>
                simp only [htail] at ha
                obtain ⟨⟨_, h2⟩, hd, ha⟩ := Library.bind_ok_inv ha
                cases (Library.ok_pair_inj ha).2; exact hdel hd
              | Fragment _ =>
                simp only [htail] at ha
                exact v6_gather_clock_le ha h1cur h1le
            | Err _ =>
              obtain ⟨o1, -, ha⟩ := Library.bind_ok_inv ha
              cases o1 with
              | none => cases (Library.ok_pair_inj ha).2; exact h1cur
              | some _ =>
                dsimp only at ha
                rcases if_eq_ok_cases ha with ha | ha
                · obtain ⟨h2, hset, ha⟩ := Library.bind_ok_inv ha
                  have h2le := host_settle_owed_clock_le hset h1cur h1le
                  rcases if_eq_ok_cases ha with ha | ha
                  · cases (Library.ok_pair_inj ha).2; exact h2le
                  · obtain ⟨⟨_, h3⟩, ht, ha⟩ := Library.bind_ok_inv ha
                    simp only [Std.uncurry_apply_pair] at ha
                    obtain ⟨h4, hp, ha⟩ := Library.bind_ok_inv ha
                    cases (Library.ok_pair_inj ha).2
                    rw [v6_parameter_keeps_now hp]
                    exact (host_tick_clock_le ht h2le h1le).2
                · obtain ⟨⟨_, h2⟩, ht, ha⟩ := Library.bind_ok_inv ha
                  simp only [Std.uncurry_apply_pair] at ha
                  obtain ⟨h3, hp, ha⟩ := Library.bind_ok_inv ha
                  cases (Library.ok_pair_inj ha).2
                  rw [v6_parameter_keeps_now hp]
                  exact (host_tick_clock_le ht h1cur h1le).2
    | Failure _ => cases (Library.ok_pair_inj ha).2; exact hcur
  | Address rep =>
    obtain ⟨ip1, ha6, ha⟩ := Library.bind_ok_inv ha
    obtain ⟨ip2, hlp, ha⟩ := Library.bind_ok_inv ha
    cases (Library.ok_pair_inj ha).2
    rw [ip_lower_progress_keeps_now hlp]
    unfold fictionet_layer_ip.Ip.address6 at ha6
    cases rep <;> (
      obtain ⟨⟨_, _, _, _, _, _, _, chg⟩, -, ha6⟩ := Library.bind_ok_inv ha6
      simp only [Std.uncurry_apply_pair] at ha6
      cases chg with
      | true => rw [ip_apply6_keeps_now ha6]; exact hcur
      | false => cases Library.ok_inj ha6; exact hcur)
  | Unreachable _ =>
    obtain ⟨ip1, hunr, ha⟩ := Library.bind_ok_inv ha
    obtain ⟨ip2, hlp, ha⟩ := Library.bind_ok_inv ha
    cases (Library.ok_pair_inj ha).2
    rw [ip_lower_progress_keeps_now hlp]
    unfold fictionet_layer_ip.Ip.unreachable at hunr
    iterate 2 obtain ⟨_, -, hunr⟩ := Library.bind_ok_inv hunr
    split at hunr <;> (cases Library.ok_inj hunr; exact hcur)
  | Parameters _ =>
    obtain ⟨h1, hlp0, ha⟩ := Library.bind_ok_inv ha
    have h1now : h1.now = ip.host.now := by
      unfold fictionet_layer_ip.Host.link_parameters at hlp0
      obtain ⟨_, -, hlp0⟩ := Library.bind_ok_inv hlp0
      split at hlp0
      · iterate 3 obtain ⟨_, -, hlp0⟩ := Library.bind_ok_inv hlp0
        obtain ⟨⟨_, _⟩, -, hlp0⟩ := Library.bind_ok_inv hlp0
        cases Library.ok_inj hlp0; rfl
      · cases Library.ok_inj hlp0; rfl
    obtain ⟨ip1, hrt, ha⟩ := Library.bind_ok_inv ha
    obtain ⟨ip2, hlp, ha⟩ := Library.bind_ok_inv ha
    cases (Library.ok_pair_inj ha).2
    rw [ip_lower_progress_keeps_now hlp]
    unfold fictionet_layer_ip.Ip.router6 at hrt
    split at hrt
    · rw [ip_apply6_keeps_now hrt]; rw [h1now]; exact hcur
    · cases Library.ok_inj hrt; rw [h1now]; exact hcur

end StackGlue.Poll
