import FictionetLayerIp.Groups.v6_timed_out
import IpLayer.Lemmas.Build
import IpLayer.Lemmas.Queue.SlotPush
import IpLayer.Lemmas.WireMut
import Ipv6Write

/-! # An ended IPv6 reassembly leaves only IPv6 messages owed

`v6::timed_out` (`crates/layers/ip/src/v6.rs`) may put one ICMPv6 message behind the messages the host
owes, and leaves those before it as they were. This holds of any run that returned, so a caller
needs no more of the host than its queue. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerQueue
open FictionetSpec.Ip

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The queue `after` owes `frames` and then only packets of IP version 6. -/
def OwesThenSix (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (after : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (frames : List StackBoundary.Frame) : Prop :=
  ∃ more, Owes mem after (frames ++ more) ∧ ∀ f ∈ more, byteAt f.bytes 0 / 16 = 6

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {frames : List StackBoundary.Frame}

theorem OwesThenSix.same {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (owes : Owes mem q frames) :
    OwesThenSix mem q frames :=
  ⟨[], by rwa [List.append_nil], fun _ no => nomatch no⟩

/-- A header written starts with version 6. -/
private theorem written_six {out after : Slice U8} {header : fictionet_proto_ip.ipv6.Outgoing}
    (ran : fictionet_proto_ip.ipv6.write out header = ok (true, after)) :
    40 ≤ after.length ∧ byteAt (wire after.val) 0 / 16 = 6 := by
  by_cases fits : 40 ≤ out.length ∧ out.length - 40 ≤ 65535 ∧ header.flow_label.val < 2 ^ 20
  · obtain ⟨_, run, _, length, whole⟩ := ok_of_spec (Ipv6Write.ipv6_write_ok out header fits.1 fits.2.1 fits.2.2)
    cases Result.ok_injective (ran.symm.trans run)
    dsimp only at length whole
    refine ⟨length ▸ fits.1, ?_⟩
    have class_ : header.traffic_class.val < 256 := by scalar_tac
    have flow := fits.2.2
    simp [whole, Wire.beBytes, Wire.byte_val, byteAt, wire]
    omega
  · obtain ⟨_, run, no⟩ := ok_of_spec (Ipv6Write.ipv6_write_false out header fits)
    cases Result.ok_injective (ran.symm.trans run)
    cases no

/-- What `Icmp::slot` lends: nothing, or a place whose write-back leaves the queue as it was
until it is pushed. -/
private theorem slot_lent (laws : MemLaws mem) {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (owes : Owes mem q frames)
    (small : q.count.val + q.count.val ≤ Usize.max) {place back} (ran : icmp.Icmp.slot mem q = ok (place, back)) :
    (place = none ∧ back none = q) ∨ ∃ lent, place = some lent ∧ SlotPushPost mem q frames lent back := by
  rcases Nat.lt_or_ge q.len.val q.count.val with room | full
  · obtain ⟨lent, _, post⟩ := slot_push mem laws q frames owes small room
    cases Result.ok_injective (ran.symm.trans post.run)
    exact .inr ⟨lent, rfl, post⟩
  · obtain ⟨_, run, same⟩ := slot_full mem q frames owes small (Nat.le_antisymm owes.len_le full)
    cases Result.ok_injective (ran.symm.trans run)
    exact .inl ⟨rfl, same none⟩

/-- The message pushed after its header was written is an IPv6 packet. -/
private theorem push_six {q after : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {lent part out written : Slice U8} {back rest}
    {length : Usize} {header : fictionet_proto_ip.ipv6.Outgoing} {hop : fictionet_core.addresses.Address}
    (post : SlotPushPost mem q frames lent back) (some_ : 0 < length.val) (short : ¬ length > lent.len)
    (cut : SliceToMut lent length.val part rest) (write : fictionet_proto_ip.ipv6.write out header = ok (true, written))
    (push : icmp.Icmp.push mem (back (some (rest written))) length hop = ok after) : OwesThenSix mem after frames := by
  have whole : (rest written).length = q.size.val := by
    rw [← post.slot_length, Slice.length, cut.back_eq, List.length_setSlice!]
  obtain ⟨_, pushed⟩ := (post.write_back _ whole).push length hop (by rw [← post.slot_length]; scalar_tac)
  cases Result.ok_injective (push.symm.trans pushed.run)
  refine ⟨_, pushed.owes, fun f here => ?_⟩
  rw [List.mem_singleton.mp here]
  obtain ⟨long, six⟩ := written_six write
  have fits : 0 < lent.val.length := by scalar_tac
  have front : ((lent.val.setSlice! 0 written.val).take length.val)[0]? = written.val[0]? := by
    simp only [List.setSlice!, Slice.length] at long ⊢
    grind
  simpa only [byteAt, wire, List.getElem?_map, cut.back_eq, front] using six

local macro "pop" h:ident : tactic =>
  `(tactic| (obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h; try simp only [Std.uncurry_apply_pair] at $h:ident))

theorem v6_send_owes (laws : MemLaws mem) {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {ends : U128 × U128} {message : fictionet_proto_ip.icmp.Message} {data : Array (Slice U8) 3#usize} {room : Usize}
    (owes : Owes mem host.icmp frames) (small : host.icmp.count.val + host.icmp.count.val ≤ Usize.max)
    (ran : v6.send mem host ends message data room = ok after) : OwesThenSix mem after.icmp frames := by
  unfold v6.send at ran
  dsimp only at ran
  pop ran
  split at ran
  · cases Result.ok_injective ran; exact .same owes
  pop ran; pop ran
  split at ran
  · cases Result.ok_injective ran; exact .same owes
  pop ran; pop ran; pop ran
  split at ran
  · cases Result.ok_injective ran; exact .same owes
  obtain ⟨_, sum₀, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, sum₁, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, sum₂, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨length, sum₃, ran⟩ := Library.bind_ok_inv ran
  have some_ : 0 < length.val := by
    have a := IpLayerBuild.usize_add_ok_val sum₀
    have b := IpLayerBuild.usize_add_ok_val sum₁
    have c := IpLayerBuild.usize_add_ok_val sum₂
    have d := IpLayerBuild.usize_add_ok_val sum₃
    have eight : (8#usize : Usize).val = 8 := rfl
    omega
  pop ran
  split at ran
  · cases Result.ok_injective ran; exact .same owes
  obtain ⟨⟨place, back⟩, slot, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  rcases slot_lent laws owes small slot with ⟨rfl, same⟩ | ⟨lent, rfl, post⟩
  · cases Result.ok_injective ran; exact .same (same ▸ owes)
  dsimp only at ran
  split at ran
  · cases Result.ok_injective ran; exact .same (post.write_back _ post.slot_length).owes
  rename_i short
  obtain ⟨_, rest, window, cut⟩ := slice_to_mut_ok lent { «end» := length } (by scalar_tac)
  rw [window, bind_ok] at ran
  simp only [Std.uncurry_apply_pair] at ran
  have whole (s : Slice U8) : (rest s).length = host.icmp.size.val := by
    rw [← post.slot_length, Slice.length, cut.back_eq, List.length_setSlice!]
  have kept (s : Slice U8) : OwesThenSix mem (back (some (rest s))) frames := .same (post.write_back _ (whole s)).owes
  iterate 11 pop ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  split at ran
  · split at ran
    · pop ran; pop ran
      obtain ⟨⟨done, written⟩, write, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair] at ran
      split at ran
      · rename_i yes
        subst yes
        obtain ⟨_, push, ran⟩ := Library.bind_ok_inv ran
        cases Result.ok_injective ran
        exact push_six post some_ short cut write push
      · cases Result.ok_injective ran; exact kept _
    · cases Result.ok_injective ran; exact kept _
  · cases Result.ok_injective ran; exact kept _

/-- Every host that `run` returns owes `frames` and then only IPv6 packets. -/
private def Leaves (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (frames : List StackBoundary.Frame)
    (run : Result (Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)) : Prop :=
  ∀ after, run = ok after → OwesThenSix mem after.icmp frames

private theorem Leaves.returned {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (owes : Owes mem host.icmp frames) :
    Leaves mem frames (ok host) := fun _ ran => Result.ok_injective ran ▸ .same owes

private theorem Leaves.step {α : Type} {first : Result α} {next : α → Result (Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)}
    (each : ∀ a, Leaves mem frames (next a)) : Leaves mem frames (Std.bind first next) := fun _ ran =>
  let ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  each _ _ ran

private theorem Leaves.branch {c : Prop} [Decidable c] {a b : Result (Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)}
    (yes : Leaves mem frames a) (no : Leaves mem frames b) : Leaves mem frames (if c then a else b) := by
  split <;> assumption

private theorem Leaves.pair {α β : Type} {x : α × β} {next : α → β → Result (Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)}
    (each : ∀ a b, Leaves mem frames (next a b)) : Leaves mem frames (Std.uncurry next x) := each _ _

private theorem Leaves.of {run : Result (Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)}
    (each : ∀ after, run = ok after → OwesThenSix mem after.icmp frames) : Leaves mem frames run := each

local macro "each_leaves" done:term : tactic =>
  `(tactic| repeat' first
    | with_reducible exact .returned (by assumption)
    | with_reducible exact $done
    | (with_reducible apply Leaves.step; intro _)
    | with_reducible apply Leaves.branch
    | (with_reducible apply Leaves.pair; intro _ _)
    | split)

theorem v6_report_owes (laws : MemLaws mem) {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    {cast : fictionet_interface_packets.LinkCast} {invoking : Array (Slice U8) 3#usize} {report : v6.Report6}
    (owes : Owes mem host.icmp frames) (small : host.icmp.count.val + host.icmp.count.val ≤ Usize.max)
    (ran : v6.report mem host now cast invoking report = ok after) : OwesThenSix mem after.icmp frames := by
  suffices all : Leaves mem frames (v6.report mem host now cast invoking report) from all _ ran
  clear ran
  unfold v6.report
  dsimp only
  each_leaves (.of fun _ => v6_send_owes laws (by assumption) (by assumption))

/-- **An ended IPv6 reassembly.** -/
theorem v6_timed_out_owes (laws : MemLaws mem) {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {gathered : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {at_ : Usize} {now : U64}
    (owes : Owes mem host.icmp frames) (small : host.icmp.count.val + host.icmp.count.val ≤ Usize.max)
    (ran : v6.timed_out mem host gathered at_ now = ok after) : OwesThenSix mem after.icmp frames := by
  suffices all : Leaves mem frames (v6.timed_out mem host gathered at_ now) from all _ ran
  clear ran
  unfold v6.timed_out
  dsimp only
  each_leaves (.of fun _ => v6_report_owes laws owes small)

#print axioms v6_timed_out_owes

end IpLayerTop
