import IpLayer.Lemmas.NativeReportRoom
import IpLayer.Lemmas.SettleDrops
import FictionetLayerIp.Groups.v6_timed_out
import IpLayer.Lemmas.Build
import IpLayer.Lemmas.Host.NextHop6Family
import IpLayer.Lemmas.V6.Send.V6SentCarries
import IpLayer.Top.Join.Carries6
import IpLayer.Top.HeaderSizes

/-! # An ended IPv6 reassembly leaves only IPv6 messages owed

`v6::timed_out` (`crates/layers/ip/src/v6.rs`) may discard oversized IPv6 heads and append an ICMPv6 message. It preserves
a prefix of non-IPv6 messages and leaves only IPv6 messages behind it.
This holds of any run that returned, so a caller
needs no more of the host than its queue and that its paths carry something. -/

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

/-- Dropping only IPv6 datagrams at the head preserves the non-IPv6 prefix. -/
theorem OwesThenSix.after_drop {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {more gone left : List StackBoundary.Frame}
    (went : IpLayerFrontFitting.WholeDrops (byteAt ·.bytes 0 / 16 = 6) (frames ++ more) gone left)
    (four : ∀ f ∈ frames, byteAt f.bytes 0 / 16 ≠ 6) (six : ∀ f ∈ more, byteAt f.bytes 0 / 16 = 6) (owes : Owes mem q left) :
    OwesThenSix mem q frames := by
  cases frames with
  | nil => exact ⟨_, owes, fun f here => six f (went.suffix.subset here)⟩
  | cons f tail =>
    cases went with
    | nil => exact ⟨more, owes, six⟩
    | cons here => exact absurd here (four f List.mem_cons_self)

/-- A Time Exceeded that `v6.send` queues, whatever next hop the host has. -/
private theorem v6_send_owes (laws : MemLaws mem) {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {to_ from_ : U128} {code : U8} {data : Array (Slice U8) 3#usize} (known : code.val ≤ 1) (carries : Carries6 mem host)
    (owes : Owes mem host.icmp frames) (small : host.icmp.count.val + host.icmp.count.val ≤ Usize.max)
    (ran : v6.send mem host (to_, from_) (.V6TimeExceeded code) data = ok after) :
    OwesThenSix mem after.icmp frames := by
  obtain ⟨_ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | _⟩⟩⟩⟩ := data
  obtain ⟨room, hop, next⟩ : 48 + d0.length + d1.length + d2.length ≤ Usize.max ∧
      ∃ hop : Option U128, Host.next_hop6 mem host to_ = ok (hop.map fun y => .V6 (core.num.U128.to_be_bytes y)) := by
    unfold v6.send at ran
    dsimp only at ran
    obtain ⟨_, sum₀, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, read0, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj (show ok d0 = ok _ from read0)
    obtain ⟨_, sum₁, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, read1, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj (show ok d1 = ok _ from read1)
    obtain ⟨_, sum₂, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, read2, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj (show ok d2 = ok _ from read2)
    obtain ⟨_, sum₃, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨hop, route, -⟩ := Library.bind_ok_inv ran
    refine ⟨?_, IpLayerHost.next_hop6_family mem route⟩
    rw [v6_header_eq] at sum₀
    have a := IpLayerBuild.usize_add_ok_val sum₀
    have b := IpLayerBuild.usize_add_ok_val sum₁
    have c := IpLayerBuild.usize_add_ok_val sum₂
    have d := IpLayerBuild.usize_add_ok_val sum₃
    scalar_tac
  obtain ⟨path, limit, least⟩ := carries host.now to_
  obtain ⟨_, owe, sent⟩ := IpLayerV6.v6_send_spec_3 mem host.config hop host frames laws rfl owes small to_ from_ next
    (.V6TimeExceeded code) _ d0 d1 d2 room limit least ⟨known, rfl⟩ nofun
  cases Library.ok_inj (ran.symm.trans sent.send_ok)
  refine ⟨_, sent.owes, fun f here => ?_⟩
  obtain ⟨m, is_, there⟩ := List.mem_flatMap.mp here
  obtain rfl := Option.mem_toList.mp is_
  exact ((sent.outcome : IpLayerV6.V6SentMessage ..).goes least f there).1.version

/-- Every host that `run` returns owes `frames` and then only IPv6 packets. -/
private def Leaves (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (frames : List StackBoundary.Frame)
    (run : Result (Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)) : Prop :=
  ∀ after, run = ok after → OwesThenSix mem after.icmp frames

private theorem Leaves.returned {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (owes : OwesThenSix mem host.icmp frames) :
    Leaves mem frames (ok host) := fun _ ran => Result.ok_injective ran ▸ owes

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

private theorem Leaves.room {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {now : U64} {next : Bool × Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Result (Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)}
    (carries : Carries6 mem host) (owes : OwesThenSix mem host.icmp frames)
    (four : ∀ f ∈ frames, byteAt f.bytes 0 / 16 ≠ 6) (payload : host.payload_max.2.val ≤ 65535)
    (small : host.icmp.count.val + host.icmp.count.val ≤ Usize.max)
    (each : ∀ room settled, Carries6 mem settled → OwesThenSix mem settled.icmp frames →
      settled.icmp.count.val + settled.icmp.count.val ≤ Usize.max → Leaves mem frames (next (room, settled))) :
    Leaves mem frames (Std.bind (Host.room_for_error mem host now) next) := by
  intro after ran
  obtain ⟨⟨room, settled⟩, checked, ran⟩ := Library.bind_ok_inv ran
  have carries : Carries6 mem settled :=
    carries.kept ((congrArg sizes6 (IpLayerMoves.room_for_error_frame checked).1).trans rfl)
  unfold Host.room_for_error at checked
  obtain ⟨host', settledRun, checked⟩ := Library.bind_ok_inv checked
  cases (Library.ok_pair_inj checked).2
  split at settledRun
  · obtain ⟨more, oldOwes, six⟩ := owes
    obtain ⟨gone, left, went, newOwes, count⟩ :=
      IpLayerFrontFitting.settle_owed_drops_six payload oldOwes settledRun
    exact each room settled carries (.after_drop went four six newOwes) (count.symm ▸ small) after ran
  · cases Library.ok_inj settledRun
    exact each room host carries owes small after ran

private theorem v6_send_owes_first (laws : MemLaws mem) {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {to_ from_ : U128} {code : U8} {data : Array (Slice U8) 3#usize} (known : code.val ≤ 1) (carries : Carries6 mem host)
    (owes : OwesThenSix mem host.icmp frames) (small : host.icmp.count.val + host.icmp.count.val ≤ Usize.max)
    (ran : v6.send mem host (to_, from_) (.V6TimeExceeded code) data = ok after) :
    OwesThenSix mem after.icmp frames := by
  obtain ⟨more, oldOwes, six⟩ := owes
  obtain ⟨added, newOwes, addedSix⟩ := v6_send_owes laws known carries oldOwes small ran
  exact ⟨more ++ added, by rwa [← List.append_assoc],
    fun f here => (List.mem_append.mp here).elim (six f) (addedSix f)⟩

local macro "each_leaves" step:tacticSeq "closing" done:term : tactic =>
  `(tactic| repeat' first
    | with_reducible exact .returned (by assumption)
    | with_reducible exact $done
    | ($step)
    | with_reducible apply Leaves.branch
    | (with_reducible apply Leaves.pair; intro _ _)
    | split)

theorem v6_report_owes (laws : MemLaws mem) {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    {cast : fictionet_interface_packets.LinkCast} {invoking : Array (Slice U8) 3#usize}
    (carries : Carries6 mem host) (owes : OwesThenSix mem host.icmp frames) (four : ∀ f ∈ frames, byteAt f.bytes 0 / 16 ≠ 6)
    (payload : host.payload_max.2.val ≤ 65535) (small : host.icmp.count.val + host.icmp.count.val ≤ Usize.max)
    (ran : v6.report mem host now cast invoking ⟨.V6TimeExceeded 1#u8, false⟩ = ok after) : OwesThenSix mem after.icmp frames := by
  suffices all : Leaves mem frames (v6.report mem host now cast invoking ⟨.V6TimeExceeded 1#u8, false⟩) from all _ ran
  clear ran
  unfold v6.report
  dsimp only
  each_leaves
    (first
     | (with_reducible apply Leaves.room carries owes four payload small
        intro _ _ carries _ _
        simp only [Std.uncurry_apply_pair])
     | (with_reducible apply Leaves.step; intro _))
    closing (.of fun _ => v6_send_owes_first laws (by decide) (carries.kept rfl) (by assumption) (by assumption))

/-- **An ended IPv6 reassembly.** -/
theorem v6_timed_out_owes (laws : MemLaws mem) {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {gathered : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {at_ : Usize} {now : U64}
    (carries : Carries6 mem host) (owes : OwesThenSix mem host.icmp frames) (four : ∀ f ∈ frames, byteAt f.bytes 0 / 16 ≠ 6)
    (payload : host.payload_max.2.val ≤ 65535)
    (ran : v6.timed_out mem host gathered at_ now = ok after) : OwesThenSix mem after.icmp frames := by
  obtain ⟨_, held, _⟩ := id owes
  suffices all : Leaves mem frames (v6.timed_out mem host gathered at_ now) from all _ ran
  clear ran
  unfold v6.timed_out
  dsimp only
  each_leaves (with_reducible apply Leaves.step; intro _) closing (.of fun _ => v6_report_owes laws carries owes four payload
      held.count_twice)

#print axioms v6_timed_out_owes

end IpLayerTop
