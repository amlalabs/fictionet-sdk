import StackProofs.Top.Glue.PollEgressIpOwesFirst
import StackProofs.Top.Glue.PollIpWantReadback
import StackProofs.Top.Glue.PollNativeOwedHeadCallbacks
import StackProofs.Top.Glue.PollTcpSentIpWrapFields

/-! # Sending the first message IP owes

`emit` writes the first message and `unsent` drops it; either way the rest stays owed. The calls a transport makes
of IP leave the messages alone. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open IpLayerQueue IpLayerTop IpLayerWire FictionetSpec.Ip
open StackEffect (StackIp)
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {rest : List StackBoundary.Frame} {before after : StackIp R MB}

/-- `f` is the first message owed and `left` stay: the first of `rest`, or an IPv6 one when `rest` is empty. -/
def FirstOwed (rest : List StackBoundary.Frame) (f : StackBoundary.Frame) (left : List StackBoundary.Frame) : Prop :=
  rest = f :: left ∨ rest = [] ∧ left = [] ∧ byteAt f.bytes 0 / 16 = 6

/-- The messages with their places, as the callbacks of IP name them. -/
private abbrev placed (frames : List StackBoundary.Frame) := frames.zipIdx.map Prod.swap

private theorem placed_frames (frames : List StackBoundary.Frame) : (placed frames).map Prod.snd = frames := by
  simp [Function.comp_def]

private theorem placed_unique (frames : List StackBoundary.Frame) : ((placed frames).map Prod.fst).Nodup := by
  simp [Function.comp_def, List.nodup_range']

private theorem first_of {more : List StackBoundary.Frame} {n : Nat} {f : StackBoundary.Frame} {left}
    (six : ∀ f ∈ more, byteAt f.bytes 0 / 16 = 6) (selected : placed (rest ++ more) = (n, f) :: left) :
    ∃ left' more', FirstOwed rest f left' ∧ left.map Prod.snd = left' ++ more' ∧
      ∀ f ∈ more', byteAt f.bytes 0 / 16 = 6 := by
  have whole := congrArg (List.map Prod.snd) selected
  rw [placed_frames] at whole
  rcases List.append_eq_cons_iff.mp whole with ⟨rfl, rfl⟩ | ⟨left', rfl, same⟩
  · exact ⟨[], _, .inr ⟨rfl, rfl, six f (List.mem_cons_self ..)⟩, rfl, fun f here => six f (List.mem_cons_of_mem _ here)⟩
  · exact ⟨left', more, .inl rfl, same, six⟩

/-- The front is the first message owed. -/
theorem IpOwesFirst.front {head : layer.Header (fictionet_interface_packets.Frame U32)} (first : IpOwesFirst rest before)
    (front : icmp.Icmp.front (ipMem R MB) before.host.icmp = ok (some head)) :
    ∃ f left, FirstOwed rest f left ∧ head.len.val = f.bytes.length ∧
      head.requested.bytes.val = f.bytes.length ∧ addrOf head.requested.next_hop = f.nextHop := by
  obtain ⟨more, owes, six⟩ := first.owes
  obtain ⟨_, f, left, at_⟩ := native_owed_front_id (placed (rest ++ more)) (by rwa [placed_frames]) (placed_unique _) front
  obtain ⟨left', _, f_, -⟩ := first_of six at_.selected
  exact ⟨f, left', f_, at_.bytes, at_.requestBytes, at_.nextHop⟩

/-- IP with an empty ring owes nothing. -/
theorem IpOwesFirst.empty (first : IpOwesFirst rest before) (none_ : before.host.icmp.len.val = 0) : rest = [] := by
  obtain ⟨_, owes, -⟩ := first.owes
  have := owes.frames_len
  rw [none_, List.length_append] at this
  exact List.length_eq_zero_iff.mp (by omega)

/-- IP that offers nothing owes nothing. -/
theorem IpOwesFirst.nothing (first : IpOwesFirst rest before)
    (front : icmp.Icmp.front (ipMem R MB) before.host.icmp = ok none) : rest = [] := by
  obtain ⟨more, owes, -⟩ := first.owes
  obtain ⟨_, run, -, some_⟩ := front_spec _ _ _ owes
  cases Library.ok_inj (front.symm.trans run)
  cases rest with
  | nil => rfl
  | cons f _ => obtain ⟨_, no, -⟩ := some_ f _ rfl; cases no

/-- `emit` writes the first message, and the others stay owed. -/
theorem IpOwesFirst.emit {head : layer.Header (fictionet_interface_packets.Frame U32)} {now : U64} {room written : Slice U8}
    (first : IpOwesFirst rest before) (front : icmp.Icmp.front (ipMem R MB) before.host.icmp = ok (some head))
    (fits : room.length = head.len.val)
    (ran : (ipTakes R MB).LayerInst.emit before now room = ok (after, written)) :
    ∃ f left, FirstOwed rest f left ∧ wire written.val = f.bytes ∧ IpOwesFirst left after := by
  obtain ⟨more, owes, six⟩ := first.owes
  obtain ⟨_, f, left, at_, owes, _, bytes, clock, same⟩ :=
    native_owed_emit_id (placed (rest ++ more)) (by rwa [placed_frames]) (placed_unique _) front fits ran
  obtain ⟨left', more', f_, eq, six'⟩ := first_of six at_.selected
  refine ⟨f, left', f_, bytes, ⟨more', eq ▸ owes, six'⟩, ?_, ?_, ?_, ?_⟩
  · rw [same]; exact first.gathers
  · rw [same]; exact ⟨first.waits.retry, first.waits.deferred⟩
  · have := first.clock
    rw [clock]; omega
  · rw [same]; exact first.payload

/-- `unsent` drops the first message, and the others stay owed. -/
theorem IpOwesFirst.unsent {head : layer.Header (fictionet_interface_packets.Frame U32)} {now : U64}
    {why : fictionet_interface_datagrams.SendRefusal} (first : IpOwesFirst rest before)
    (front : icmp.Icmp.front (ipMem R MB) before.host.icmp = ok (some head))
    (ran : (ipTakes R MB).LayerInst.unsent before now why = ok after) :
    ∃ f left, FirstOwed rest f left ∧ IpOwesFirst left after := by
  obtain ⟨more, owes, six⟩ := first.owes
  obtain ⟨_, f, left, at_, owes, same⟩ :=
    native_owed_unsent_id (now := now) (why := why) (placed (rest ++ more)) (by rwa [placed_frames]) (placed_unique _) front ran
  obtain ⟨left', more', f_, eq, six'⟩ := first_of six at_.selected
  refine ⟨f, left', f_, ⟨more', eq ▸ owes, six'⟩, ?_, ?_, ?_, ?_⟩ <;> rw [same]
  exacts [first.gathers, ⟨first.waits.retry, first.waits.deferred⟩, first.clock, first.payload]

theorem IpOwesFirst.pathMtuClock {host : StackDifftest.StackHost R MB} {now : U64} (first : IpOwesFirst rest before)
    (ran : Host.path_mtu_clock (ipMem R MB) before.host now = ok host) : IpOwesFirst rest { before with host } := by
  have frame := mtu_clock_preserves_frame ran
  exact ⟨by dsimp only; rw [frame.ring]; exact first.owes, first.gathers, ⟨first.waits.retry, first.waits.deferred⟩, frame.clock first.clock,
    by dsimp only; rw [frame.payload]; exact first.payload⟩

theorem IpOwesFirst.wrap {now : U64} {request : fictionet_interface_datagrams.IpSend U32 Unit} {room written : Slice U8}
    (first : IpOwesFirst rest before) (ran : (ipTakes R MB).LayerInst.wrap before now request room = ok (after, written)) :
    IpOwesFirst rest after := by
  have kept := ip_wrap_fields_preserved ran
  refine ⟨kept.icmp ▸ first.owes, ?_, ⟨kept.retry.trans first.waits.retry, kept.deferred_at.trans first.waits.deferred⟩, ?_,
    kept.payload_max ▸ first.payload⟩
  · unfold GathersSix; rw [kept.reasm]; exact first.gathers
  · have := first.clock
    rw [kept.now_eq, core.cmp.impls.OrdU64.max_val, Machines.callNow_val]; omega

theorem IpOwesFirst.want {now : U64} {request : fictionet_interface_datagrams.IpSend U32 Unit}
    (first : IpOwesFirst rest before) (ran : (ipTakes R MB).LayerInst.want before now request = ok after) :
    IpOwesFirst rest after := by
  obtain ⟨_, _, rfl⟩ := ip_want_wake_fields ran
  exact ⟨first.owes, first.gathers, ⟨first.waits.retry, first.waits.deferred⟩, first.clock, first.payload⟩

end StackGlue.Poll
