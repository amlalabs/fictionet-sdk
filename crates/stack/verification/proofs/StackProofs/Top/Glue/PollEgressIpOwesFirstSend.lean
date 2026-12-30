import IpLayer.Lemmas.Queue.Front
import StackProofs.Top.Glue.PollEgressIpOwesFirst
import StackProofs.Top.Glue.PollNativeOwedHeadCallbacks

/-! # Sending the first message IP owes

`emit` writes the first message and `unsent` drops it; either way the rest stays owed. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerQueue IpLayerTop IpLayerWire FictionetSpec.Ip
open StackEffect (StackIp)
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {rest : List StackBoundary.Frame} {before after : StackIp im}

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
    (front : icmp.Icmp.front (ipMem im) before.host.icmp = ok (some head)) :
    ∃ f left, FirstOwed rest f left ∧ head.len.val = f.bytes.length ∧
      head.requested.bytes.val = f.bytes.length ∧ addrOf head.requested.next_hop = f.nextHop := by
  obtain ⟨more, owes, six⟩ := first.owes
  obtain ⟨_, f, left, at_⟩ := native_owed_front_id (placed (rest ++ more)) (by rwa [placed_frames]) (placed_unique _) front
  obtain ⟨left', _, f_, -⟩ := first_of six at_.selected
  exact ⟨f, left', f_, at_.bytes, at_.requestBytes, at_.nextHop⟩

/-- IP with an empty ring owes nothing. -/
theorem IpOwesFirst.empty (first : IpOwesFirst rest before) (none_ : before.host.icmp.len.val = 0) : rest = [] :=
  have ⟨_, owes, _⟩ := first.owes
  (List.append_eq_nil_iff.mp (owes.nil_iff.mpr none_)).1

/-- IP that offers nothing owes nothing. -/
theorem IpOwesFirst.nothing (first : IpOwesFirst rest before)
    (front : icmp.Icmp.front (ipMem im) before.host.icmp = ok none) : rest = [] := by
  obtain ⟨more, owes, -⟩ := first.owes
  obtain ⟨_, run, -, some_⟩ := front_spec _ _ _ owes
  cases Library.ok_inj (front.symm.trans run)
  cases rest with
  | nil => rfl
  | cons f _ => obtain ⟨_, no, -⟩ := some_ f _ rfl; cases no

/-- `emit` writes the first message, and the others stay owed. -/
theorem IpOwesFirst.emit {head : layer.Header (fictionet_interface_packets.Frame U32)} {now : U64} {room written : Slice U8}
    (first : IpOwesFirst rest before) (front : icmp.Icmp.front (ipMem im) before.host.icmp = ok (some head))
    (fits : room.length = head.len.val)
    (ran : (ipTakes im).LayerInst.emit before now room = ok (after, written)) :
    ∃ f left, FirstOwed rest f left ∧ wire written.val = f.bytes ∧ IpOwesFirst left after := by
  obtain ⟨more, owes, six⟩ := first.owes
  obtain ⟨_, f, left, at_, owes, _, bytes, clock, same⟩ :=
    native_owed_emit_id (placed (rest ++ more)) (by rwa [placed_frames]) (placed_unique _) front fits ran
  obtain ⟨left', more', f_, eq, six'⟩ := first_of six at_.selected
  refine ⟨f, left', f_, bytes, ⟨more', eq ▸ owes, six'⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [same]; exact first.gathers
  · rw [same]; exact first.waits
  · have := first.clock
    rw [clock]; omega
  · rw [same]; exact first.payload
  · rw [same]; exact first.carries.kept rfl

/-- `unsent` drops the first message with the rest of its datagram, and the others stay owed. -/
theorem IpOwesFirst.unsent {head : layer.Header (fictionet_interface_packets.Frame U32)} {now : U64}
    {why : fictionet_interface_datagrams.SendRefusal} (first : IpOwesFirst rest before)
    (front : icmp.Icmp.front (ipMem im) before.host.icmp = ok (some head))
    (ran : (ipTakes im).LayerInst.unsent before now why = ok after) :
    ∃ f left, FirstOwed rest f left ∧ IpOwesFirst (left.dropWhile FictionetSpec.Ip.Host.Whole.laterFragment) after := by
  obtain ⟨more, owes, six⟩ := first.owes
  obtain ⟨_, f, left, at_, owes, same⟩ :=
    native_owed_unsent_id (now := now) (why := why) (placed (rest ++ more)) (by rwa [placed_frames]) (placed_unique _) front ran
  obtain ⟨left', more', f_, eq, six'⟩ := first_of six at_.selected
  rw [eq, List.dropWhile_append] at owes
  refine ⟨f, left', f_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · split at owes
    · rename_i none_
      rw [List.isEmpty_iff.mp none_]
      exact ⟨_, owes, fun f here => six' f ((List.dropWhile_sublist _).subset here)⟩
    · exact ⟨_, owes, six'⟩
  all_goals rw [same]
  exacts [first.gathers, first.waits, first.clock, first.payload, first.carries.kept rfl]

/-- So does a call that moves the clock. -/
theorem IpOwesFirst.with_host {host : StackDifftest.StackHost im} (first : IpOwesFirst rest before)
    (frame : NativePrepareHostFrame before.host host) : IpOwesFirst rest { before with host } :=
  ⟨by dsimp only; rw [frame.ring]; exact first.owes, first.gathers, first.waits, frame.clock first.clock,
    by dsimp only; rw [frame.payload]; exact first.payload, first.carries.kept frame.sizes⟩

end StackGlue.Poll
