import IpLayer.Top.FrameGone
import IpLayer.Top.Offered
import IpLayer.Top.ReasmKept
import IpLayer.Top.SendKeeps
import StackProofs.Top.Glue.IpClockFrame
import StackProofs.Top.Glue.PollEgressIpOwesFirst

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

private theorem first_of {more left : List StackBoundary.Frame} {f : StackBoundary.Frame}
    (six : ∀ f ∈ more, byteAt f.bytes 0 / 16 = 6) (whole : rest ++ more = f :: left) :
    ∃ left' more', FirstOwed rest f left' ∧ left = left' ++ more' ∧ ∀ f ∈ more', byteAt f.bytes 0 / 16 = 6 := by
  rcases List.append_eq_cons_iff.mp whole with ⟨rfl, rfl⟩ | ⟨left', rfl, same⟩
  · exact ⟨[], _, .inr ⟨rfl, rfl, six f (List.mem_cons_self ..)⟩, rfl, fun f here => six f (List.mem_cons_of_mem _ here)⟩
  · exact ⟨left', more, .inl rfl, same, six⟩

/-- What `prepare` offers is the first message owed. -/
private theorem IpOwesFirst.first {head : layer.Header (fictionet_interface_packets.Frame U32)}
    (first : IpOwesFirst rest before) (offered : Offered (ipMem im) before.host head) :
    ∃ f left more, FirstOwed rest f left ∧ HeaderOf head f ∧ Owes (ipMem im) before.host.icmp (f :: (left ++ more)) ∧
      ∀ f ∈ more, byteAt f.bytes 0 / 16 = 6 := by
  obtain ⟨_, owes, more, rfl, six⟩ := first.owes
  obtain ⟨f, _, whole, asked⟩ := offered.message StackDriven.ipMem_laws first.quiet owes
  obtain ⟨left, more', f_, rfl, six'⟩ := first_of six whole
  exact ⟨f, left, more', f_, asked, whole ▸ owes, six'⟩

theorem IpOwesFirst.offered {head : layer.Header (fictionet_interface_packets.Frame U32)} (first : IpOwesFirst rest before)
    (offered : Offered (ipMem im) before.host head) : ∃ f left, FirstOwed rest f left ∧ HeaderOf head f :=
  have ⟨f, left, _, f_, asked, _⟩ := first.first offered
  ⟨f, left, f_, asked⟩

/-- IP with an empty ring owes nothing. -/
theorem IpOwesFirst.empty (first : IpOwesFirst rest before) (none_ : before.host.icmp.len.val = 0) : rest = [] :=
  have ⟨_, owes, _, same, _⟩ := first.owes
  (List.append_eq_nil_iff.mp (same ▸ owes.nil_iff.mpr none_)).1

/-- `emit` writes the first message, and the others stay owed. -/
theorem IpOwesFirst.emit {head : layer.Header (fictionet_interface_packets.Frame U32)} {now : U64} {room written : Slice U8}
    (first : IpOwesFirst rest before) (offered : Offered (ipMem im) before.host head) (fits : room.length = head.len.val)
    (ran : (ipTakes im).LayerInst.emit before now room = ok (after, written)) :
    ∃ f left, FirstOwed rest f left ∧ wire written.val = f.bytes ∧ IpOwesFirst left after := by
  obtain ⟨f, left, more, f_, asked, owes, six⟩ := first.first offered
  obtain ⟨bytes, quiet, owes⟩ := emit_owes StackDriven.ipMem_laws first.quiet owes ran
  refine ⟨f, left, f_, bytes _ rfl (fits.trans asked.len), quiet, ⟨_, owes, more, rfl, six⟩, ?_, emit_no_wait ran first.waits, ?_⟩
  · unfold GathersSix; rw [emit_reasm ran]; exact first.gathers
  · have := first.clock
    rw [(emit_keeps ran).1]; omega

/-- `unsent` drops the first message with the rest of its datagram, and the others stay owed. -/
theorem IpOwesFirst.unsent {head : layer.Header (fictionet_interface_packets.Frame U32)} {now : U64}
    {why : fictionet_interface_datagrams.SendRefusal} (first : IpOwesFirst rest before)
    (offered : Offered (ipMem im) before.host head) (ran : (ipTakes im).LayerInst.unsent before now why = ok after) :
    ∃ f left, FirstOwed rest f left ∧ IpOwesFirst (left.dropWhile FictionetSpec.Ip.Host.Whole.laterFragment) after := by
  obtain ⟨f, left, more, f_, -, owes, six⟩ := first.first offered
  obtain ⟨quiet, owes⟩ := unsent_owes (now := now) (why := why) first.quiet owes ran
  rw [List.tail_cons, List.dropWhile_append] at owes
  refine ⟨f, left, f_, quiet, ?_, ?_, ?_, ?_⟩
  · split at owes
    · rename_i none_
      rw [List.isEmpty_iff.mp none_]
      exact ⟨_, owes, _, rfl, fun f here => six f ((List.dropWhile_sublist _).subset here)⟩
    · exact ⟨_, owes, _, rfl, six⟩
  all_goals rw [unsent_keeps (now := now) (why := why) ran]
  exacts [first.gathers, first.waits, first.clock]

/-- So does a call that moves the clock. -/
theorem IpOwesFirst.with_host {host : StackDifftest.StackHost im} (first : IpOwesFirst rest before)
    (moved : ClockMoved before.host host) : IpOwesFirst rest { before with host } :=
  ⟨(congrArg _ moved.reports).trans first.quiet, by unfold OwesThenSix; rw [moved.ring]; exact first.owes, first.gathers,
    first.waits, moved.clock first.clock⟩

end StackGlue.Poll
