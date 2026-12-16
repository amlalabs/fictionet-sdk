import StackProofs.Top.Glue.PollNativeConfigureRefused
import StackProofs.Top.Glue.PollNativeIpAdmissionArrive
import StackProofs.Top.Glue.PollNativeIpAdmissionConfigure

/-! `configure` and `set_any_ip`: the settings of both families change, then every owed
message is checked again, IPv4 first. Each message left has both decisions from the settings
of the host on return. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip fictionet_stack IpLayerWire IpLayerHost IpLayerQueue
open StackEffect.Tx (ipMem)
open StackDriven (ipMem_laws)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {clocks : U64 → Prop} {host after : StackDifftest.StackHost R MB}

/-- A check leaves decisions that hold, and the message's family. -/
theorem IpOwedEntry.recheck_decided {view : IpAdmissionView} {family : reasm.Version} {clock : U64}
    {entry kept : IpOwedEntry} (decided : entry.Decided) (passes : entry.recheck view family clock = some kept) :
    kept.Decided ∧ owedFamily kept.frame = owedFamily entry.frame ∧
      (owedFamily entry.frame = family → kept.source = view ∧ kept.route = view) ∧
      (owedFamily entry.frame ≠ family → kept = entry) := by
  rcases IpOwedEntry.recheck_of passes with ⟨other, rfl⟩ | ⟨same, frame, checked, rfl⟩
  · exact ⟨decided, rfl, fun is => (other is).elim, fun _ => rfl⟩
  · obtain ⟨whole, source, route, bytes, tos, is⟩ := IpAdmissionView.recheckBoth_decided checked
    exact ⟨⟨whole, source, route, bytes.trans decided.bytes, tos.trans decided.tos⟩, is, fun _ => ⟨rfl, rfl⟩,
      fun other => (other same).elim⟩

/-- The book after both checks: `first` is the reading at the IPv4 check, `second` at the
IPv6 one, and each has the settings of its family that the host has at the end. -/
theorem IpOwedBook.At.rechecked_both {book : IpOwedBook} (here : book.At host) {first second : IpAdmissionView}
    {clock4 clock6 : U64} (settings4 : first.SameSettings .V4 (ipAdmissionView after))
    (settings6 : second.SameSettings .V6 (ipAdmissionView after)) (fits4 : after.v4_len.val ≤ 4)
    (fits6 : after.v6_len.val ≤ 4) (count : after.icmp.count = host.icmp.count)
    (ring : Owes (ipMem R MB) after.icmp
      (((book.recheck first .V4 clock4).recheck second .V6 clock6).pending.map (·.frame))) :
    ((book.recheck first .V4 clock4).recheck second .V6 clock6).At after := by
  obtain ⟨split4, order4⟩ := IpOwedEntry.recheck_ids first .V4 clock4 book.pending
  obtain ⟨split6, order6⟩ := IpOwedEntry.recheck_ids second .V6 clock6
    (book.pending.filterMap (IpOwedEntry.recheck first .V4 clock4))
  have decided4 : ∀ kept ∈ book.pending.filterMap (IpOwedEntry.recheck first .V4 clock4), kept.Decided ∧
      (owedFamily kept.frame = .V4 → kept.Current (ipAdmissionView after)) := by
    intro kept listed
    obtain ⟨entry, there, passes⟩ := List.mem_filterMap.mp listed
    obtain ⟨decided, is, taken, _⟩ := IpOwedEntry.recheck_decided (here.decided entry there) passes
    refine ⟨decided, fun four => ?_⟩
    obtain ⟨source, route⟩ := taken (is.symm.trans four)
    rw [IpOwedEntry.Current, four, source, route]
    exact ⟨settings4, settings4⟩
  have done := here.leave (after := after)
    (gone := (book.pending.filter fun entry => (entry.recheck first .V4 clock4).isNone).map
        (⟨·, .rejected, clock4, first⟩) ++
      ((book.pending.filterMap (IpOwedEntry.recheck first .V4 clock4)).filter
        fun entry => (entry.recheck second .V6 clock6).isNone).map (⟨·, .rejected, clock6, second⟩))
    (rest := (book.pending.filterMap (IpOwedEntry.recheck first .V4 clock4)).filterMap
      (IpOwedEntry.recheck second .V6 clock6))
    (by
      rw [List.map_append, List.map_map, List.map_map, List.append_assoc]
      exact (split6.append_left _).trans split4)
    (order6.trans order4)
    (by
      intro one listed
      rcases List.mem_append.mp listed with listed | listed
      · obtain ⟨entry, there, rfl⟩ := List.mem_map.mp listed
        exact here.decided entry (List.mem_of_mem_filter there)
      · obtain ⟨entry, there, rfl⟩ := List.mem_map.mp listed
        exact (decided4 entry (List.mem_of_mem_filter there)).1)
    (by
      intro one listed sent
      rcases List.mem_append.mp listed with listed | listed <;>
        (obtain ⟨entry, _, rfl⟩ := List.mem_map.mp listed; cases sent))
    (by
      intro kept listed
      obtain ⟨entry, there, passes⟩ := List.mem_filterMap.mp listed
      exact (IpOwedEntry.recheck_decided (decided4 entry there).1 passes).1)
    (by
      intro kept listed
      obtain ⟨entry, there, passes⟩ := List.mem_filterMap.mp listed
      obtain ⟨_, is, taken, untouched⟩ := IpOwedEntry.recheck_decided (decided4 entry there).1 passes
      cases family : owedFamily entry.frame with
      | V4 => rw [untouched (by rw [family]; decide)]; exact (decided4 entry there).2 family
      | V6 =>
        obtain ⟨source, route⟩ := taken family
        rw [IpOwedEntry.Current, is, family, source, route]
        exact ⟨settings6, settings6⟩)
    fits4 fits6 count ring
  have same : ((book.recheck first .V4 clock4).recheck second .V6 clock6) = ⟨book.births, book.left ++
      ((book.pending.filter fun entry => (entry.recheck first .V4 clock4).isNone).map
        (⟨·, .rejected, clock4, first⟩) ++
      ((book.pending.filterMap (IpOwedEntry.recheck first .V4 clock4)).filter
        fun entry => (entry.recheck second .V6 clock6).isNone).map (⟨·, .rejected, clock6, second⟩)),
      (book.pending.filterMap (IpOwedEntry.recheck first .V4 clock4)).filterMap
        (IpOwedEntry.recheck second .V6 clock6)⟩ := by
    simp only [IpOwedBook.recheck, List.append_assoc]
  rw [same]; exact done

end StackGlue.Poll
