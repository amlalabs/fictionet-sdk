import StackProofs.Top.Glue.PollNativeIpAdmissionKept

/-! The check of all owed messages of one family, at the host whose settings changed: both
decisions of each are taken again from that host, or the message is gone. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)
open StackDriven (ipMem_laws)
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {call : IpCallAt R MB} {host changed after : StackDifftest.StackHost R MB}

/-- The frames of what the check leaves are those the host's reading keeps. -/
theorem IpOwedEntry.recheck_frames (view : IpAdmissionView) (family : reasm.Version) (clock : U64)
    (pending : List IpOwedEntry) :
    (pending.filterMap (IpOwedEntry.recheck view family clock)).map (·.frame) =
      (pending.map (·.frame)).filterMap (view.recheck family clock) := by
  rw [List.map_filterMap, List.filterMap_map]
  refine List.filterMap_congr fun entry _ => ?_
  unfold IpOwedEntry.recheck owedFamily IpAdmissionView.recheck IpAdmissionView.recheckBoth
  by_cases four : entry.frame.nextHop.length = 4 <;> cases family <;>
    simp [four, Function.comp_def, IpOwedEntry.decide]

/-- What the check leaves of one entry. -/
theorem IpOwedEntry.recheck_of {view : IpAdmissionView} {family : reasm.Version} {clock : U64}
    {entry kept : IpOwedEntry} (passes : entry.recheck view family clock = some kept) :
    (owedFamily entry.frame ≠ family ∧ kept = entry) ∨
      (owedFamily entry.frame = family ∧
        ∃ frame, view.recheckBoth clock entry.frame = some frame ∧ kept = entry.decide view clock frame) := by
  unfold IpOwedEntry.recheck at passes
  split at passes
  · obtain ⟨frame, checked, rfl⟩ := Option.map_eq_some_iff.mp passes
    exact .inr ⟨by assumption, frame, checked, rfl⟩
  · exact .inl ⟨by assumption, (Option.some.inj passes).symm⟩

/-- The check splits the numbers between those gone and those kept. -/
theorem IpOwedEntry.recheck_ids (view : IpAdmissionView) (family : reasm.Version) (clock : U64)
    (pending : List IpOwedEntry) :
    ((pending.filter fun entry => (entry.recheck view family clock).isNone).map (·.id) ++
        (pending.filterMap (IpOwedEntry.recheck view family clock)).map (·.id)).Perm (pending.map (·.id)) ∧
      ((pending.filterMap (IpOwedEntry.recheck view family clock)).map (·.id)).Sublist (pending.map (·.id)) := by
  induction pending with
  | nil => exact ⟨.refl _, .refl _⟩
  | cons entry rest ih =>
    rw [List.filterMap_cons, List.filter_cons]
    cases passes : entry.recheck view family clock with
    | none => exact ⟨ih.1.cons _, ih.2.cons _⟩
    | some kept =>
      have same : kept.id = entry.id := by
        rcases IpOwedEntry.recheck_of passes with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, List.map_cons, same]
      exact ⟨List.perm_middle.trans (ih.1.cons _), ih.2.cons_cons _⟩

/-- The check sends nothing. -/
theorem IpOwedBook.recheck_sent (book : IpOwedBook) (view : IpAdmissionView) (family : reasm.Version) (clock : U64) :
    (book.recheck view family clock).sent = book.sent :=
  book.sent_append fun _ listed sent => by
    obtain ⟨entry, _, rfl⟩ := List.mem_map.mp listed
    cases sent

/-- The book after the check. -/
theorem IpOwedBook.At.rechecked {book : IpOwedBook} (here : book.At host) {family : reasm.Version} {clock : U64}
    (settings : ∀ other, other ≠ family → (ipAdmissionView host).SameSettings other (ipAdmissionView after))
    (fits4 : after.v4_len.val ≤ 4) (fits6 : after.v6_len.val ≤ 4)
    (count : after.icmp.count = host.icmp.count)
    (ring : Owes (ipMem R MB) after.icmp
      ((book.pending.map (·.frame)).filterMap ((ipAdmissionView after).recheck family clock))) :
    (book.recheck (ipAdmissionView after) family clock).At after := by
  obtain ⟨split, order⟩ := IpOwedEntry.recheck_ids (ipAdmissionView after) family clock book.pending
  refine here.leave (by rw [List.map_map]; exact split) order ?_ ?_ ?_ ?_ fits4 fits6 count
    (by rw [IpOwedEntry.recheck_frames]; exact ring)
  · intro one listed
    obtain ⟨entry, there, rfl⟩ := List.mem_map.mp listed
    exact here.decided entry (List.mem_of_mem_filter there)
  · intro one listed sent
    obtain ⟨entry, _, rfl⟩ := List.mem_map.mp listed
    cases sent
  · intro kept listed
    obtain ⟨entry, there, passes⟩ := List.mem_filterMap.mp listed
    rcases IpOwedEntry.recheck_of passes with ⟨_, rfl⟩ | ⟨_, frame, checked, rfl⟩
    · exact here.decided _ there
    · obtain ⟨whole, source, route, bytes, tos, _⟩ := IpAdmissionView.recheckBoth_decided checked
      exact ⟨whole, source, route, bytes.trans (here.decided entry there).bytes,
        tos.trans (here.decided entry there).tos⟩
  · intro kept listed
    obtain ⟨entry, there, passes⟩ := List.mem_filterMap.mp listed
    rcases IpOwedEntry.recheck_of passes with ⟨other, rfl⟩ | ⟨_, frame, checked, rfl⟩
    · exact ⟨(here.current _ there).1.trans (settings _ other),
        (here.current _ there).2.trans (settings _ other)⟩
    · exact ⟨.refl _ _, .refl _ _⟩

/-- `Host::revalidate_owed` at a host whose settings of `family` may have changed. -/
theorem IpOwedKept.revalidate {now : U64} {family : reasm.Version}
    (stage : IpOwedRecheck call family host changed after now)
    (moved : call.clock host.now → call.clock changed.now) (same : changed.icmp = host.icmp)
    (settings : ∀ other, other ≠ family → (ipAdmissionView host).SameSettings other (ipAdmissionView changed))
    (fits4 : changed.v4_len.val ≤ 4) (fits6 : changed.v6_len.val ≤ 4)
    (run : Host.revalidate_owed (ipMem R MB) changed now family = ok after) :
    IpOwedKept call host after [.family family] := by
  intro book here now_
  have owed : Owes (ipMem R MB) changed.icmp ((book.pending.map fun entry => (entry, entry.frame)).map Prod.snd) := by
    rw [same, List.map_map]; exact here.ring
  obtain ⟨_, ran, frame, count, _, _, owes, _⟩ := (ipAdmissionView_reads changed fits4 fits6).recheck_run ipMem_laws
    now family _ owed (by rw [same]; exact here.count)
  cases Library.ok_inj (ran.symm.trans run)
  rw [IpAdmissionView.survivors_frames, List.map_map] at owes
  have view : ipAdmissionView after = ipAdmissionView changed := by rw [frame]; rfl
  refine (IpOwedStep.rechecked stage).kept (here.rechecked ?_ ?_ ?_ ?_ ?_) ?_ (book.recheck_sent ..)
  · rw [view]; exact settings
  · rw [frame]; exact fits4
  · rw [frame]; exact fits6
  · rw [count, same]
  · rw [view, show after.now = changed.now by rw [frame]]; exact owes
  · rw [frame]; exact moved now_

/-- The same change when nothing is owed, where the code skips the check. -/
theorem IpOwedKept.revalidate_none {now : U64} {family : reasm.Version}
    (stage : IpOwedRecheck call family host after after now)
    (moved : call.clock host.now → call.clock after.now) (same : after.icmp = host.icmp)
    (none : after.icmp.len = 0#usize)
    (settings : ∀ other, other ≠ family → (ipAdmissionView host).SameSettings other (ipAdmissionView after))
    (fits4 : after.v4_len.val ≤ 4) (fits6 : after.v6_len.val ≤ 4) :
    IpOwedKept call host after [.family family] := by
  intro book here now_
  have empty : book.pending = [] := by
    have len := here.ring.frames_len
    rw [← same, none] at len
    simpa using len
  refine (IpOwedStep.rechecked stage).kept (here.rechecked settings fits4 fits6 (by rw [same]) ?_) (moved now_)
    (book.recheck_sent ..)
  have ring := here.ring
  rw [empty] at ring ⊢
  rw [same]; exact ring

end StackGlue.Poll
