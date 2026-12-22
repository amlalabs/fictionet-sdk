import StackProofs.Lemmas.Driven.IpMemory
import StackProofs.Top.Glue.PollNativeIpAdmissionBook
import StackProofs.Top.Glue.PollNativeIpAdmissionMade
import StackProofs.Top.Glue.PollNativeIpAdmissionMeaning
import StackProofs.Top.Glue.PollNativeIpAdmissionStack

/-! The first steps of the book: a change that touches no message, one message made, the
clock, the oldest messages dropped because they outgrew their path, and the messages to a
router or neighbor the link cannot reach. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerDropTo
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)
open StackDriven (ipMem_laws)
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {call : IpCallAt R MB} {host after : StackDifftest.StackHost R MB}
  {ip done : StackEffect.StackIp R MB}

/-- The stack's host has one reading. -/
theorem ipAdmissionView_of_reads {view : IpAdmissionView}
    (reads : IpAdmissionReads (ipMem R MB) host view) :
    ipAdmissionView host = view ∧ host.v4_len.val ≤ 4 ∧ host.v6_len.val ≤ 4 := by
  obtain ⟨config, stored, redirect4, ⟨a4, ha4, fits4, v4⟩, ⟨a6, ha6, fits6, v6⟩, ⟨r4, hr4, v4r⟩,
    ⟨r6, hr6, v6r⟩⟩ := reads
  cases Library.ok_inj (show ok host.v4.to_slice = ok a4 from ha4)
  cases Library.ok_inj (show ok host.v6.to_slice = ok a6 from ha6)
  cases Library.ok_inj (show ok host.routes4.to_slice = ok r4 from hr4)
  cases Library.ok_inj (show ok host.routes6.to_slice = ok r6 from hr6)
  obtain ⟨_, _, _, _, _, _, _⟩ := view
  refine ⟨?_, by simpa using fits4, by simpa using fits6⟩
  simp only at config stored redirect4 v4 v6 v4r v6r
  subst config stored redirect4 v4 v6 v4r v6r
  simp only [ipAdmissionView, Array.val_to_slice]

theorem IpOwedBook.At.reads {book : IpOwedBook} (here : book.At host) :
    IpAdmissionReads (ipMem R MB) host (ipAdmissionView host) :=
  ipAdmissionView_reads host here.fits4 here.fits6

/-- The book of a host whose ring and settings did not change. -/
theorem IpOwedBook.At.same {book : IpOwedBook} (here : book.At host)
    (settings : ∀ family, (ipAdmissionView host).SameSettings family (ipAdmissionView after))
    (ring : after.icmp = host.icmp) (fits4 : after.v4_len.val ≤ 4) (fits6 : after.v6_len.val ≤ 4) :
    book.At after where
  fits4 := fits4
  fits6 := fits6
  count := by rw [ring]; exact here.count
  ring := by rw [ring]; exact here.ring
  names := here.names
  order := here.order
  decided := here.decided
  decidedLeft := here.decidedLeft
  current := fun entry listed =>
    ⟨(here.current entry listed).1.trans (settings _), (here.current entry listed).2.trans (settings _)⟩
  currentSent := here.currentSent

/-- The book after some messages left: their numbers and those of the rest are those of all. -/
theorem IpOwedBook.At.leave {book : IpOwedBook} (here : book.At host) {gone : List IpOwedLeft}
    {rest : List IpOwedEntry}
    (split : (gone.map (·.entry.id) ++ rest.map (·.id)).Perm (book.pending.map (·.id)))
    (order : (rest.map (·.id)).Sublist (book.pending.map (·.id)))
    (decidedGone : ∀ one ∈ gone, one.entry.Decided)
    (currentGone : ∀ one ∈ gone, one.how = .sent → one.entry.Current one.reading)
    (decided : ∀ entry ∈ rest, entry.Decided) (current : ∀ entry ∈ rest, entry.Current (ipAdmissionView after))
    (fits4 : after.v4_len.val ≤ 4) (fits6 : after.v6_len.val ≤ 4) (count : after.icmp.count = host.icmp.count)
    (ring : Owes (ipMem R MB) after.icmp (rest.map (·.frame))) :
    IpOwedBook.At ⟨book.births, book.left ++ gone, rest⟩ after where
  fits4 := fits4
  fits6 := fits6
  count := by rw [count]; exact here.count
  ring := ring
  names := by
    rw [List.map_append, List.append_assoc]
    exact (split.append_left _).trans here.names
  order := here.order.sublist order
  decided := decided
  decidedLeft := fun one listed => (List.mem_append.mp listed).elim (here.decidedLeft one) (decidedGone one)
  current := current
  currentSent := fun one listed => (List.mem_append.mp listed).elim (here.currentSent one) (currentGone one)

/-- One step, with the book there, is a run that keeps the book. -/
theorem IpOwedStep.kept {book next : IpOwedBook} {checks : List IpOwedCheck}
    (step : IpOwedStep call host book after next checks) (there : next.At after)
    (time : call.clock after.now) (sent : next.sent = book.sent) :
    ∃ next, IpOwedRun call host book after next checks ∧ next.At after ∧ call.clock after.now ∧ next.sent = book.sent :=
  ⟨next, .one step there.ring, there, time, sent⟩

/-- The clocks of a call hold with each clock also what `call_time` makes of it. -/
def IpClocksCut (clocks : U64 → Prop) : Prop :=
  ∀ now, clocks now → ∀ clock, fictionet_core.layer.call_time now = ok clock → clocks clock

/-- Nothing an owed message is checked against changed but the clock, and neither did the ring. -/
structure IpOwedQuiet (call : IpCallAt R MB) (host after : StackDifftest.StackHost R MB) : Prop where
  stage : IpOwedPause call host after
  ring : after.icmp = host.icmp
  len4 : after.v4_len = host.v4_len
  len6 : after.v6_len = host.v6_len
  settings : ∀ family, (ipAdmissionView host).SameSettings family (ipAdmissionView after)
  moved : after.now = host.now ∨ call.clock after.now
  redirect : redirOf after = redirOf host ∨ redirOf after = none

theorem IpOwedQuiet.kept (quiet : IpOwedQuiet call host after) : IpOwedKept call host after := fun book here time =>
  ⟨book, .one (.quiet quiet.stage quiet.settings quiet.moved quiet.redirect) (by rw [quiet.ring]; exact here.ring), here.same quiet.settings quiet.ring
    (by rw [quiet.len4]; exact here.fits4) (by rw [quiet.len6]; exact here.fits6),
    quiet.moved.elim (fun same => by rw [same]; exact time) id, rfl⟩

/-- A change of the clock, the caches or the limits touches no message. -/
theorem IpOwedQuiet.of_fields (stage : IpOwedPause call host after) (moved : after.now = host.now ∨ call.clock after.now)
    (redirect : redirOf after = redirOf host ∨ redirOf after = none)
    (ring : after.icmp = host.icmp) (v4 : after.v4 = host.v4)
    (len4 : after.v4_len = host.v4_len) (v6 : after.v6 = host.v6) (len6 : after.v6_len = host.v6_len)
    (routes4 : after.routes4 = host.routes4) (count4 : after.routes4_len = host.routes4_len)
    (routes6 : after.routes6 = host.routes6) (count6 : after.routes6_len = host.routes6_len)
    (config : after.config = host.config) : IpOwedQuiet call host after where
  stage := stage
  ring := ring
  len4 := len4
  len6 := len6
  settings := fun family => by
    cases family <;>
      simp only [IpAdmissionView.SameSettings, ipAdmissionView, v4, len4, v6, len6, routes4, count4,
        routes6, count6, config, and_self]
  moved := moved
  redirect := redirect

/-- The whole native run of an operation that concerns no owed message. -/
theorem IpOwedQuiet.whole (op : call.op.Plain) (starts : host = call.before.host) (ends : after = call.after.host)
    (moved : after.now = host.now)
    (redirect : redirOf after = redirOf host) (ring : after.icmp = host.icmp) (v4 : after.v4 = host.v4)
    (len4 : after.v4_len = host.v4_len) (v6 : after.v6 = host.v6) (len6 : after.v6_len = host.v6_len)
    (routes4 : after.routes4 = host.routes4) (count4 : after.routes4_len = host.routes4_len)
    (routes6 : after.routes6 = host.routes6) (count6 : after.routes6_len = host.routes6_len)
    (config : after.config = host.config) : IpOwedQuiet call host after :=
  .of_fields (starts ▸ ends ▸ .whole op) (.inl moved) (.inl redirect) ring v4 len4 v6 len6 routes4 count4 routes6
    count6 config

theorem IpOwedQuiet.tick (cut : IpClocksCut call.clock) {now clock : U64} (time : call.clock now)
    (run : Host.tick (ipMem R MB) host now = ok (clock, after)) : IpOwedQuiet call host after := by
  have stage := IpOwedPause.tick time run
  unfold Host.tick at run
  obtain ⟨_, cutting, run⟩ := Library.bind_ok_inv run
  split at run <;> obtain rfl := (Library.ok_pair_inj run).2
  · exact .of_fields stage (.inr (cut _ time _ cutting)) (.inl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · exact .of_fields stage (.inl rfl) (.inl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem IpOwedQuiet.set_now (cut : IpClocksCut call.clock) {now : U64} (time : call.clock now)
    (run : Host.set_now (ipMem R MB) host now = ok after) : IpOwedQuiet call host after := by
  have stage := IpOwedPause.setNow time run
  unfold Host.set_now at run
  obtain ⟨_, cutting, run⟩ := Library.bind_ok_inv run
  obtain ⟨clock, pick, run⟩ := Library.bind_ok_inv run
  have moved : clock = host.now ∨ call.clock clock := by
    split at pick
    · cases Library.ok_inj pick; exact .inr (cut _ time _ cutting)
    · cases Library.ok_inj pick; exact .inl rfl
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  split at run <;> obtain rfl := Library.ok_inj run <;>
    exact .of_fields stage moved (.inl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- The two ways of a branch. -/
theorem branch_inv {α : Type} {c : Prop} [Decidable c] {yes no answer : Result α}
    (run : (if c then yes else no) = answer) : (c ∧ yes = answer) ∨ (¬ c ∧ no = answer) := by
  split at run
  · exact .inl ⟨by assumption, run⟩
  · exact .inr ⟨by assumption, run⟩

/-- The last state of a call that answers with a host. -/
theorem IpOwedKept.last {α : Type} {start final : StackDifftest.StackHost R MB} {answer other : α}
    {checks : List IpOwedCheck} (run : ok (other, final) = ok (answer, after)) (kept : IpOwedKept call start final checks) :
    IpOwedKept call start after checks := by
  rw [← (Library.ok_pair_inj run).2]; exact kept

/-- The last state of a call that answers with an IP layer. -/
theorem IpOwedKept.lastIp {α : Type} {start : StackDifftest.StackHost R MB} {final : StackEffect.StackIp R MB}
    {answer other : α} {checks : List IpOwedCheck} (run : ok (other, final) = ok (answer, done))
    (kept : IpOwedKept call start final.host checks) : IpOwedKept call start done.host checks := by
  rw [← (Library.ok_pair_inj run).2]; exact kept

/-- What a message that passed the check is: whole, with a source the reading allows and the
next hop the reading gives. The check leaves its octets, its TOS and its family. -/
theorem _root_.IpLayerTop.IpAdmissionView.recheckBoth_decided {view : IpAdmissionView} {clock : U64}
    {frame kept : StackBoundary.Frame} (passes : view.recheckBoth clock frame = some kept) :
    WholeOwed kept ∧ view.admits kept ∧ view.hop clock kept = some kept.nextHop ∧
      kept.bytes = frame.bytes ∧ kept.tos = frame.tos ∧ owedFamily kept = owedFamily frame := by
  unfold IpAdmissionView.recheckBoth at passes
  split at passes
  · rename_i four
    obtain ⟨whole, clean, admitted, hop, gives, rfl⟩ := (view.recheck4_iff clock frame kept).mp passes
    have len : (natBytes 4 hop.val).length = 4 := length_natBytes _ _
    simp only [WholeOwed, IpAdmissionView.admits, IpAdmissionView.hop, owedFamily, len, four,
      ite_true, gives, Option.map_some, and_true]
    exact ⟨⟨whole, clean⟩, admitted⟩
  · rename_i six
    obtain ⟨whole, version, admitted, hop, gives, rfl⟩ := (view.recheck6_iff clock frame kept).mp passes
    have len : ¬ (natBytes 16 hop.val).length = 4 := by rw [length_natBytes]; decide
    simp only [WholeOwed, IpAdmissionView.admits, IpAdmissionView.hop, owedFamily, len, six,
      ite_false, gives, Option.map_some, and_true]
    exact ⟨⟨whole, version⟩, admitted⟩

theorem IpOwedEntry.born_decided {id : Nat} {writer : IpOwedWriter} {view : IpAdmissionView} {clock : U64}
    {frame : StackBoundary.Frame} (passes : view.recheckBoth clock frame = some frame) :
    (IpOwedEntry.born id writer view clock frame).Decided := by
  obtain ⟨whole, source, route, _⟩ := IpAdmissionView.recheckBoth_decided passes
  exact ⟨whole, source, route, rfl, rfl⟩

/-- A writer makes at most one message, and the book has it with a new number. -/
theorem IpAdmissionMade.kept {about : StackBoundary.Frame → Prop} {writing : IpOwedWriting R MB}
    (of : writing.Of call host) (ran : writing.Ran host after)
    (made : IpAdmissionReads (ipMem R MB) host (ipAdmissionView host) →
      IpAdmissionMade (ipMem R MB) (ipAdmissionView host) about host after) : IpOwedKept call host after := by
  intro book here time
  have done := made here.reads
  obtain ⟨same, fits4, fits6⟩ := ipAdmissionView_of_reads done.reads
  have settings : ∀ family, (ipAdmissionView host).SameSettings family (ipAdmissionView after) := fun family => by
    rw [same]; exact .refl family _
  obtain ⟨count, ring⟩ := done.ring here.count _ here.ring
  have current : ∀ entry ∈ book.pending, entry.Current (ipAdmissionView after) := by
    rw [same]; exact here.current
  have time : call.clock after.now := by rw [done.clock]; exact time
  rcases ring with owed | ⟨frame, owed, passes, _⟩
  · exact ⟨book, .one (.quiet (.silent of ran) settings (.inl done.clock) (.inl (congrArg IpAdmissionView.redirect4 same))) owed, ⟨fits4,
      fits6, by rw [count]; exact here.count, owed, here.names, here.order, here.decided, here.decidedLeft, current,
      here.currentSent⟩, time, rfl⟩
  · refine ⟨_, .one (.made frame of ran here.ring owed same passes) (by rw [List.map_append]; exact owed), ⟨fits4, fits6, by rw [count]; exact here.count, ?_, ?_, ?_, ?_,
      here.decidedLeft, ?_, here.currentSent⟩, time, rfl⟩
    · rw [List.map_append]; exact owed
    · rw [List.map_append, ← List.append_assoc, List.range_succ]
      exact here.names.append_right _
    · rw [List.map_append, List.pairwise_append]
      refine ⟨here.order, List.pairwise_singleton _ _, fun old listed new is => ?_⟩
      rw [List.mem_singleton.mp is]
      exact List.mem_range.mp (here.names.subset (List.mem_append_right _ listed))
    · intro entry listed
      rcases List.mem_append.mp listed with old | new
      · exact here.decided entry old
      · rw [List.mem_singleton.mp new]; exact IpOwedEntry.born_decided passes
    · intro entry listed
      rcases List.mem_append.mp listed with old | new
      · exact current entry old
      · rw [List.mem_singleton.mp new, same]; exact ⟨.refl _ _, .refl _ _⟩

/-- The link cannot reach a next hop: the messages to it are gone, the others stay. -/
theorem IpOwedKept.drop_to {hop : fictionet_core.addresses.Address}
    (op : ∃ notice answer, call.op = .arrive (.Unreachable notice) answer ∧ notice.next_hop = hop)
    (place : host = call.before.host)
    {ring : icmp.Icmp (fictionet_stack.IpArena R MB) _ _ _ _ _ _ _ _ _ _}
    (run : icmp.Icmp.drop_to (ipMem R MB) host.icmp hop = ok ring) :
    IpOwedKept call host { host with icmp := ring } := by
  intro book here time
  obtain ⟨left, post⟩ := drop_to_spec (ipMem R MB) ipMem_laws host.icmp _ hop here.ring here.count
  cases Library.ok_inj (post.run.symm.trans run)
  refine (IpOwedStep.unreachable hop op place run).kept (here.leave ?_ (List.filter_sublist.map _) ?_ ?_ ?_ ?_ here.fits4
    here.fits6 post.count_eq ?_) time (book.sent_append fun one listed sent => ?_)
  · have split := (List.filter_append_perm
      (fun entry : IpOwedEntry => decide (entry.frame.nextHop = addrOf hop)) book.pending).map (·.id)
    rw [List.map_append] at split
    rw [List.map_map]
    simp only [decide_not]
    exact split
  · intro one listed
    obtain ⟨entry, there, rfl⟩ := List.mem_map.mp listed
    exact here.decided entry (List.mem_of_mem_filter there)
  · intro one listed sent
    obtain ⟨entry, _, rfl⟩ := List.mem_map.mp listed
    cases sent
  · exact fun entry listed => here.decided entry (List.mem_of_mem_filter listed)
  · exact fun entry listed => here.current entry (List.mem_of_mem_filter listed)
  · have owed := post.owes
    rw [List.filter_map] at owed
    exact owed
  · obtain ⟨entry, _, rfl⟩ := List.mem_map.mp listed
    cases sent

end StackGlue.Poll
