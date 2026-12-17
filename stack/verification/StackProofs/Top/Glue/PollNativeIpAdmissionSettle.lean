import StackProofs.Top.Glue.PollNativeIpAdmissionKept

/-! The oldest owed messages leave when they outgrew their path: what is left is the rest of
the queue, in its order, and the host's settings are those it had. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- The loop drops IPv6 packets from the head only. -/
theorem front_fitting_loop_drops {Entry : Type} (wireOf : Entry → StackBoundary.Frame)
    {limits : Slice Pmtu6} {link : U32} {now expiry : U64} :
    ∀ (pending : List Entry) (ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {head : _}
      {queue : Ms} {bytes : Mb} {count size start len : Usize},
      Owes mem ring (pending.map wireOf) →
      icmp.Icmp.front_fitting_loop mem ring limits link now expiry =
        ok (head, queue, bytes, count, size, start, len) →
      ∃ lost rest, pending = lost ++ rest ∧ (∀ entry ∈ lost, v6Version (wireOf entry).bytes = 6) ∧
        Owes mem ⟨queue, bytes, count, size, start, len⟩ (rest.map wireOf) ∧ count = ring.count := by
  intro pending
  induction pending with
  | nil =>
    intro ring head queue bytes count size start len owed run
    have empty : ¬ ring.len > 0#usize := by
      have none := owed.frames_len
      simp only [List.map_nil, List.length_nil] at none
      scalar_tac
    rw [icmp.Icmp.front_fitting_loop, ite_eq_right empty] at run
    cases Library.ok_inj run
    exact ⟨[], [], rfl, by simp, owed, rfl⟩
  | cons entry rest ih =>
    intro ring head queue bytes count size start len owed run
    have some : ring.len > 0#usize := by
      have one := owed.frames_len
      simp only [List.map_cons, List.length_cons] at one
      scalar_tac
    rw [icmp.Icmp.front_fitting_loop, ite_eq_left some] at run
    obtain ⟨first, reading, run⟩ := Library.bind_ok_inv run
    obtain ⟨parsed, parse, run⟩ := Library.bind_ok_inv run
    obtain ⟨fits, fitting, run⟩ := Library.bind_ok_inv run
    cases fits with
    | true =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact ⟨[], entry :: rest, rfl, by simp, owed, rfl⟩
    | false =>
      obtain ⟨next, popped, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, post⟩ := pop_spec mem ring (wireOf entry) (rest.map wireOf) owed
      cases Library.ok_inj (post.run.symm.trans popped)
      obtain ⟨lost, left, split, six, owes, same⟩ := ih next post.owes run
      refine ⟨entry :: lost, left, by rw [split]; rfl, ?_, owes, same.trans post.count_eq⟩
      intro gone listed
      rcases List.mem_cons.mp listed with rfl | listed
      · cases parsed with
        | none => cases Library.ok_inj fitting
        | some header =>
          obtain ⟨slice, read, wires⟩ := first_bytes_spec mem ring (wireOf gone) (rest.map wireOf) owed
          cases Library.ok_inj (read.symm.trans reading)
          obtain ⟨_, fixed, meaning⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read
            ⟨fun _ => false, fun _ => false, fun _ => 0⟩ first)
          cases Library.ok_inj (fixed.symm.trans parse)
          rw [← wires]
          exact meaning.2.1
      · exact six gone listed

variable {R MB : Usize} {call : IpCallAt R MB} {host after : StackDifftest.StackHost R MB}

/-- `Host::settle_owed`: the oldest messages that outgrew their path are gone, and the clock
moves when one is. -/
theorem IpOwedKept.settle {now : U64} (place : Settling call host now) (cut : IpClocksCut call.clock) (time : call.clock now)
    (run : Host.settle_owed (StackEffect.Tx.ipMem R MB) host now = ok after) :
    IpOwedKept call host after := by
  unfold Host.settle_owed at run
  obtain ⟨⟨entries, count⟩, counted, run⟩ := Library.bind_ok_inv run
  have amount : count = if host.has_pmtu6 then host.path_mtu_entries.2 else 0#usize := by
    split at counted <;> rename_i is <;> rw [← (Library.ok_pair_inj counted).2] <;> simp [is]
  have kept : entries = host.path_mtu_entries := by
    split at counted
    · exact (Library.ok_pair_inj counted).1.symm
    · exact (Library.ok_pair_inj counted).1.symm
  subst kept
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨_, all, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj all
  obtain ⟨limits, paths, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, later, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj later
  obtain ⟨⟨head, ring⟩, fitted, run⟩ := Library.bind_ok_inv run
  intro book here now_
  have ran := fitted
  unfold icmp.Icmp.front_fitting at fitted
  obtain ⟨⟨_, queue, bytes, total, size, start, len⟩, looped, fitted⟩ := Library.bind_ok_inv fitted
  simp only [Std.uncurry_apply_pair] at fitted
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj fitted)
  obtain ⟨lost, rest, split, six, owed, count⟩ :=
    front_fitting_loop_drops (·.frame) book.pending host.icmp here.ring looped
  have settled := here.leave (after := { host with icmp := ⟨queue, bytes, total, size, start, len⟩ })
    (gone := lost.map (⟨·, .outgrown, host.now, ipAdmissionView host⟩)) (rest := rest)
    (by rw [split, List.map_map, List.map_append]; exact .refl _)
    (by rw [split]; exact (List.sublist_append_right lost rest).map _)
    (fun one listed => by
      obtain ⟨entry, there, rfl⟩ := List.mem_map.mp listed
      exact here.decided entry (by rw [split]; exact List.mem_append_left _ there))
    (fun one listed sent => by
      obtain ⟨entry, _, rfl⟩ := List.mem_map.mp listed
      cases sent)
    (fun entry listed => here.decided entry (by rw [split]; exact List.mem_append_right _ listed))
    (fun entry listed => here.current entry (by rw [split]; exact List.mem_append_right _ listed))
    here.fits4 here.fits6 count owed
  have first := IpOwedStep.outgrown (call := call) (book := book) place (amount ▸ paths) ran lost rest split owed six
  have unsent : (IpOwedBook.mk book.births (book.left ++ lost.map (⟨·, .outgrown, host.now, ipAdmissionView host⟩)) rest).sent =
      book.sent := book.sent_append fun one listed sent => by
    obtain ⟨entry, _, rfl⟩ := List.mem_map.mp listed
    cases sent
  replace run : (if (len != host.icmp.len) = true then do
      let (_, moved) ← Host.tick (StackEffect.Tx.ipMem R MB)
        { host with icmp := ⟨queue, bytes, total, size, start, len⟩ } now
      ok moved
    else ok { host with icmp := ⟨queue, bytes, total, size, start, len⟩ }) = ok after := run
  split at run
  · obtain ⟨⟨_, _⟩, ticked, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    cases Library.ok_inj run
    obtain ⟨next, more, done, time, none⟩ := (IpOwedQuiet.tick cut time ticked).kept _ settled now_
    exact ⟨next, .step first settled.ring more, done, time, none.trans unsent⟩
  · cases Library.ok_inj run
    exact ⟨_, .one first settled.ring, settled, now_, unsent⟩

end StackGlue.Poll
