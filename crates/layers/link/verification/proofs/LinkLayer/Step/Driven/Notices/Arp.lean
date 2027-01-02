import LinkLayer.Step.Driven.Notices.Timers
import LinkLayer.Effect.ArpKept
import LinkLayer.Lemmas.PlacesKeeper
import LinkLayer.Lemmas.ReadySteps

/-! # Looking up an IPv4 next hop and asking for it leave no more notices

A lookup counts its notice once its last request went and its answer is late. A lookup that starts has asked
nothing, and a request that goes now is not late. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerNdCore LinkLayerResCap LinkLayerReady LinkEffect

set_option autoImplicit false

namespace LinkDriven

variable {lm : _root_.Link.Calls.LinkMemory}

/-- A row written in the ARP table, whose failure is due only if the old row's was. -/
theorem arp_row_kept {s s' : lm.State} {i : Nat} {old new : Neighbour} (read : s.neighbours.val[i]? = some old)
    (write : s'.neighbours.val = s.neighbours.val.set i new)
    (kept : LinkRecord.Keeps [.neighbours, .neighboursUsed, .neighbourHint, .arpDue] s s')
    (ready : LinkReady s → LinkReady s') (spent : ArpFailureDue new s.now → ArpFailureDue old s.now) : CountKept s s' := by
  refine ⟨fun _ => kept.now, fun counted => counted.carry (ready counted.ready)
    (by rw [kept.nd]; exact counted.next) (by rw [kept.nd]) (by rw [kept.nd])
    (by rw [kept.nd]; exact counted.ownNonzero), fun _ => ?_⟩
  have due := noticesDue_beside (kept.mono (cs₂ := beside)) (by unfold noSource; rw [kept.nd])
  have left : noticesLeft s' = noticesLeft s := by unfold noticesLeft; rw [kept.nd, kept.owed_up_len]
  have tests : testsRunning s' = testsRunning s := by unfold testsRunning; rw [kept.nd]
  have lookups : lookupsSpent s' ≤ lookupsSpent s := by
    classical
    unfold lookupsSpent
    rw [kept.now, write]
    have one := countP_set_slot (fun row => decide (ArpFailureDue row s.now)) s.neighbours.val i old new read
    simp only [decide_eq_true_eq] at one
    split_ifs at one <;> first | omega | exact absurd (spent ‹_›) ‹_›
  omega

/-- The row a lookup writes is spent only when the row it goes on with was. -/
theorem lookupRow_spent {at_ count : Usize} {address : U32} {row : Neighbour} {now : U64}
    (due : ArpFailureDue (lookupRow at_ count (pendingAt at_ count row) address row) now) : ArpFailureDue row now := by
  obtain ⟨-, asked, late⟩ := due
  cases pending : pendingAt at_ count row with
  | false => exact absurd asked (by simp [pending, lookupRow, roundRow, arp_attempts_eq])
  | true =>
    have other : at_ ≠ count := by rintro rfl; simp [pendingAt] at pending
    simp only [lookupRow, startRow, roundRow, pending, ite_true, ite_eq_right other] at asked late
    refine ⟨?_, asked, late⟩
    rw [pendingAt, ite_eq_right other] at pending
    cases kept : row.kept <;> simp [kept] at pending ⊢

theorem fail_due_arp_kept {s s' : lm.State} {now : U64} (clock : now.val ≤ s.now.val)
    (run : Link.fail_due_arp lm.mem s now = ok s') : CountKept s s' := by
  refine .of fun counted => ?_
  obtain ⟨_, _, ran, scan⟩ := fail_due_arp_read s now counted.ready.owed_up_start counted.ready.owed_up_len
  obtain rfl := Library.ok_inj (run.symm.trans ran)
  exact arp_scan_kept scan clock

theorem resolve4_kept {s s' : lm.State} {now : U64} {address : U32} (clock : now.val ≤ s.now.val)
    (run : Link.resolve4 lm.mem s now address = ok s') : CountKept s s' := by
  have ready := (resolve4_ready · run)
  have hdue : ∀ {s1}, Resolve4Due lm.mem s now s1 → CountKept s s1 := fun due => by
    cases due with
    | skip => exact .refl s
    | fail _ r => exact fail_due_arp_kept clock r
  cases (resolve4_effect lm.mem _ _ _ _).mp run with
  | group => exact .refl s
  | failed _ _ due | unaddressed _ _ _ due | held _ _ _ _ _ _ _ due => exact hdue due
  | full _ _ _ _ _ _ _ _ _ ask due =>
    have kept1 := hdue due
    exact kept1.trans (.unread (LinkRecord.Keeps.trans (cs₁ := [.arpDue]) (by frame_same) (ask_at_keeps_parts lm.mem ask)).mono
      fun r => (LinkLayerArp.ask_at_step_kept ask).ready r.unread)
  | taken _ _ _ _ _ _ tail due =>
    have kept1 := hdue due
    cases tail with
    | noCredit => exact kept1
    | write asRef read _ _ forget asMut index _ ask =>
      rw [forget_neighbour_hint_eq, ok.injEq] at forget
      subst forget
      obtain rfl := Library.ok_inj ((mem_nb_ref _).symm.trans asRef)
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ((mem_nb_mut _).symm.trans asMut)
      obtain ⟨_, here⟩ := nb_index_bounds _ _ _ read
      obtain ⟨_, here', write⟩ := nb_index_mut_bounds _ _ _ _ index
      obtain rfl := Option.some.inj (here.symm.trans here')
      have asked := ask_at_keeps_parts lm.mem ask
      exact kept1.trans (arp_row_kept here (by rw [asked.neighbours]; exact write _)
        (LinkRecord.Keeps.trans (cs₁ := [.neighbours, .neighboursUsed, .neighbourHint]) (by frame_same) asked).mono
        (fun r => (LinkLayerArp.ask_at_step_kept ask).ready (r.table (LinkLayerArp.row_written_places index _))) lookupRow_spent)

theorem request_header_kept {s s' : lm.State}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (run : Link.request_header lm.mem s = ok (o, s')) : CountKept s s' := by
  cases (request_header_effect lm.mem _ _ _).mp run with
  | early => exact .refl s
  | scanned _ fail scan =>
    have frame := scan.frame
    exact (fail_due_arp_kept (Nat.le_refl _) fail).trans (.unread (by frame_same [frame]) (·.unread (by rw [frame]; rfl)))

theorem write_request_kept {s s' : lm.State} {out out' : Slice U8}
    (run : Link.write_request lm.mem s out = ok (true, s', out')) : CountKept s s' := by
  have ready := (write_request_ready · run)
  obtain ⟨at_, count, _, _, none, some⟩ := write_request_effect lm.mem run
  by_cases same : at_ = count
  · rw [none same]; exact .refl s
  · obtain ⟨⟨_, _, asMut, row, _, sent, index, write⟩, -, kept⟩ := some same
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ((mem_nb_mut _).symm.trans asMut)
    obtain ⟨_, read, wrote⟩ := nb_index_mut_bounds _ _ _ _ index
    refine arp_row_kept read (by rw [write.1]; exact wrote _) kept.mono ready fun due => ?_
    have late := due.2.2
    rw [LinkLayerArp.spaced_spec, ok.injEq, decide_eq_true_eq] at late
    exact absurd late (by simp)

end LinkDriven
