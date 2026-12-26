import LinkLayer.Step.Driven.Notices.Timers
import LinkLayer.Lemmas.ReadySteps

/-! # Looking up an IPv4 next hop and asking for it leave no more notices

A lookup counts its notice once its last request went and its answer is late. A lookup that starts has asked
nothing, and a request that goes now is not late. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerNdCore LinkLayerResCap LinkLayerReady LinkEffect

set_option autoImplicit false

namespace LinkDriven

/-- A row written in the ARP table, whose failure is due only if the old row's was. -/
theorem arp_row_kept {s s' : ArrayLink} {i : Nat} {old new : Neighbour} (read : s.neighbours.val[i]? = some old)
    (write : s'.neighbours.val = s.neighbours.val.set i new)
    (kept : LinkRecord.Keeps [.neighbours, .neighboursUsed, .neighbourHint, .arpDue] s s')
    (ready : LinkReady s → LinkReady s') (spent : ArpFailureDue new s.now → ArpFailureDue old s.now) : CountKept s s' := by
  refine ⟨fun _ => kept.now, fun counted => counted.carry (ready counted.ready)
    (by rw [kept.nd]; exact counted.next) (by rw [kept.nd]) (by rw [kept.nd]) (by rw [kept.nd])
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

theorem destination_for_send_frame {s s' : ArrayLink} {hop : fictionet_core.addresses.Address}
    {o : Option (Std.Array U8 6#usize)} (run : Link.destination_for_send Mem s hop = ok (o, s')) :
    s' = { s with neighbour_hint := s'.neighbour_hint } := by
  cases (destination_for_send_effect Mem _ _ _).mp run with
  | kept => rfl
  | remembered _ _ remember => exact ((remember_neighbour_effect Mem _ _ _).mp remember).frame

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

theorem resolve4_kept {s s' : ArrayLink} {now : U64} {address : U32}
    (run : Link.resolve4 Mem s now address = ok s') : CountKept s s' := by
  have ready := (resolve4_ready · run)
  cases (resolve4_effect Mem _ _ _ _).mp run with
  | group | failed | unaddressed | held => exact .refl s
  | full _ _ _ _ _ _ _ _ _ ask =>
    refine .unread (LinkRecord.Keeps.trans (cs₁ := [.arpDue]) (by frame_same) (ask_at_keeps_parts Mem ask)).mono ready
  | taken _ _ _ _ _ _ tail =>
    cases tail with
    | noCredit => exact .refl s
    | write asRef read _ _ forget asMut index _ ask =>
      rw [forget_neighbour_hint_eq, ok.injEq] at forget
      subst forget
      obtain rfl := Library.ok_inj asRef
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj asMut)
      obtain ⟨_, here⟩ := slice_index_ok_bounds _ _ _ read
      obtain ⟨_, here', write⟩ := slice_index_mut_ok_bounds _ _ _ _ index
      obtain rfl := Option.some.inj (here.symm.trans here')
      have asked := ask_at_keeps_parts Mem ask
      exact arp_row_kept here (by rw [asked.neighbours]; exact write _)
        (LinkRecord.Keeps.trans (cs₁ := [.neighbours, .neighboursUsed, .neighbourHint]) (by frame_same) asked).mono
        ready lookupRow_spent

theorem fail_due_arp_kept {s s' : ArrayLink} {now : U64} (clock : now.val ≤ s.now.val)
    (run : Link.fail_due_arp Mem s now = ok s') : CountKept s s' := by
  refine .of fun counted => ?_
  obtain ⟨_, _, ran, scan⟩ := fail_due_arp_read s now counted.ready.owed_up_start counted.ready.owed_up_len
  obtain rfl := Library.ok_inj (run.symm.trans ran)
  exact arp_scan_kept scan clock

theorem request_header_kept {s s' : ArrayLink}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (run : Link.request_header Mem s = ok (o, s')) : CountKept s s' := by
  cases (request_header_effect Mem _ _ _).mp run with
  | early => exact .refl s
  | scanned _ fail scan =>
    have frame := scan.frame
    exact (fail_due_arp_kept (Nat.le_refl _) fail).trans (.unread (by frame_same [frame]) (·.unread (by rw [frame]; rfl)))

theorem write_request_kept {s s' : ArrayLink} {out out' : Slice U8}
    (run : Link.write_request Mem s out = ok (s', out')) : CountKept s s' := by
  have ready := (write_request_ready · run)
  obtain ⟨at_, count, _, _, none, some⟩ := write_request_effect Mem run
  by_cases same : at_ = count
  · rw [none same]; exact .refl s
  · obtain ⟨⟨_, _, asMut, row, _, sent, index, write⟩, kept⟩ := some same
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj asMut)
    obtain ⟨_, read, wrote⟩ := slice_index_mut_ok_bounds _ _ _ _ index
    refine arp_row_kept read (by rw [write.1]; exact wrote _) kept.mono ready fun due => ?_
    have late := due.2.2
    rw [LinkLayerArp.spaced_spec, ok.injEq, decide_eq_true_eq] at late
    exact absurd late (by simp)

end LinkDriven
