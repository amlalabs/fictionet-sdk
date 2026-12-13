import LinkLayer.Lemmas.Arp.Hint.Learn

/-! # Link preparation reads back the same answer after warming the hint -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_link LinkLayerState
open LinkEffect LinkStationSend

set_option autoImplicit false

namespace LinkLayerArp

private theorem header_at_max_slot
    (s : ArrayLink) (rq : fictionet_interface_packets.Frame U32)
    (len least : Usize) (mac : Std.Array U8 6#usize)
    (decided : Link.decide Mem s rq = ok (.Now ⟨len, (mac, core.num.Usize.MAX), least⟩)) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Mem s rq =
      ok (.Now ⟨len, (), least⟩, s) := by
  rw [header_prepared_now Mem s rq len least mac core.num.Usize.MAX decided]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok]

private theorem placed_answer {a b : Sending}
    {macA macB : Std.Array U8 6#usize} {slotA slotB : Usize}
    (same : placed a macA slotA = placed b macB slotB) : a = b := by
  let answer : Decision → Sending
    | .Now hd => .Now ⟨hd.len, (), hd.least⟩
    | .Later => .Later
    | .Never why => .Never why
  have unchanged (o : Sending) (mac : Std.Array U8 6#usize) (slot : Usize) :
      answer (placed o mac slot) = o := by
    cases o with
    | Now hd => obtain ⟨_, ⟨⟩, _⟩ := hd; rfl
    | Later | Never _ => rfl
  simpa only [unchanged] using congrArg answer same

private theorem fits_ready (s : ArrayLink) (rq : fictionet_interface_packets.Frame U32)
    (answer : Sending) (run : HeaderRun Mem s rq answer) (ready : ∃ hd, answer = .Now hd) :
    ¬ rq.bytes > sendMtu s rq.next_hop := by
  cases run with
  | disabledV6 _ | tooLarge _ _ =>
    obtain ⟨_, impossible⟩ := ready
    cases impossible
  | bare _ fits _ | v4 fits _ _ _ | v6 _ fits _ _ _ => exact fits

/-- A valid Link decision preserves the station's history. The only
possible state change is the coherent IPv4 hint, and a second header call
for the same request returns the same decision and state. -/
theorem header_from_run_stable (s : ArrayLink) (rq : fictionet_interface_packets.Frame U32)
    (coh : LinkCoherent s) (answer : Sending) (read : HeaderRun Mem s rq answer) :
    ∃ prepared : ArrayLink,
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Mem s rq = ok (answer, prepared) ∧
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Mem prepared rq = ok (answer, prepared) ∧
      prepared = { s with neighbour_hint := prepared.neighbour_hint } ∧ LinkCoherent prepared := by
  obtain ⟨mac, slot, decision⟩ := decide_of_header Mem read
  generalize placedDecision : placed answer mac slot = decided at decision
  cases decision with
  | @answer o run noDest =>
    have same := placed_answer placedDecision
    subst answer
    have decide := decide_of_run Mem (DecideRun.answer run noDest)
    cases o with
    | Now header =>
      obtain ⟨len, ⟨⟩, least⟩ := header
      have same := header_at_max_slot s rq len least noMac decide
      exact ⟨s, same, same, rfl, coh⟩
    | Later =>
      have same := header_without_destination Mem s rq .Later run (by intro hd h; cases h)
      exact ⟨s, same, same, rfl, coh⟩
    | Never why =>
      have same := header_without_destination Mem s rq (.Never why) run (by intro hd h; cases h)
      exact ⟨s, same, same, rfl, coh⟩
  | @now mac slot run eth slotted =>
    have same := placed_answer placedDecision
    subst answer
    have decide := decide_of_run Mem (DecideRun.now run eth slotted)
    by_cases known : slot = core.num.Usize.MAX
    · subst slot
      have same := header_at_max_slot s rq HEADER MIN_FRAME mac decide
      exact ⟨s, same, same, rfl, coh⟩
    cases hop : rq.next_hop with
    | V6 a =>
      rw [hop] at slotted
      exact False.elim (known (destination_slot_v6_slot Mem slotted))
    | V4 a =>
      have beforeSlot := slotted
      rw [hop] at beforeSlot
      obtain ⟨⟨found, place⟩, foundEq, slotFacts, _⟩ := ok_of_spec
        (destination_slot_v4_spec Mem s s.neighbours.to_slice (mem_nb_ref s.neighbours)
          s.ipv4_broadcasts.to_slice rfl coh.used_le coh.hint_ok a)
      rw [beforeSlot, ok.injEq, Prod.mk.injEq] at foundEq
      obtain ⟨rfl, rfl⟩ := foundEq
      obtain ⟨small, row, rowAt, rowResolved, rowAddress, live, rowMac⟩ := slotFacts known
      obtain ⟨row', readRow, rowVal⟩ := ok_of_spec
        (Slice.index_usize_spec s.neighbours.to_slice slot (by scalar_tac))
      have rowSame : row' = row := by
        rw [List.getElem?_eq_getElem (by scalar_tac : slot.val < s.neighbours.to_slice.val.length)] at rowAt
        simpa [rowVal] using rowAt
      have indexed : Slice.index_usize s.neighbours.to_slice slot = ok row := by
        simpa only [rowSame] using readRow
      let prepared : ArrayLink := {s with neighbour_hint := hintOf slot row}
      have remember : Link.remember_neighbour Mem s slot = ok prepared :=
        (remember_neighbour_effect Mem s prepared slot).mpr (.ok (mem_nb_ref s.neighbours) indexed)
      have sendsSome : Link.destination_for_send Mem s (.V4 a) = ok (some mac, prepared) :=
        destination_for_send_of_run Mem (.remembered beforeSlot known remember)
      have cached : Link.cached_link Mem prepared (core.num.U32.from_be_bytes a) prepared.now = ok (some mac) := by
        unfold Link.cached_link
        have macEq := Option.some.inj rowMac
        simp [prepared, hintOf, rowAddress, show s.now < row.until from live, macEq]
      have afterSlot : Link.destination_slot Mem prepared rq.next_hop = ok (some mac, core.num.Usize.MAX) := by
        rw [hop]
        unfold Link.destination_slot
        simp only [lift, bind_ok, cached]
      have afterDestination : Link.destination Mem prepared (.V4 a) = ok (some mac) := by
        unfold Link.destination
        rw [← hop, afterSlot, bind_ok]
        rfl
      have within : ¬ rq.bytes > sendMtu prepared rq.next_hop :=
        fits_ready s rq _ run ⟨resolvedHeader, rfl⟩
      have afterRun : HeaderRun Mem prepared rq (.Now resolvedHeader) :=
        .v4 within eth hop (.resolved afterDestination (stale_v4 Mem prepared a))
      have repeated := decide_of_run Mem (DecideRun.now afterRun eth afterSlot)
      refine ⟨prepared, ?_, header_at_max_slot prepared rq HEADER MIN_FRAME mac repeated, rfl,
        destination_for_send_preserves_coherent coh sendsSome⟩
      rw [header_prepared_now Mem s rq HEADER MIN_FRAME mac slot decide]
      have willWrite : (slot != core.num.Usize.MAX) = true := by simpa using known
      simp only [willWrite, ↓reduceIte, remember, bind_ok, resolvedHeader]

/-- All parts of the station invariant other than coherence of the
hint read the same fields after it is updated. -/
theorem stateInv_with_hint {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (hint : NeighbourHint)
    (coh : LinkCoherent { s with neighbour_hint := hint }) :
    StateInv c { s with neighbour_hint := hint } q := by
  refine { inv with nb_hint_valid := ?_ }
  intro live
  simpa only [Array.val_to_slice] using coh.hint_valid live

/-- Bare-IP preparation does not consult or record an Ethernet hint. -/
theorem header_bare_state (s : ArrayLink) (rq : fictionet_interface_packets.Frame U32)
    (medium : s.medium = .Ip) (answer : Sending) (read : HeaderRun Mem s rq answer) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Mem s rq = ok (answer, s) := by
  obtain ⟨mac, slot, decision⟩ := decide_of_header Mem read
  generalize placedDecision : placed answer mac slot = decided at decision
  cases decision with
  | @answer o run noDest =>
    have same := placed_answer placedDecision
    subst answer
    cases o with
    | Now header =>
      obtain ⟨len, ⟨⟩, least⟩ := header
      exact header_at_max_slot s rq len least noMac (decide_of_run Mem (DecideRun.answer run noDest))
    | Later => exact header_without_destination Mem s rq .Later run (by intro hd h; cases h)
    | Never why => exact header_without_destination Mem s rq (.Never why) run (by intro hd h; cases h)
  | now _ eth _ =>
    rw [medium] at eth
    cases eth

#print axioms header_from_run_stable

end LinkLayerArp
