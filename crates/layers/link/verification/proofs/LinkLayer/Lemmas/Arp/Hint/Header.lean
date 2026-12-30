import LinkLayer.Effect.HeaderFrame
import LinkLayer.Lemmas.StationSend.DestinationSlot
import LinkLayer.Lemmas.Arp.Hint.Merge

/-! # Link preparation reads back the same answer after warming the hint -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_link LinkLayerState
open LinkEffect LinkStationSend

set_option autoImplicit false

namespace LinkLayerArp

variable {lm : _root_.Link.Calls.LinkMemory}

private theorem header_at_max_slot
    (s : lm.State) (rq : fictionet_interface_packets.Frame U32)
    (len least : Usize) (mac : Std.Array U8 6#usize)
    (decided : Link.decide lm.mem s rq = ok (.Now ⟨len, (mac, core.num.Usize.MAX), least⟩)) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header lm.mem s rq =
      ok (.Now ⟨len, (), least⟩, s) := by
  rw [header_prepared_now lm.mem s rq len least mac core.num.Usize.MAX decided]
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

private theorem fits_ready (s : lm.State) (rq : fictionet_interface_packets.Frame U32)
    (answer : Sending) (run : HeaderRun lm.mem s rq answer) (ready : ∃ hd, answer = .Now hd) :
    ¬ rq.bytes > sendMtu s rq.next_hop := by
  cases run with
  | disabledV6 _ | tooLarge _ _ =>
    obtain ⟨_, impossible⟩ := ready
    cases impossible
  | bare _ fits _ | v4 fits _ _ _ | v6 _ fits _ _ _ => exact fits

private theorem prepare_header_after_decide (s : lm.State) (rq : fictionet_interface_packets.Frame U32)
    (mac : Std.Array U8 6#usize) (slot : Usize)
    (decided : Link.decide lm.mem s rq = ok (.Now ⟨HEADER, (mac, slot), MIN_FRAME⟩)) :
    Link.prepare_header lm.mem s rq =
      if (slot != core.num.Usize.MAX) = true then do
        let prepared ← Link.remember_neighbour lm.mem s slot
        ok (layer.Sending.Now ⟨HEADER, mac, MIN_FRAME⟩, prepared)
      else ok (layer.Sending.Now ⟨HEADER, mac, MIN_FRAME⟩, s) := by
  unfold Link.prepare_header
  rw [decided, Std.bind_ok]
  rfl

/-- A valid Link decision preserves the station's history. The only
possible state change is the coherent IPv4 hint, and a second header call
for the same request returns the same decision and state. -/
private theorem header_from_run_with_destination (s : lm.State) (rq : fictionet_interface_packets.Frame U32)
    (coh : LinkCoherent s) (answer : Sending) (read : HeaderRun lm.mem s rq answer) :
    ∃ prepared : lm.State,
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header lm.mem s rq = ok (answer, prepared) ∧
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header lm.mem prepared rq = ok (answer, prepared) ∧
      prepared = { s with neighbour_hint := prepared.neighbour_hint } ∧ LinkCoherent prepared ∧
      (∀ len least mac, s.medium = .Ethernet →
        Link.prepare_header lm.mem s rq = ok (.Now ⟨len, mac, least⟩, prepared) →
        Link.destination_for_send lm.mem prepared rq.next_hop = ok (some mac, prepared)) := by
  obtain ⟨mac, slot, decision⟩ := decide_of_header lm.mem read
  generalize placedDecision : placed answer mac slot = decided at decision
  cases decision with
  | @answer o run noDest =>
    have same := placed_answer placedDecision
    subst answer
    have decide := decide_of_run lm.mem (DecideRun.answer run noDest)
    cases o with
    | Now header =>
      obtain ⟨len, ⟨⟩, least⟩ := header
      have same := header_at_max_slot s rq len least noMac decide
      refine ⟨s, same, same, rfl, coh, ?_⟩
      intro _ _ _ medium _
      rw [noDest _ rfl] at medium
      cases medium
    | Later =>
      have same := header_without_destination lm.mem s rq .Later run (by intro hd h; cases h)
      refine ⟨s, same, same, rfl, coh, ?_⟩
      intro len least mac _ ready
      have header := (send_to_header_now lm.mem s s rq len least mac ready).2
      rw [same] at header
      cases Library.ok_inj header
    | Never why =>
      have same := header_without_destination lm.mem s rq (.Never why) run (by intro hd h; cases h)
      refine ⟨s, same, same, rfl, coh, ?_⟩
      intro len least mac _ ready
      have header := (send_to_header_now lm.mem s s rq len least mac ready).2
      rw [same] at header
      cases Library.ok_inj header
  | @now mac slot run eth slotted =>
    have same := placed_answer placedDecision
    subst answer
    have decide := decide_of_run lm.mem (DecideRun.now run eth slotted)
    by_cases known : slot = core.num.Usize.MAX
    · subst slot
      have same := header_at_max_slot s rq HEADER MIN_FRAME mac decide
      refine ⟨s, same, same, rfl, coh, ?_⟩
      intro _ _ planned _ ready
      simp only [prepare_header_after_decide s rq mac core.num.Usize.MAX decide, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte] at ready
      cases Library.ok_inj ready
      exact destination_for_send_of_run lm.mem (.kept slotted rfl)
    cases hop : rq.next_hop with
    | V6 a =>
      rw [hop] at slotted
      exact False.elim (known (destination_slot_v6_slot lm.mem slotted))
    | V4 a =>
      have beforeSlot := slotted
      rw [hop] at beforeSlot
      obtain ⟨⟨found, place⟩, foundEq, slotFacts, _⟩ := ok_of_spec
        (destination_slot_v4_spec lm.mem s s.neighbours.to_slice (mem_nb_ref s.neighbours)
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
      let prepared : lm.State := {s with neighbour_hint := hintOf slot row}
      have remember : Link.remember_neighbour lm.mem s slot = ok prepared :=
        (remember_neighbour_effect lm.mem s prepared slot).mpr (.ok (mem_nb_ref s.neighbours) indexed)
      have sendsSome : Link.destination_for_send lm.mem s (.V4 a) = ok (some mac, prepared) :=
        destination_for_send_of_run lm.mem (.remembered beforeSlot known remember)
      have cached : Link.cached_link lm.mem prepared (core.num.U32.from_be_bytes a) prepared.now = ok (some mac) := by
        rw [cached_link_eq]
        have macEq := Option.some.inj rowMac
        simp [prepared, hintOf, rowAddress, show s.now < row.until from live, macEq]
      have afterSlot : Link.destination_slot lm.mem prepared rq.next_hop = ok (some mac, core.num.Usize.MAX) := by
        rw [hop]
        refine destination_slot_v4_cached lm.mem prepared a mac (fun linkLocal => known ?_) cached
        rw [destination_slot_link_local lm.mem s a linkLocal, ok.injEq, Prod.mk.injEq] at beforeSlot
        exact beforeSlot.2.symm
      have afterDestination : Link.destination lm.mem prepared (.V4 a) = ok (some mac) :=
        (destination_effect lm.mem prepared _ _).mpr ⟨_, by rw [← hop]; exact afterSlot⟩
      have within : ¬ rq.bytes > sendMtu prepared rq.next_hop :=
        fits_ready s rq _ run ⟨resolvedHeader, rfl⟩
      have afterRun : HeaderRun lm.mem prepared rq (.Now resolvedHeader) :=
        .v4 within eth hop (.resolved afterDestination)
      have repeated := decide_of_run lm.mem (DecideRun.now afterRun eth afterSlot)
      have willWrite : (slot != core.num.Usize.MAX) = true := by simpa using known
      have native : Link.prepare_header lm.mem s rq = ok (.Now ⟨HEADER, mac, MIN_FRAME⟩, prepared) := by
        simp only [prepare_header_after_decide s rq mac slot decide, willWrite, ↓reduceIte, remember, bind_ok]
      refine ⟨prepared, (send_to_header_now lm.mem s prepared rq HEADER MIN_FRAME mac native).2,
        header_at_max_slot prepared rq HEADER MIN_FRAME mac repeated, rfl,
        destination_for_send_preserves_coherent coh sendsSome, ?_⟩
      intro _ _ planned _ ready
      rw [native] at ready
      cases Library.ok_inj ready
      exact destination_for_send_of_run lm.mem (.kept (by simpa only [hop] using afterSlot) rfl)

theorem header_from_run_stable (s : lm.State) (rq : fictionet_interface_packets.Frame U32)
    (coh : LinkCoherent s) (answer : Sending) (read : HeaderRun lm.mem s rq answer) :
    ∃ prepared : lm.State,
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header lm.mem s rq = ok (answer, prepared) ∧
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header lm.mem prepared rq = ok (answer, prepared) ∧
      prepared = { s with neighbour_hint := prepared.neighbour_hint } ∧ LinkCoherent prepared := by
  obtain ⟨prepared, header, stable, frame, coherent, _⟩ :=
    header_from_run_with_destination s rq coh answer read
  exact ⟨prepared, header, stable, frame, coherent⟩

/-- `header` writes the hint only, and keeps `LinkCoherent`. -/
theorem header_preserves_coherent {s s' : lm.State} {rq : fictionet_interface_packets.Frame U32} {answer : Sending}
    (coh : LinkCoherent s)
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header lm.mem s rq = ok (answer, s')) :
    s' = { s with neighbour_hint := s'.neighbour_hint } ∧ LinkCoherent s' := by
  obtain ⟨_, native, _, _, coherent⟩ := header_from_run_stable s rq coh answer
    ((header_effect lm.mem s rq answer).mp (header_answer_of_ok lm.mem s s' rq answer run))
  obtain rfl := (Library.ok_pair_inj (native.symm.trans run)).2
  exact ⟨header_frame lm.mem run, coherent⟩

/-- The native Ethernet send returns the prepared Link header with its
frame lengths and neighbour writeback. -/
theorem ethernet_send_to_prepared {s prepared : lm.State}
    {rq : fictionet_interface_packets.Frame U32} {mac : Std.Array U8 6#usize}
    (medium : s.medium = .Ethernet)
    (sent : Link.send_to lm.mem s rq = ok (.Now mac, prepared)) :
    Link.prepare_header lm.mem s rq = ok (.Now ⟨HEADER, mac, MIN_FRAME⟩, prepared) := by
  unfold Link.send_to at sent
  obtain ⟨⟨answer, next⟩, ready, sent⟩ := Library.bind_ok_inv sent
  cases answer with
  | Later | Never _ => cases (Library.ok_pair_inj sent).1
  | Now header =>
    obtain ⟨destination, writeback⟩ := Library.ok_pair_inj sent
    have macEq := SendTo.Now.inj destination
    subst mac
    subst next
    obtain ⟨len, mac, least⟩ := header
    have paired := (send_to_header_now lm.mem s _ rq len least mac ready).2
    have ran := (header_effect lm.mem s rq _).mp (header_answer_of_ok lm.mem s _ rq _ paired)
    have lengths : len = HEADER ∧ least = MIN_FRAME := by
      cases ran with
      | bare _ _ ip => rw [medium] at ip; cases ip
      | v4 _ _ _ run => cases run; exact ⟨rfl, rfl⟩
      | v6 _ _ _ _ run => cases run; exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := lengths
    exact ready

/-- Ethernet wrapping reads the destination recorded by the native
header preparation and preserves the prepared Link state. -/
theorem ethernet_header_destination {s prepared : lm.State}
    {rq : fictionet_interface_packets.Frame U32} {len least : Usize} {mac : Std.Array U8 6#usize}
    (coh : LinkCoherent s) (medium : s.medium = .Ethernet)
    (ready : Link.prepare_header lm.mem s rq = ok (.Now ⟨len, mac, least⟩, prepared)) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header lm.mem prepared rq =
      ok (.Now ⟨len, (), least⟩, prepared) ∧
    Link.destination_for_send lm.mem prepared rq.next_hop = ok (some mac, prepared) ∧ prepared.medium = .Ethernet := by
  have header := (send_to_header_now lm.mem s prepared rq len least mac ready).2
  have answer := header_answer_of_ok lm.mem s prepared rq _ header
  obtain ⟨next, first, stable, frame, _, destination⟩ := header_from_run_with_destination s rq coh _
    ((header_effect lm.mem s rq _).mp answer)
  rw [header] at first
  cases Library.ok_inj first
  exact ⟨stable, destination len least mac medium ready,
    (congrArg (fun state : lm.State => state.medium) frame).trans medium⟩

#print axioms ethernet_header_destination
#print axioms ethernet_send_to_prepared

/-- All parts of the station invariant other than coherence of the
hint read the same fields after it is updated. -/
theorem stateInv_with_hint {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (hint : NeighbourHint)
    (coh : LinkCoherent { s with neighbour_hint := hint }) :
    StateInv c { s with neighbour_hint := hint } q := by
  refine { inv with notice_places := inv.notice_places.same rfl, nb_hint_valid := ?_ }
  intro live
  simpa only [nb_slice_val] using coh.hint_valid live

/-- Bare-IP preparation does not consult or record an Ethernet hint. -/
theorem header_bare_state (s : lm.State) (rq : fictionet_interface_packets.Frame U32)
    (medium : s.medium = .Ip) (answer : Sending) (read : HeaderRun lm.mem s rq answer) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header lm.mem s rq = ok (answer, s) := by
  obtain ⟨mac, slot, decision⟩ := decide_of_header lm.mem read
  generalize placedDecision : placed answer mac slot = decided at decision
  cases decision with
  | @answer o run noDest =>
    have same := placed_answer placedDecision
    subst answer
    cases o with
    | Now header =>
      obtain ⟨len, ⟨⟩, least⟩ := header
      exact header_at_max_slot s rq len least noMac (decide_of_run lm.mem (DecideRun.answer run noDest))
    | Later => exact header_without_destination lm.mem s rq .Later run (by intro hd h; cases h)
    | Never why => exact header_without_destination lm.mem s rq (.Never why) run (by intro hd h; cases h)
  | now _ eth _ =>
    rw [medium] at eth
    cases eth

#print axioms header_from_run_stable

end LinkLayerArp
