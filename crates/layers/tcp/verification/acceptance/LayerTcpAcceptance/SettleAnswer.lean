import LayerTcpAcceptance.PlaceWaits
import LayerTcpAcceptance.SettledGone
import TcpLayer.Lemmas.Handshake.Icmp.NoMatch
import TcpLayer.Top.Calls.Settle

/-! # When a settlement answers `true` -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop

set_option autoImplicit false

namespace TcpLayerAcceptance

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s s' : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h xs : List LayerEvSettle}

private theorem slotSome_of_rel {hBase : List LayerEv} (rel : TcpTopRel mem laws config key cookieKey deviceMtu s (project l) hBase)
    {at_ : Usize} {row : conn.Conn Bf Rn}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row)) :
    SlotSome mem s at_ row := by
  obtain ⟨_, _, rows, -, -⟩ := rel.witness
  exact slotSome_of_read laws (rows.count_ok.imp fun _ found => found.1) read

/-- A row whose name has the place `at_` is the row there. -/
private theorem rowOfPlace_eq {at_ : Usize} {row : conn.Conn Bf Rn}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
    {i : Usize} {found : conn.Conn Bf Rn} (slot : SlotSome mem s i found)
    (same : nameRow (slotRecordId i found) = at_.val) : found = row := by
  obtain ⟨_, _, _, seen⟩ := slot
  rw [slotRecordId_row] at same
  obtain rfl := UScalar.eq_of_val_eq same
  exact Option.some.inj (Library.ok_inj (seen.symm.trans read))

/-- The reports not pulled at a place are those of its row. -/
theorem reportWaits_iff {hBase : List LayerEv} (rel : TcpTopRel mem laws config key cookieKey deviceMtu s (project l) hBase)
    {at_ : Usize} {row : conn.Conn Bf Rn}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row)) :
    ReportWaits l at_.val ↔ row.reports.pending = true := by
  have slot := slotSome_of_rel rel read
  have mine {i found} := rowOfPlace_eq (i := i) (found := found) read
  obtain ⟨prs, reports, -, flag, each⟩ := rel.host_queue.pending_reports_match
  rw [flag at_ row slot]
  constructor
  · rintro ⟨_, reports', ⟨nm, report⟩, member, place⟩ none_
    obtain rfl := Option.some.inj (reports.symm.trans reports')
    obtain ⟨i, found, seen, rfl, told⟩ := (each nm report).mp member
    rw [mine seen place, none_] at told; cases told
  · intro some_
    obtain ⟨report, told⟩ := List.exists_mem_of_ne_nil _ some_
    exact ⟨prs, reports, (slotRecordId at_ row, report), (each _ _).mpr ⟨at_, row, slot, rfl, told⟩,
      slotRecordId_row ..⟩

/-- The reset not sent at a place is that of its row, and the ring of `room` places holds the
others. -/
theorem resetStuck_iff {hBase : List LayerEv} (rel : TcpTopRel mem laws config key cookieKey deviceMtu s (project l) hBase)
    {at_ : Usize} {row : conn.Conn Bf Rn} {room : Nat}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row)) :
    ResetStuck room l at_.val ↔ row.reset ≠ .None ∧ room ≤ s.owed_len.val := by
  have slot := slotSome_of_rel rel read
  have mine {i found} := rowOfPlace_eq (i := i) (found := found) read
  obtain ⟨owed, state, count, -, -, forth, back⟩ := rel.host_queue.owed_match
  constructor
  · rintro ⟨_, state', ⟨⟨nm, entry⟩, member, place⟩, full⟩
    obtain rfl := Option.some.inj (state.symm.trans state')
    obtain ⟨i, found, _, _, _, _, _, _, _, seen, rfl, owes, -⟩ := forth nm entry member
    rw [mine seen place] at owes
    exact ⟨by rw [owes]; exact nofun, count ▸ full⟩
  · rintro ⟨owes, full⟩
    cases reset : row.reset with
    | None => exact (owes reset).elim
    | Owed ends seqNo tos hop tsP tsV tsE =>
      obtain ⟨entry, member, -⟩ := back at_ row _ _ _ _ _ _ _ slot reset
      exact ⟨owed, state, ⟨_, member, slotRecordId_row ..⟩, count ▸ full⟩

/-- In every reading of the log, a connection of the place is open exactly when its row is not CLOSED. -/
theorem placeOpen_iff {hBase : List LayerEv} (rel : TcpTopRel mem laws config key cookieKey deviceMtu s (project l) hBase)
    {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey)) {place : Nat} :
    PlaceOpen cs l place ↔ ∃ i row, SlotSome mem s i row ∧ i.val = place ∧ row.state ≠ .Closed := by
  obtain ⟨own, ownReads, rows, -, -⟩ := rel.witness
  have every {nm : Nat} (named : nm ∈ names (toHostLog (project l))) :=
    Uniq.recordAt_every_reading ownReads reads
      (fun nm named => ⟨rows.reopen_no_syn_data nm named, rows.listen_start_clean nm named⟩)
      rel.opened.first (fun nm x logged t la b r op call opens => kept_activeOpen_local rel.kept logged call opens)
      (fun nm named c last => TcpLayerTopHandshakeIcmpNoMatch.canonical_last ownReads rows named last) named
  constructor
  · rintro ⟨nm, named, at_, holds⟩
    rw [every named] at holds
    rcases TcpLayerTopHandshakeArriveDispatch.recordAt_of_mem_names ownReads rows named with
      nothing | ⟨i, found, seen, rfl, state, -⟩ | ⟨i, found, seen, rfl, state, -⟩
    · exact (holds nothing).elim
    · exact ⟨i, found, seen, (slotRecordId_row ..).symm.trans at_, by rw [state]; exact nofun⟩
    · exact ⟨i, found, seen, (slotRecordId_row ..).symm.trans at_, fun shut => by rw [shut] at state; exact state⟩
  · rintro ⟨i, row, slot, rfl, live⟩
    refine ⟨slotRecordId i row, ?_⟩
    cases state : row.state with
    | Closed => exact (live state).elim
    | Listen =>
      obtain ⟨-, inc, -, matching, -⟩ := (rows.slot_wf i row slot).listener state
      refine ⟨matching.in_names, slotRecordId_row .., ?_⟩
      rw [every matching.in_names,
        TcpLayerTopHandshakeArriveDispatch.recordAt_listen ownReads rows slot state]
      exact nofun
    | _ =>
      have four : HasFourTuple row.state := by simp [HasFourTuple, state]
      obtain ⟨inc, -, matching, -⟩ :=
        TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows slot four
      refine ⟨matching.in_names, slotRecordId_row .., ?_⟩
      rw [every matching.in_names,
        TcpLayerTopHandshakeArriveDispatch.recordAt_tcb ownReads rows slot four]
      exact nofun

/-- What every reading of the log says of the row of a place that holds one. -/
private theorem not_unsettled_iff {hBase : List LayerEv} (rel : TcpTopRel mem laws config key cookieKey deviceMtu s (project l) hBase)
    {at_ : Usize} {row : conn.Conn Bf Rn} {ring : Slice Owed}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
    (taken : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok ring)
    {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey)) :
    PlaceOver mem s at_ ↔ ¬ Unsettled cs true ring.val.length l at_.val := by
  have slot := slotSome_of_rel rel read
  have open_ : PlaceOpen cs l at_.val ↔ row.state ≠ .Closed := (placeOpen_iff rel reads).trans
    ⟨fun ⟨_, _, there, same, live⟩ => by
      obtain rfl := UScalar.eq_of_val_eq same
      rwa [rowOfPlace_eq read there (slotRecordId_row ..)] at live, fun live => ⟨_, _, slot, rfl, live⟩⟩
  constructor
  · rintro ⟨found, seen, shut, told, room⟩ cause
    obtain rfl := Option.some.inj (Library.ok_inj (seen.symm.trans read))
    cases cause with
    | noRow empty => cases empty
    | open_ still => exact open_.mp still shut
    | report waiting => rw [(reportWaits_iff rel read).mp waiting] at told; cases told
    | reset held =>
      obtain ⟨owes, full⟩ := (resetStuck_iff rel read).mp held
      rcases room with none_ | ⟨_, taken', room⟩
      · exact owes none_
      · obtain rfl := Library.ok_inj (taken.symm.trans taken'); omega
  · intro settled
    refine ⟨row, read, not_not.mp fun live => settled (.open_ (open_.mpr live)),
      Bool.eq_false_iff.mpr fun told => settled (.report ((reportWaits_iff rel read).mpr told)), ?_⟩
    by_cases owes : row.reset = .None
    · exact .inl owes
    · exact .inr ⟨ring, taken, not_le.mp fun full => settled (.reset ((resetStuck_iff rel read).mpr ⟨owes, full⟩))⟩

/-- `memory::lengths_fit` refuses exactly the buffers that `BuffersFit` calls too long. -/
theorem lengthsFit_iff {sizes : Option RowPlaces} : LengthsFit sizes ↔ BuffersFit sizes := by
  cases sizes with
  | none => rfl
  | some sizes => exact lengthsFit_some

/-- What a settlement answers in a state of the release theorem's relation, under every reading of
its log: `true` exactly when no `Unsettled` cause holds, or memory came for a place that waits, and the buffers are not
too long, and `false` changes nothing. -/
theorem settle_answers_of_rel (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {at_ : Usize} {did : Bool}
    {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)} {sizes : Option RowPlaces} (sized : SettleSized mem memoryOf sizes)
    (run : settleWith mem memoryOf s at_ sizes = ok (did, s')) :
    (did = false → s' = s) ∧
      ∀ row ring, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok row →
        mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok ring →
        ∀ cs, HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig
            (toHostLog (project l)) cs (tcpCookieTags cookieKey) →
          (did = true ↔ (¬ Unsettled cs row.isSome ring.val.length l at_.val ∨ sizes.isSome ∧ PlaceWaits cs l at_.val) ∧
            BuffersFit sizes) := by
  obtain ⟨answer, same⟩ := settle_answer rel sized run
  refine ⟨same, fun row ring read taken cs reads => answer.trans
    (and_congr (or_congr ?_ (and_congr_right fun _ => placeWaits_iff rel reads)) lengthsFit_iff)⟩
  obtain ⟨-, _, base, -⟩ := rel
  cases row with
  | none => exact ⟨fun ⟨_, found, _⟩ => (by cases Library.ok_inj (read.symm.trans found)), fun settled => (settled (.noRow rfl)).elim⟩
  | some row => exact not_unsettled_iff base.toRel read taken reads

end TcpLayerAcceptance
