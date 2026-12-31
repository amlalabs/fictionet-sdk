import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Cookie.Tag

/-! # `RowsInv` across a step that keeps every slot (`TcpLayerTopFrameRows`)

* `RowSlotWfWith.map_matched`: a slot's well-formedness with a weaker `matched`;
* `rowSlotWf_of_match`: `RowSlotWf` after the call log changes, when every row
  match survives the change;
* `rowsInv_same_slots`: a step that keeps the slots and the logs `cs`, and keeps
  every row match and active row, keeps `RowsInv`; the step states only how the
  closed records' ACK clauses follow the new call log (`ack`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopFrameRows

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- The planning flight facts depend only on the host's row table. -/
theorem RowsPlanningFlightWf.of_rows_eq {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {s s' : Tcp M Bf Rn Rw Ow}
    (flightRows : RowsPlanningFlightWf laws s) (rows : s'.rows = s.rows) :
    RowsPlanningFlightWf laws s' := by
  intro i row present
  obtain ⟨count, counted, bound, observed⟩ := present
  rw [rows] at counted observed
  exact flightRows i row ⟨count, counted, bound, observed⟩

/-- A readback that replaces one occupied slot transports the planning flight facts. -/
theorem RowsPlanningFlightWf.of_row_update {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {s s' : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {after : conn.Conn Bf Rn}
    (flightRows : RowsPlanningFlightWf laws s)
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (readback : ∀ i, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows i =
      if i = at_ then ok (some after) else
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i)
    (flightAfter : SlotSome mem s' at_ after → PlanningFlightWf (runsLaw laws) after) :
    RowsPlanningFlightWf laws s' := by
  intro i row slot
  have present := slot
  obtain ⟨n, counted, bound, observed⟩ := slot
  rw [count] at counted
  rw [readback] at observed
  by_cases selected : i = at_
  · rw [ite_eq_left selected] at observed
    obtain rfl := Option.some.inj (Result.ok_injective observed)
    subst i
    exact flightAfter present
  · rw [ite_eq_right selected] at observed
    exact flightRows i row ⟨n, counted, bound, observed⟩

/-- Replacing one occupied slot transports flight bounds using the checked
row mutation. Every other slot is read back unchanged. -/
theorem RowsPlanningFlightWf.write_row_mut {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {s s' : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {before after : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (flightRows : RowsPlanningFlightWf laws s)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ =
      ok (some before, back))
    (written : s'.rows = back (some after))
    (flightAfter : SlotSome mem s at_ before → PlanningFlightWf (runsLaw laws) after) :
    RowsPlanningFlightWf laws s' := by
  obtain ⟨sameCount, readback⟩ := laws.write_row_mut s.rows at_ before back read after
  refine RowsPlanningFlightWf.of_row_update flightRows (by rw [written]; exact sameCount)
    (fun i => by rw [written]; exact readback i) ?_
  intro selected
  obtain ⟨count, counted, bound, _⟩ := selected
  rw [written, sameCount] at counted
  obtain ⟨_, _, beforeRead, beforeMut⟩ := laws.rows.1 s.rows at_
  rw [read] at beforeMut
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective beforeMut)
  exact flightAfter ⟨count, counted, bound, beforeRead⟩

/-- A slot's well-formedness keeps every clause but `matched`, which it maps. -/
theorem RowSlotWfWith.map_matched {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : RowPlaces} {matched matched' : Prop}
    {row : conn.Conn Bf Rn} (h : RowSlotWfWith laws config matched row)
    (f : matched → matched') : RowSlotWfWith laws config matched' row :=
  { h with
    listener := fun hl => ⟨(h.listener hl).1, f (h.listener hl).2⟩
    connected := fun hf => { h.connected hf with matched := f (h.connected hf).matched } }

/-- `RowSlotWf` across a change of call log that keeps the row's match. -/
theorem rowSlotWf_of_match {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : RowPlaces} {last : Option (Inc Msg)}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn}
    (h : RowSlotWf deviceMtu laws config last l nm row)
    (rmi : ∀ inc, RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l' nm row inc) :
    RowSlotWf deviceMtu laws config last l' nm row :=
  RowSlotWfWith.map_matched h (fun ⟨inc, hl, hm, hg⟩ => ⟨inc, hl, rmi inc hm, hg⟩)

/-- The frame of `RowsInv` for a step that keeps the slots (`slot`), the logs
`cs` and the host's generation (`gen`), names no new record (`names_back`),
keeps every row match (`rmi`), every active row (`act`) and every record an
active row owns (`own`). The step states the ACK clauses of the closed records
under the new call log (`ack`). -/
theorem rowsInv_same_slots {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (slot : ∀ i r, SlotSome mem s' i r → SlotSome mem s i r)
    (names_back : ∀ nm, nm ∈ names (toHostLog l') → nm ∈ names (toHostLog l))
    (rmi : ∀ nm r inc, RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm r inc →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l' nm r inc)
    (act : ∀ i r inc, ActiveRowInc deviceMtu mem laws s' cs l' i r inc → ActiveRowInc deviceMtu mem laws s cs l i r inc)
    (own : ∀ nm inc, ActiveRowOwns deviceMtu mem laws s l nm inc → ActiveRowOwns deviceMtu mem laws s' l' nm inc)
    (ack : ∀ nm ∈ names (toHostLog l'), ∀ inc ∈ cs nm, ended inc.proto = true →
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l
          ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l) →
        AckDeadlinesOkCalls l nm inc.agreed inc.proto ∧
        FinishedAckOkCalls l nm inc.agreed inc.proto) →
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l'
          ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l') →
        AckDeadlinesOkCalls l' nm inc.agreed inc.proto ∧
        FinishedAckOkCalls l' nm inc.agreed inc.proto)
    (gen : s'.generation = s.generation := by first | rfl | assumption)
    (suffix : List (HostEv Msg) := [])
    (appended : toHostLog l' = toHostLog l ++ suffix := by
      first | rfl | (simp only [List.append_nil] <;> assumption))
    (noHandoff : ∀ n x t, HostEv.conn n x ∈ suffix → x.ev ≠ .entry (.wire (.closed t .handOff)) := by
      intro _ _ _ absent; cases absent)
    (kept : TimerRunsWhileKept cs l' := by timers_kept) :
    RowsInv mem laws config key cookieKey deviceMtu s' cs l' :=
  hRows.keep_of_host_append names_back
    { count_ok := by obtain ⟨n, hn, hle⟩ := hRows.count_ok; exact ⟨n, count.trans hn, hle⟩
      rows := fun i r hs => hRows.rows i r (slot i r hs)
      reopen_no_syn_data := fun nm hnm => hRows.reopen_no_syn_data nm (names_back nm hnm)
      listen_start_clean := fun nm hnm => hRows.listen_start_clean nm (names_back nm hnm)
      all_syns_ws := fun nm hnm => hRows.all_syns_ws nm (names_back nm hnm)
      slot_wf := fun i r hs => rowSlotWf_of_match (hRows.slot_wf i r (slot i r hs)) (rmi _ r)
      closed_inc_ended := fun nm hnm inc hinc hno => by
        obtain ⟨h1, h2, h3⟩ :=
          hRows.closed_inc_ended nm (names_back nm hnm) inc hinc (fun h => hno (own nm inc h))
        exact ⟨h1, h2, ack nm hnm inc hinc h1 h3⟩
      ungiven_places := hRows.ungiven_places.of_slots fun i r hs => ⟨r, slot i r hs, .inl rfl⟩
      unique_tcb := fun i j r1 r2 hij hs1 hs2 =>
        hRows.unique_tcb i j r1 r2 hij (slot i r1 hs1) (slot j r2 hs2)
      reopen_saved_sync := fun i r inc ha => hRows.reopen_saved_sync i r inc (act i r inc ha) }
    (fun i r inc ha => ⟨r, act i r inc ha, rfl, rfl⟩) appended noHandoff gen kept

end TcpLayerTopFrameRows
