import TcpLayer.Inv.TopInv.RowsInvKeep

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

namespace TcpLayerTopFrameRows

variable {M Bf Rn Rw Ow : Type}

/-- A slot's well-formedness keeps every clause but `matched`, which it maps. -/
theorem RowSlotWfWith.map_matched {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {matched matched' : Prop}
    {row : conn.Conn Bf Rn} (h : RowSlotWfWith laws config matched row)
    (f : matched → matched') : RowSlotWfWith laws config matched' row :=
  { h with
    listener := fun hl => ⟨(h.listener hl).1, f (h.listener hl).2⟩
    connected := fun hf => { h.connected hf with matched := f (h.connected hf).matched } }

/-- `RowSlotWf` across a change of call log that keeps the row's match. -/
theorem rowSlotWf_of_match {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {last : Option (Inc Msg)}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn}
    (h : RowSlotWf laws config last l nm row)
    (rmi : ∀ inc, RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l' nm row inc) :
    RowSlotWf laws config last l' nm row :=
  RowSlotWfWith.map_matched h (fun ⟨inc, hl, hm, hg⟩ => ⟨inc, hl, rmi inc hm, hg⟩)

/-- The frame of `RowsInv` for a step that keeps the slots (`slot`), the logs
`cs` and the host's generation (`gen`), names no new record (`names_back`),
keeps every row match (`rmi`), every active row (`act`) and every record an
active row owns (`own`). The step states the ACK clauses of the closed records
under the new call log (`ack`). -/
theorem rowsInv_same_slots {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)}
    (hRows : RowsInv mem laws config key s cs l)
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (slot : ∀ i r, SlotSome mem s' i r → SlotSome mem s i r)
    (names_back : ∀ nm, nm ∈ names (toHostLog l') → nm ∈ names (toHostLog l))
    (rmi : ∀ nm r inc, RowMatchesInc (bufLaw laws) (runsLaw laws) l nm r inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l' nm r inc)
    (act : ∀ i r inc, ActiveRowInc mem laws s' cs l' i r inc → ActiveRowInc mem laws s cs l i r inc)
    (own : ∀ nm inc, ActiveRowOwns mem laws s l nm inc → ActiveRowOwns mem laws s' l' nm inc)
    (ack : ∀ nm ∈ names (toHostLog l'), ∀ inc ∈ cs nm, ended inc.proto = true →
      ((tcpHostForm config.receive_bytes key).Recoverable l
          ((tcpHostForm config.receive_bytes key).latest l) →
        AckDeadlinesOkCalls l nm inc.agreed inc.proto ∧
        FinishedAckOkCalls l nm inc.agreed inc.proto) →
      (tcpHostForm config.receive_bytes key).Recoverable l'
          ((tcpHostForm config.receive_bytes key).latest l') →
        AckDeadlinesOkCalls l' nm inc.agreed inc.proto ∧
        FinishedAckOkCalls l' nm inc.agreed inc.proto)
    (gen : s'.generation = s.generation := by first | rfl | assumption)
    (suffix : List (HostEv Msg) := [])
    (appended : toHostLog l' = toHostLog l ++ suffix := by
      first | rfl | simpa only [List.append_nil] using (by assumption : toHostLog l' = toHostLog l))
    (noHandoff : ∀ n x t, HostEv.conn n x ∈ suffix → x.ev ≠ .entry (.wire (.closed t .handOff)) := by
      intro _ _ _ absent; cases absent) :
    RowsInv mem laws config key s' cs l' :=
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
      unique_tcb := fun i j r1 r2 hij hs1 hs2 =>
        hRows.unique_tcb i j r1 r2 hij (slot i r1 hs1) (slot j r2 hs2)
      reopen_saved_sync := fun i r inc ha => hRows.reopen_saved_sync i r inc (act i r inc ha) }
    (fun i r inc ha => ⟨r, act i r inc ha, rfl, rfl⟩) appended noHandoff gen

end TcpLayerTopFrameRows
