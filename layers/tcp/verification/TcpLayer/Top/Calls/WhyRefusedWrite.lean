import TcpLayer.Effect.Stream.WriteSendAt
import TcpLayer.Lemmas.Calls.ConnectionOfRecord
import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Join.Released

/-! # Why a write is refused on a place the application gave up

A write by place (`Tcp::write_send_at`) names no connection. On a place whose every connection left open was
released, it is refused: with "connection closing" while the released connection is still open, for the RELEASE
closed its send side (RFC 9293 3.10.2, "error: connection closing"), and else with "connection does not
exist". The host reads the FIN first, then the state (`Conn::send_refusal`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerCalls TcpLayerTopHandshakeArriveDispatch

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle}

/-- `free`: whatever the place still holds, the application released. -/
theorem write_given_up_refused (rel : TcpRel mem laws config key cookieKey deviceMtu s log h)
    {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project log)) cs (tcpCookieTags cookieKey)) (place : Usize) (data : Slice U8)
    (free : ∀ nm ∈ names (toHostLog (project log)), nameRow nm = place.val →
      recordAt cs (toHostLog (project log)) nm ≠ ⟨[], []⟩ → NameReleased (project log) nm) :
    ∃ why s', stream.Tcp.write_send_at mem s place data = ok (.Err why, s') ∧
      ((∃ nm ∈ names (toHostLog (project log)), nameRow nm = place.val ∧
          (recordAt cs (toHostLog (project log)) nm).tcbs ≠ []) → why = .ConnectionClosing) ∧
      ((∀ nm ∈ names (toHostLog (project log)), nameRow nm = place.val →
          (recordAt cs (toHostLog (project log)) nm).tcbs = []) → why = .ConnectionDoesNotExist) := by
  obtain ⟨seat, back, read, select⟩ := laws.rows.1 s.rows place
  have shut := fun row found => rel.released_shut (i := place) (row := row) found
  obtain ⟨-, _, base, named, -⟩ := rel
  have base := base.toRel
  obtain ⟨own, ownReads, rows, -, -⟩ := base.witness
  -- A connection of the place is that of its row.
  have mine {nm : Nat} (inside : nm ∈ names (toHostLog (project log))) (at_ : nameRow nm = place.val)
      (holds : (recordAt cs (toHostLog (project log)) nm).tcbs ≠ []) :
      ∃ row, seat = some row ∧ HasFourTuple row.state := by
    rw [recordAt_same_reading base ownReads rows reads inside] at holds
    rcases recordAt_of_mem_names ownReads rows inside with
      none_ | ⟨_, _, _, _, _, one⟩ | ⟨i, row, slot, rfl, four, -⟩
    · rw [none_] at holds; exact (holds rfl).elim
    · rw [one] at holds; exact (holds rfl).elim
    · rw [slotRecordId_row] at at_
      obtain rfl := UScalar.eq_of_val_eq at_
      exact ⟨row, Library.ok_inj (read.symm.trans slot.choose_spec.2.2), four⟩
  cases seat with
  | none =>
    refine ⟨_, _, TcpEffect.write_send_at_vacant mem s place data select, fun ⟨_, inside, at_, holds⟩ => ?_,
      fun _ => rfl⟩
    obtain ⟨_, none_, -⟩ := mine inside at_ holds
    cases none_
  | some row =>
  have slot : SlotSome mem s place row :=
    slotSome_of_read laws (rows.count_ok.imp fun _ found => found.1) read
  have ours := (named.rows place row slot).released
  by_cases closed : row.state = .Closed
  · have refusal : TcpEffect.sendRefusal row = some .ConnectionDoesNotExist := by
      have fin : row.incarnation.send.fin = .None := rows.closed_fin_none place row slot closed
      change row.incarnation.state = _ at closed
      unfold TcpEffect.sendRefusal
      rw [fin, closed]
    refine ⟨_, _, TcpEffect.write_send_at_refused mem s place data select refusal (TcpEffect.tcp_error_of_eq _),
      fun ⟨_, inside, at_, holds⟩ => ?_, fun _ => rfl⟩
    obtain ⟨_, same, four⟩ := mine inside at_ holds
    obtain rfl := Option.some.inj same
    rw [closed] at four
    exact four.elim
  · -- A row left open is released, so its FIN is queued or sent.
    have orphan : row.orphaned = true := by
      by_cases listens : row.state = .Listen
      · obtain ⟨-, _, -, matched, -⟩ := (rows.slot_wf place row slot).listener listens
        refine ours.mpr (free _ matched.in_names (slotRecordId_row place row) ?_)
        rw [recordAt_same_reading base ownReads rows reads matched.in_names,
          recordAt_listen ownReads rows slot listens]
        exact nofun
      · have four : HasFourTuple row.state := by
          cases state : row.state <;> simp_all [HasFourTuple]
        obtain ⟨inside, holds⟩ := record_of_row base reads slot four
        refine ours.mpr (free _ inside (slotRecordId_row place row) ?_)
        rw [holds]
        exact nofun
    have after := shut row read orphan
    have refusal : TcpEffect.sendRefusal row = some .ConnectionClosing := by
      change row.incarnation.state ≠ _ at closed
      unfold TcpEffect.SendShut TcpEffect.sendShut at after
      unfold TcpEffect.sendRefusal
      cases fin : row.incarnation.send.fin <;> simp_all
    have four : HasFourTuple row.state := by
      change row.incarnation.state ≠ _ at closed
      change HasFourTuple row.incarnation.state
      unfold TcpEffect.SendShut TcpEffect.sendShut at after
      cases state : row.incarnation.state <;> simp_all [HasFourTuple]
    refine ⟨_, _, TcpEffect.write_send_at_refused mem s place data select refusal (TcpEffect.tcp_error_of_eq _),
      fun _ => rfl, fun none_ => ?_⟩
    obtain ⟨inside, holds⟩ := record_of_row base reads slot four
    have empty := none_ _ inside (slotRecordId_row place row)
    rw [holds] at empty
    cases empty

end TcpTop
