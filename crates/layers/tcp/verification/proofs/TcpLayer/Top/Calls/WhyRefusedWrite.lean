import TcpLayer.Effect.Stream.WriteSendAt
import TcpLayer.Lemmas.Calls.ConnectionOfRecord
import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Join.Released

/-! # A write is refused on a place the application gave up

A write by place (`Tcp::write_send_at`) names no connection. On a place whose every connection left open was
released, it is refused with "connection does not exist", as SEND on the released name is (RFC 9293 3.10.2). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerCalls TcpLayerTopHandshakeArriveDispatch

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle}

/-- `free`: whatever the place still holds, the application released. -/
theorem write_given_up_refused (rel : TcpRel mem laws config key cookieKey deviceMtu s log h)
    {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf (config.after log).receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project log)) cs (tcpCookieTags cookieKey)) (now : U64) (place : Usize) (data : Slice U8)
    (free : ∀ nm ∈ names (toHostLog (project log)), nameRow nm = place.val →
      recordAt cs (toHostLog (project log)) nm ≠ ⟨[], []⟩ → NameReleased (project log) nm) :
    ∃ s', stream.Tcp.write_send_at mem s now place data = ok (.Err .ConnectionDoesNotExist, s') := by
  obtain ⟨seat, back, read, select⟩ := laws.rows.1 s.rows place
  obtain ⟨-, _, base, named, -⟩ := rel
  have base := base.toRel
  obtain ⟨own, ownReads, rows, -, -⟩ := base.witness
  cases seat with
  | none => exact ⟨_, TcpEffect.write_send_at_vacant mem s now place data select⟩
  | some row =>
  have slot : SlotSome mem s place row :=
    slotSome_of_read laws (rows.count_ok.imp fun _ found => found.1) read
  have ours := (named.rows place row slot).released
  cases orphan : row.orphaned with
  | true => exact ⟨_, TcpEffect.write_send_at_released mem s now place data select orphan⟩
  | false =>
  -- A row the application holds here has no connection, for each one left open was released.
  have closed : row.state = .Closed := by
    by_contra open_
    refine Bool.noConfusion (orphan.symm.trans (?_ : row.orphaned = true))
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
  have refusal : TcpEffect.sendRefusal row = some .ConnectionDoesNotExist := by
    have fin : row.incarnation.send.fin = .None := rows.closed_fin_none place row slot closed
    change row.incarnation.state = _ at closed
    unfold TcpEffect.sendRefusal
    rw [fin, closed]
  exact ⟨_, TcpEffect.write_send_at_refused mem s now place data select orphan refusal (TcpEffect.tcp_error_of_eq _)⟩

end TcpTop
