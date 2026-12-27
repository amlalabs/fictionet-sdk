import UdpLayer.Effect.Arrive
import UdpLayer.Inv.SendQueues

/-! # What native UDP arrival writes

A returned `Udp.arrive` changes at most one receive queue and the stored path
report. Every send queue, every other socket field, the pending send error and
the configuration stay as they were. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_udp
open UdpLayerSim UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ArrivalNative

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem
private abbrev uRowsAn (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- The returned state differs from the input in one receive queue at most, and
in the stored path report. -/
structure UdpArriveRxOnly (mem : memory.Memory UM U P Rows Addr) (s next : UdpState) : Prop where
  fields : next = { s with rows := next.rows, too_big := next.too_big }
  count : (uRowsAn mem).count next.rows = (uRowsAn mem).count s.rows
  rows : (∀ i, (uRowsAn mem).row next.rows i = (uRowsAn mem).row s.rows i) ∨
    ∃ slot sock rx', (uRowsAn mem).row s.rows slot = ok (some sock) ∧
      ∀ i, (uRowsAn mem).row next.rows i =
        if i = slot then ok (some { sock with rx := rx' }) else (uRowsAn mem).row s.rows i

theorem UdpArriveRxOnly.same_rows {mem : memory.Memory UM U P Rows Addr} {s next : UdpState}
    (fields : next = { s with rows := next.rows, too_big := next.too_big })
    (rows : next.rows = s.rows) : UdpArriveRxOnly mem s next :=
  ⟨fields, by rw [rows], .inl fun _ => by rw [rows]⟩

/-- Arrival keeps the pending send error and the row it belongs to. -/
theorem UdpArriveRxOnly.sendError {mem : memory.Memory UM U P Rows Addr} {s next : UdpState}
    (rxOnly : UdpArriveRxOnly mem s next) :
    next.send_error = s.send_error ∧ next.send_error_at = s.send_error_at := by
  rw [rxOnly.fields]; exact ⟨rfl, rfl⟩

theorem UdpArriveRxOnly.sameSendQueues {mem : memory.Memory UM U P Rows Addr} {s next : UdpState}
    (rows : RowsOk (uRowsAn mem)) (rxOnly : UdpArriveRxOnly mem s next) :
    SameSendQueues mem s.rows next.rows := by
  rcases rxOnly.rows with agree | ⟨slot, sock, rx', read, after⟩
  · exact .of_row_eq rows agree
  · intro i
    by_cases at_ : i = slot
    · subst at_
      exact .inr ⟨sock, { sock with rx := rx' }, read, by rw [after, ite_eq_left rfl], rfl, rfl⟩
    · rcases SameSendQueues.refl rows s.rows i with ⟨empty, _⟩ | ⟨old, _, readOld, _, _, _⟩
      · exact .inl ⟨empty, by rw [after, ite_eq_right at_]; exact empty⟩
      · exact .inr ⟨old, old, readOld, by rw [after, ite_eq_right at_]; exact readOld, rfl, rfl⟩

private theorem queue_arrival_rxOnly {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (uRowsAn mem)) {s next : UdpState} {slot : Usize}
    {d : fictionet_interface_datagrams.Datagram (Slice U8)} {octets : Slice U8}
    {p : fictionet_core.addresses.Address × fictionet_core.addresses.Address}
    {port : U16} {specific : Option fictionet_core.addresses.Address}
    (run : UdpEffect.QueueArrivalRun mem s slot d octets p port specific next) :
    UdpArriveRxOnly mem s next := by
  cases run with
  | empty _ edit => exact .same_rows rfl (rows.none_back s.rows slot _ edit)
  | @queued _ _ sock back _ rx' _ edit _ =>
    obtain ⟨_, _, read⟩ := rows.law.agree s.rows slot
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (read.row_mut.symm.trans edit))
    have write := rows.law.write s.rows slot sock _ edit { sock with rx := rx' }
    exact ⟨rfl, write.count, .inr ⟨slot, sock, rx', read.row, write.rows⟩⟩

/-- Every native return of `Udp.arrive`, for every record from IP. -/
theorem udp_arrive_rxOnly_of_run {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (uRowsAn mem)) {s next : UdpState} {now : U64} {b : Bl}
    {a : UdpEffect.TakeArrival} (run : (UdpTakes mem).arrive s now b = ok (a, next)) :
    UdpArriveRxOnly mem s next := by
  have effect := UdpEffect.arrive_to_run (now := now) run
  cases effect with
  | probe_due => exact .same_rows rfl rfl
  | error _ _ => exact .same_rows rfl rfl
  | transport take =>
    cases take with
    | acquiring_branch _ acquiring =>
      cases acquiring with
      | matched _ _ _ queued => cases queued with | mk _ write => exact queue_arrival_rxOnly rows write
      | _ => exact .same_rows rfl rfl
    | matched _ _ _ write => exact queue_arrival_rxOnly rows write
    | _ => exact .same_rows rfl rfl

end ArrivalNative

#print axioms UdpArriveRxOnly.sendError
#print axioms UdpArriveRxOnly.sameSendQueues
#print axioms udp_arrive_rxOnly_of_run

end StackGlue.Poll
