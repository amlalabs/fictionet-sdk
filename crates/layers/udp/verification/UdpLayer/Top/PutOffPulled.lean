import UdpLayer.Top.PutOffCalls

/-! # What a pull that hands up nothing leaves put off

It was put off at the time of the pull (`PutOffOnly.pulled`). And what the header of an offer asks of IP (`send_of_asks`). -/

open Aeneas Aeneas.Std Result fictionet_core.addresses fictionet_layer_udp
open UdpEffect UdpLayerSim

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD} {t : Nat} {Q : Address → Address → U8 → Prop}
  {s s' : Udp X M P R AD} {now : U64}

local notation "UdpTakes" =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple

/-- The choice of a sender ends a deferral of another time. -/
private theorem next_turn_time {turn} (next : NextTurn mem s now turn s') :
    s'.deferred_at = now ∨ s'.deferred_at = core.num.U64.MAX := by
  cases next with
  | all quiet _ => exact .inr quiet
  | some_wait _ next =>
    rcases next_sender_maybe_deferred_run mem next with ⟨rfl, at_, _⟩ | cleared
    · exact .inl at_.symm
    · obtain ⟨_, rfl⟩ := clear_deferred_writes mem cleared
      exact .inr rfl

private theorem unsendable_time {at_ answer} (run : UnsendableRun mem s at_ answer s') : s'.deferred_at = s.deferred_at := by
  cases run with
  | empty _ => rfl
  | checked _ drop _ =>
    cases drop with
    | kept => rfl
    | dropped refused => cases (refuse_effect mem _ _ _).mp refused <;> rfl

private theorem pull_time (run : (UdpTakes mem).pull s now = ok (.Nothing, s')) :
    s'.deferred_at = now ∨ s'.deferred_at = core.num.U64.MAX := by
  cases pulls_of_pull mem run with
  | idle _ next | empty _ next _ | ready _ next _ _ => exact next_turn_time next
  | judged _ next _ _ verdict => exact unsendable_time verdict ▸ next_turn_time next

/-- **A pull that hands up nothing.** What it leaves put off was put off at the time of the pull. -/
theorem PutOffOnly.pulled (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (put : PutOffOnly mem t Q s)
    (run : (UdpTakes mem).pull s now = ok (.Nothing, s')) :
    PutOffOnly mem t (fun source destination tos => now.val = t ∧ Q source destination tos) s' := by
  have after := put.kept (pull_kept laws put.timed run)
  refine ⟨after.timed, fun read on => ?_⟩
  obtain ⟨live, source, destination, tos, head, holds⟩ := after.rows read on
  have time := (pull_time run).resolve_right (after.timed _ _ read on)
  exact ⟨live, source, destination, tos, head, fun now_ => ⟨time ▸ now_, holds now_⟩⟩

/-- The header `prepare` answers asks for a datagram between these addresses, with the type of service octet of its entry. -/
theorem send_of_asks {source destination : Address} {m : Meta} {len : Usize} {initializing : Bool} {request}
    (asked : send_of source destination m.entry len initializing = ok request) :
    request.source = source ∧ request.destination = destination ∧ request.tos = tosOf m := by
  refine ⟨(send_of_addresses asked).1, (send_of_addresses asked).2, ?_⟩
  unfold send_of at asked
  unfold tosOf
  split at asked <;> (obtain ⟨_, -, asked⟩ := Library.bind_ok_inv asked; cases Library.ok_inj asked; simp [*])

#print axioms PutOffOnly.pulled
#print axioms send_of_asks

end UdpLayerTop
