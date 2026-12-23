import UdpLayer.Effect.Unsendable

/-! # Where UDP notes a SEND error, and where it lets go of it

Only a refusal by IP (`unsent`) notes one while UDP sends: `prepare`, `emit`, `deferred` and
`waiting_for_v6` leave the note as it is. A `pull` that hands nothing up leaves none. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD) {u u₁ : Udp X M P R AD} {now : U64}

local macro "pop " h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h:ident)

private theorem clear_deferred_keeps (run : Udp.clear_deferred mem u = ok u₁) : u₁.send_error = u.send_error := by
  unfold Udp.clear_deferred at run
  pop run; pop run; cases Library.ok_inj run; rfl

private theorem next_sender_keeps {index : Option Usize}
    (run : Udp.next_sender_maybe_deferred mem u now = ok (index, u₁)) : u₁.send_error = u.send_error := by
  unfold Udp.next_sender_maybe_deferred at run
  split at run
  · obtain ⟨_, cleared, run⟩ := Library.bind_ok_inv run
    pop run; cases (Library.ok_pair_inj run).2
    exact clear_deferred_keeps mem cleared
  · pop run; cases (Library.ok_pair_inj run).2; rfl

private theorem deferred_chosen_keeps (run : Udp.deferred_chosen mem u now = ok u₁) :
    u₁.send_error = u.send_error := by
  unfold Udp.deferred_chosen at run
  pop run; split at run
  · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run; simp only [Std.uncurry_apply_pair] at run
    pop run; pop run; split at run <;> (cases Library.ok_inj run; rfl)
  · cases Library.ok_inj run; rfl

theorem prepare_keeps_send_error {offer : Option (layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))}
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem u now = ok (offer, u₁)) :
    u₁.send_error = u.send_error := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare at run
  cases noted : u.send_error with
  | some _ => simp only [noted] at run; cases (Library.ok_pair_inj run).2; rfl
  | none =>
    simp only [noted] at run
    obtain ⟨⟨mid, index⟩, select, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    have first : mid.send_error = none := by
      rw [← noted]
      split at select
      · pop select; cases (Library.ok_pair_inj select).1; rfl
      · obtain ⟨⟨_, _⟩, next, select⟩ := Library.bind_ok_inv select
        simp only [Std.uncurry_apply_pair] at select
        cases (Library.ok_pair_inj select).1
        exact next_sender_keeps mem next
    cases index with
    | none => cases (Library.ok_pair_inj run).2; exact first
    | some _ =>
      obtain ⟨head, _, run⟩ := Library.bind_ok_inv run
      cases head with
      | none => cases (Library.ok_pair_inj run).2; exact first
      | some _ =>
        pop run; split at run
        · unfold Udp.prepare_unspecified at run
          pop run; split at run
          · pop run; pop run; cases (Library.ok_pair_inj run).2; exact first
          · cases (Library.ok_pair_inj run).2; exact first
        · pop run; split at run
          · pop run; pop run; pop run; cases (Library.ok_pair_inj run).2; exact first
          · cases (Library.ok_pair_inj run).2; exact first

theorem emit_keeps_send_error {buf out : Slice U8}
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem u now buf = ok (u₁, out)) :
    u₁.send_error = u.send_error := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit at run
  pop run; obtain ⟨⟨row, _⟩, _, run⟩ := Library.bind_ok_inv run; simp only [Std.uncurry_apply_pair] at run
  cases row with
  | none => cases (Library.ok_pair_inj run).1; rfl
  | some _ =>
    obtain ⟨head, _, run⟩ := Library.bind_ok_inv run
    cases head with
    | none => cases (Library.ok_pair_inj run).1; rfl
    | some _ =>
      pop run; split at run
      · cases (Library.ok_pair_inj run).1; rfl
      · pop run; pop run; pop run
        obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run; simp only [Std.uncurry_apply_pair] at run
        pop run; pop run; pop run; cases (Library.ok_pair_inj run).1; rfl

theorem deferred_keeps_send_error
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred mem u now = ok u₁) :
    u₁.send_error = u.send_error := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred at run
  exact deferred_chosen_keeps mem run

theorem waiting_for_v6_keeps_send_error {hop : U64}
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6 mem u hop = ok u₁) :
    u₁.send_error = u.send_error := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6 at run
  obtain ⟨⟨row, _⟩, _, run⟩ := Library.bind_ok_inv run; simp only [Std.uncurry_apply_pair] at run
  cases row with
  | none => dsimp only at run; cases Library.ok_inj run; rfl
  | some _ => dsimp only at run; split at run <;> (cases Library.ok_inj run; rfl)

theorem unblocked_keeps_send_error
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem u = ok u₁) :
    u₁.send_error = u.send_error := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked at run
  split at run
  · exact clear_deferred_keeps mem run
  · cases Library.ok_inj run; rfl

theorem check_sources_keeps_send_error (run : Udp.check_sources mem u = ok u₁) : u₁.send_error = u.send_error := by
  unfold Udp.check_sources at run
  pop run; pop run; pop run; cases Library.ok_inj run; rfl

/-- A pull that hands nothing up leaves no SEND error noted. -/
theorem pull_nothing_send_error
    (run : Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
      mem u now = ok (.Nothing, u₁)) : u₁.send_error = none := by
  unfold Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull at run
  cases noted : u.send_error with
  | some _ =>
    rw [noted] at run
    dsimp only at run
    split at run
    · pop run; pop run; cases (Library.ok_pair_inj run).1
    · pop run; cases (Library.ok_pair_inj run).1
  | none =>
    rw [noted] at run
    obtain ⟨⟨mid, index⟩, select, run⟩ := Library.bind_ok_inv run
    have first : mid.send_error = none := by
      rw [← noted]
      split at select
      · pop select; cases (Library.ok_pair_inj select).1; rfl
      · obtain ⟨⟨_, _⟩, next, select⟩ := Library.bind_ok_inv select
        cases (Library.ok_pair_inj select).1
        exact next_sender_keeps mem next
    cases index with
    | none => cases (Library.ok_pair_inj run).2; exact first
    | some at_ =>
      obtain ⟨head, _, run⟩ := Library.bind_ok_inv run
      cases head with
      | none => cases (Library.ok_pair_inj run).2; exact first
      | some _ =>
        pop run; pop run; split at run
        · cases (Library.ok_pair_inj run).2; exact first
        · generalize silent : (layer.Pulled.Nothing : layer.Pulled (fictionet_interface_datagrams_with_ports.FromUdp
            Usize (Slice U8) fictionet_interface_datagrams.IcmpMessage)) = answer at run
          cases UdpLayerSim.unsendable_to_run mem run with
          | deferred _ defer => exact (deferred_chosen_keeps mem defer).trans first
          | checked _ drop _ =>
            cases drop with
            | kept => exact first
            | dropped _ =>
              simp only [UdpLayerSim.answerOf, Bool.false_eq_true, ↓reduceIte] at silent
              split at silent <;> cases silent

#print axioms prepare_keeps_send_error
#print axioms emit_keeps_send_error
#print axioms pull_nothing_send_error

end UdpLayerTop
