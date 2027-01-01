import UdpLayer.Effect.Arrive
import UdpLayer.Effect.Emit
import UdpLayer.Effect.Prepare
import UdpLayer.Effect.PullSettings
import UdpLayer.Lemmas.Sim.Deferred

/-! # Where UDP notes a SEND error, and where it lets go of it

Only a refusal by IP (`unsent`) notes one while UDP sends: `prepare`, `emit`, `deferred` and
`waiting_for_v6` leave the note as it is, and so does an arrival. A `pull` that hands nothing up leaves none
(`udp_pull_nothing_no_error` in `Top/Pull.lean`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD) {u u₁ : Udp X M P R AD} {now : U64}

local macro "pop " h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h:ident)

theorem prepare_keeps_send_error {offer : Option (layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))}
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare mem u now = ok (offer, u₁)) :
    u₁.send_error = u.send_error := by
  have retried {turn : Option Usize} {s1 : Udp X M P R AD} (next : UdpLayerSim.NextTurn mem u now turn s1) :
      s1.send_error = u.send_error := by
    obtain ⟨_, _, rfl, _⟩ := UdpLayerSim.retry_at_writes next.retried
    rfl
  cases UdpLayerSim.prepares_of_prepare mem run with
  | owed => rfl
  | idle _ turn | empty _ turn | unfit _ turn | ready _ turn => exact (retried turn :)

theorem emit_keeps_send_error {buf out : Slice U8}
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit mem u now buf = ok (u₁, out)) :
    u₁.send_error = u.send_error := by
  obtain ⟨_, _, rfl, _, _⟩ := UdpLayerSim.emit_run mem run
  rfl

theorem deferred_keeps_send_error
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.deferred mem u now = ok u₁) :
    u₁.send_error = u.send_error := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.deferred at run
  exact (UdpLayerSim.deferred_settings mem run).2

theorem waiting_for_v6_keeps_send_error {hop : U128}
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.waiting_for_v6 mem u hop = ok u₁) :
    u₁.send_error = u.send_error := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.waiting_for_v6 at run
  obtain ⟨⟨row, _⟩, _, run⟩ := Library.bind_ok_inv run; simp only [Std.uncurry_apply_pair] at run
  cases row with
  | none => dsimp only at run; cases Library.ok_inj run; rfl
  | some _ => pop run; cases Library.ok_inj run; rfl

/-- Unblocking UDP changes only its rows and deferral time. -/
theorem unblocked_shape
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked mem u = ok u₁) :
    u₁ = { u with rows := u₁.rows, deferred_at := u₁.deferred_at } := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked at run
  split at run
  · obtain ⟨_, rfl⟩ := UdpLayerSim.clear_deferred_writes run
    rfl
  · cases Library.ok_inj run; rfl

theorem unblocked_keeps_send_error
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked mem u = ok u₁) :
    u₁.send_error = u.send_error := by
  rw [unblocked_shape mem run]

theorem check_sources_keeps_send_error (run : Udp.check_sources mem u = ok u₁) : u₁.send_error = u.send_error := by
  unfold Udp.check_sources at run
  pop run; pop run; pop run; cases Library.ok_inj run; rfl

/-- A datagram that arrives. -/
theorem take_keeps_send_error {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    {out : UdpEffect.TakeArrival × Udp X M P R AD} (run : UdpEffect.TakeRun mem u d out) :
    out.2.send_error = u.send_error := by
  cases run with
  | acquiring_branch _ taken =>
    cases taken with
    | matched _ _ _ queued => cases queued with | mk _ queued => cases queued <;> rfl
    | _ => rfl
  | matched _ _ _ queued => cases queued <;> rfl
  | _ => rfl

/-- Whatever IP hands up. -/
theorem arrive_keeps_send_error {below} {answer : UdpEffect.TakeArrival}
    (run : Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple.arrive
      mem u now below = ok (answer, u₁)) : u₁.send_error = u.send_error := by
  cases UdpEffect.arrive_to_run run with
  | transport taken => exact take_keeps_send_error mem taken
  | _ => rfl

#print axioms prepare_keeps_send_error
#print axioms emit_keeps_send_error

end UdpLayerTop
