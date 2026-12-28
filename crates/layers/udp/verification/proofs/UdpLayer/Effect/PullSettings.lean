import UdpLayer.Effect.Deferred
import UdpLayer.Effect.Pull
import UdpLayer.Lemmas.Sim.Lookup
import UdpLayer.Top.QueueFailedV6
import UdpLayer.Lemmas.Sim.Deferred

/-! # A pull keeps the host's settings

`UdpSettings` is what the user and the host set: the source addresses, the address list, the sizes
a datagram may have, and the path lesson. `pull` hands up what UDP owes, drops at most one queued
datagram and marks sockets deferred; it writes none of these. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

local notation "UdpTakes" =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple

/-- The settings of a UDP state: sources, addresses, sizes and path lesson. -/
abbrev UdpSettings (s : Udp X M P R AD) :=
  (s.source4, s.source6, s.addresses, s.size4_max, s.size6_max, s.too_big)

theorem refuse_settings {s s' : Udp X M P R AD} {at_ : Usize} (run : Udp.refuse mem s at_ = ok s') :
    UdpSettings s' = UdpSettings s := by
  cases (refuse_effect mem s at_ s').mp run <;> rfl

theorem queue_failed_v6_settings {s s' : Udp X M P R AD} (run : Udp.queue_failed_v6 mem s = ok s') :
    UdpSettings s' = UdpSettings s := by
  obtain ⟨_, _, _, rfl⟩ := queue_failed_v6_writes mem run
  rfl

theorem failed_v6_settings {s s' : Udp X M P R AD} {now : U64} {hop : U128}
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6 mem s now hop = ok s') :
    UdpSettings s' = UdpSettings s := by
  obtain ⟨_, _, _, refill⟩ := failed_v6_run mem run
  exact (queue_failed_v6_settings mem refill : _)

/-- A deferral writes neither the settings nor the owed refusal. -/
theorem deferred_settings {s s' : Udp X M P R AD} {now : U64}
    (run : Udp.deferred_chosen mem s now = ok s') :
    UdpSettings s' = UdpSettings s ∧ s'.send_error = s.send_error := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ | rfl := UdpEffect.deferred_chosen_run mem run <;> exact ⟨rfl, rfl⟩

private theorem unsendable_settings {s s' : Udp X M P R AD} {at_ : Usize} {r}
    (run : Udp.unsendable mem s at_ = ok (r, s')) : UdpSettings s' = UdpSettings s := by
  cases unsendable_to_run mem run with
  | empty _ => rfl
  | checked _ drop _ =>
    cases drop with
    | kept => rfl
    | dropped refused => exact (refuse_settings mem refused : _)

/-- One pull leaves the host's settings as they were. -/
theorem pull_settings {s s' : Udp X M P R AD} {now : U64} {p} (run : (UdpTakes mem).pull s now = ok (p, s')) :
    UdpSettings s' = UdpSettings s := by
  have picked {turn : Option Usize} {s1 : Udp X M P R AD} (next : NextTurn mem s now turn s1) :
      UdpSettings s1 = UdpSettings s := by
    obtain ⟨_, _, rfl, _⟩ := retry_at_writes next.retried
    rfl
  cases pulls_of_pull mem run with
  | owed _ refill => exact (queue_failed_v6_settings mem refill : _)
  | idle _ turn => exact picked turn
  | empty _ turn => exact picked turn
  | ready _ turn => exact picked turn
  | judged _ turn _ _ verdict =>
    exact (unsendable_settings mem (unsendable_of_run mem verdict)).trans (picked turn)

end UdpLayerSim
