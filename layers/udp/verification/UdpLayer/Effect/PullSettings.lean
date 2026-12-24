import UdpLayer.Effect.Deferred
import UdpLayer.Effect.Pull
import UdpLayer.Effect.ResolutionFailure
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
  obtain ⟨_, effect⟩ := queue_failed_v6_run mem run
  cases effect with
  | unchanged => rfl
  | queued _ _ _ _ drop => exact (refuse_settings mem drop : _)

/-- A pull that hands up an owed refusal does not read the sources or the addresses: it answers the
same whatever they are, and leaves them. -/
theorem udp_pull_error_sources_commute {u u' : Udp X M P R AD} {v4 : U32} {v6 : U128} {addrs : AD}
    {why : fictionet_interface_datagrams.SendRefusal} {now : U64} {p}
    (hErr : u.send_error = some why)
    (run : (UdpTakes mem).pull { u with source4 := v4, source6 := v6, addresses := addrs } now = ok (p, u')) :
    ∃ uOld, (UdpTakes mem).pull u now = ok (p, uOld) ∧
      u' = { uOld with source4 := v4, source6 := v6, addresses := addrs } ∧
      uOld.source4 = u.source4 ∧ uOld.source6 = u.source6 ∧ uOld.addresses = u.addresses := by
  have ran := (pull_ip_refusal_effect mem { u with source4 := v4, source6 := v6, addresses := addrs } now
    hErr).symm.trans run
  obtain ⟨next, refill, answer⟩ := Library.bind_ok_inv ran
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj answer)
  obtain ⟨old, refillOld, moved⟩ :=
    udp_queue_failed_v6_sources_commute mem (u := { u with send_error := none }) rfl refill
  have settings := queue_failed_v6_settings mem refillOld
  simp only [UdpSettings, Prod.mk.injEq] at settings
  exact ⟨old, (pull_ip_refusal_effect mem u now hErr).trans (by rw [refillOld, Std.bind_ok]), moved,
    settings.1, settings.2.1, settings.2.2.1⟩

theorem failed_v6_settings {s s' : Udp X M P R AD} {now hop : U64}
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6 mem s now hop = ok s') :
    UdpSettings s' = UdpSettings s := by
  obtain ⟨_, refill⟩ := failed_v6_run mem run
  exact (queue_failed_v6_settings mem refill : _)

/-- The choice of a sender writes neither the settings nor the owed refusal. -/
theorem next_sender_settings {s s' : Udp X M P R AD} {now : U64} {o : Option Usize}
    (run : Udp.next_sender_maybe_deferred mem s now = ok (o, s')) :
    UdpSettings s' = UdpSettings s ∧ s'.send_error = s.send_error := by
  obtain ⟨_, _, rfl⟩ := next_sender_maybe_deferred_writes mem run
  exact ⟨rfl, rfl⟩

/-- Nor does a socket's wait for an address. -/
theorem deferred_settings {s s' : Udp X M P R AD} {now : U64}
    (run : Udp.deferred_chosen mem s now = ok s') :
    UdpSettings s' = UdpSettings s ∧ s'.send_error = s.send_error := by
  obtain ⟨_, _, _, _, _, rfl⟩ | rfl := UdpEffect.deferred_chosen_run mem run <;> exact ⟨rfl, rfl⟩

private theorem unsendable_settings {s s' : Udp X M P R AD} {at_ : Usize} {now : U64} {r}
    (run : Udp.unsendable mem s at_ now = ok (r, s')) : UdpSettings s' = UdpSettings s := by
  cases unsendable_to_run mem run with
  | empty _ => rfl
  | deferred _ later => exact ((deferred_settings mem later).1 : _)
  | checked _ drop _ =>
    cases drop with
    | kept => rfl
    | dropped refused => exact (refuse_settings mem refused : _)

/-- One pull leaves the host's settings as they were. -/
theorem pull_settings {s s' : Udp X M P R AD} {now : U64} {p} (run : (UdpTakes mem).pull s now = ok (p, s')) :
    UdpSettings s' = UdpSettings s := by
  have picked {turn : Option Usize} {s1 : Udp X M P R AD} (next : NextTurn mem s now turn s1) :
      UdpSettings s1 = UdpSettings s := by
    cases next with
    | all => rfl
    | some_wait _ found => exact (next_sender_settings mem found).1
  cases pulls_of_pull mem run with
  | owed _ refill => exact (queue_failed_v6_settings mem refill : _)
  | idle _ turn => exact picked turn
  | empty _ turn => exact picked turn
  | ready _ turn => exact picked turn
  | judged _ turn _ _ verdict =>
    exact (unsendable_settings mem (unsendable_of_run mem verdict)).trans (picked turn)

end UdpLayerSim
