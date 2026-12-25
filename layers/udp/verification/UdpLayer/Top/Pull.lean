import UdpLayer.Effect.PullSettings

/-! # What a pull leaves as it was

`pull` hands up one thing UDP owes its user. It keeps what the host set (`HostKept`). One that hands
up nothing found no refusal owed and leaves none, and changes nothing at all when the datagram whose
turn it is can go. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp
open UdpLayerSim

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

local notation "UdpTakes" =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple

/-- `s'` has the sources, addresses, size limits and path lesson of `s`. -/
structure HostKept (s s' : Udp X M P R AD) : Prop where
  source4 : s'.source4 = s.source4
  source6 : s'.source6 = s.source6
  addresses : s'.addresses = s.addresses
  size4 : s'.size4_max = s.size4_max
  size6 : s'.size6_max = s.size6_max
  tooBig : s'.too_big = s.too_big

theorem HostKept.sizes {s s' : Udp X M P R AD} (kept : HostKept s s') :
    (s'.size4_max, s'.size6_max) = (s.size4_max, s.size6_max) := by rw [kept.size4, kept.size6]

private theorem HostKept.of_settings {s s' : Udp X M P R AD} (same : UdpSettings s' = UdpSettings s) :
    HostKept s s' := by
  simp only [UdpSettings, Prod.mk.injEq] at same
  obtain ⟨source4, source6, addresses, size4, size6, tooBig⟩ := same
  exact { source4, source6, addresses, size4, size6, tooBig }

/-- A pull keeps what the host set. -/
theorem udp_pull_keeps_host {s s' : Udp X M P R AD} {now : U64} {p}
    (run : (UdpTakes mem).pull s now = ok (p, s')) : HostKept s s' :=
  .of_settings (pull_settings mem run)

/-- So does the news that a neighbor lookup failed. -/
theorem udp_failed_v6_keeps_host {s s' : Udp X M P R AD} {now hop : U64}
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6 mem s now hop = ok s') :
    HostKept s s' :=
  .of_settings (failed_v6_settings mem run)

/-- A pull that answers `Nothing` found no SEND error owed and leaves none. -/
theorem udp_pull_nothing_no_error {s s' : Udp X M P R AD} {now : U64}
    (run : (UdpTakes mem).pull s now = ok (.Nothing, s')) : s.send_error = none ∧ s'.send_error = none := by
  have picked {turn : Option Usize} {s1 : Udp X M P R AD} (next : NextTurn mem s now turn s1) :
      s1.send_error = s.send_error := by
    cases next with
    | all => rfl
    | some_wait _ found => exact (next_sender_settings mem found).2
  generalize answer : fictionet_core.layer.Pulled.Nothing = p at run
  cases pulls_of_pull mem run with
  | owed => cases answer
  | idle free turn => exact ⟨free, (picked turn).trans free⟩
  | empty free turn => exact ⟨free, (picked turn).trans free⟩
  | ready free turn => exact ⟨free, (picked turn).trans free⟩
  | judged free turn _ _ verdict =>
    refine ⟨free, ?_⟩
    cases verdict with
    | empty _ => exact (picked turn).trans free
    | deferred _ wait => exact (deferred_settings mem wait).2.trans ((picked turn).trans free)
    | checked _ drop _ =>
      cases drop with
      | kept => exact (picked turn).trans free
      | dropped _ => simp [answerOf] at answer

/-- A pull hands up no ICMP message. Those come up as they arrive. -/
theorem udp_pull_no_icmp {s s' : Udp X M P R AD} {now : U64} {row sent error}
    (run : (UdpTakes mem).pull s now = ok (.Up (.Icmp row sent error), s')) : False := by
  generalize answer : fictionet_core.layer.Pulled.Up _ = pulled at run
  cases pulls_of_pull mem run with
  | judged _ _ _ _ verdict =>
    cases verdict with
    | checked => unfold answerOf at answer; split at answer <;> cases answer
    | _ => cases answer
  | _ => cases answer

/-- With no refusal owed and no socket waiting, a pull changes nothing while the next datagram can go
from its own source. -/
theorem udp_pull_sendable {s : Udp X M P R AD} {at_ : Usize} {m : Meta} (now : U64)
    (free : s.send_error = none) (awake : s.deferred_at = core.num.U64.MAX)
    (turn : Udp.next_sender mem s = ok (some at_)) (head : Udp.first mem s at_ = ok (some m))
    (source : unspecified_source mem m s.bootstrap = ok false) (sendable : Udp.sendable mem s m = ok true) :
    (UdpTakes mem).pull s now = ok (.Nothing, s) :=
  pull_of_pulls mem (.ready free (.all awake turn) head (.sourced source sendable))

#print axioms udp_pull_keeps_host
#print axioms udp_failed_v6_keeps_host
#print axioms udp_pull_nothing_no_error
#print axioms udp_pull_no_icmp
#print axioms udp_pull_sendable

end UdpLayerTop
