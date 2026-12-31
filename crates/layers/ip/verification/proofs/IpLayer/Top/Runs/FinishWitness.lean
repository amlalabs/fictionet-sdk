import IpHostClassWitnesses
import IpLayer.Top.Runs.Finish

/-! A host that has the first of two fragments, seen through `ipNativeRouted_finishes_of_not_overdue`.
At its deadline the log is not finished and can still be finished by the events of `finishes`. No
call and no report of the link is one of them. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_ip
open IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open AuditR3Witnesses ClassWitnesses

set_option autoImplicit false

namespace IpLayerTop.FinishWitness

/-- The settings: an MTU of 1500 and a reassembly timeout of 60 seconds. -/
def settings : Config where
  gateway4 := 0#u32
  gateway6 := 0#u128
  hop_limit := 64#u8
  mtu := 1500#usize
  path_mtu_expiry_ms := (600000#u64, 600000#u64)
  reassembly_timeout_ms := 60000#u64
  any_ip := false
  loopback := false
  ipv4_id_key := Array.repeat 32#usize 0#u8

/-- 192.0.2.2/24. -/
def addresses : List Cidr4 := [⟨0xc0000202#u32, 24#u8⟩]

def noAddress6 : StartSix := ⟨⟨[], [], none, none⟩, 4, 4⟩

def start : IpEvolvedState where
  anyIp := false
  groups4 := []
  groups6 := []
  timeout4 := 60000#u64
  gateway4 := 0#u32
  addrs4 := addresses
  routes4 := []
  default4 := 0
  routes6 := []
  default6 := 0
  places6 := 4
  due := []
  q := { initState with timeout4 := 60000 }

/-- The first fragment came at 0, so the reassembly is due at 60000. -/
def waiting : Reassembly where
  first := 0
  deadline := 60000
  fragments := [piece4 frag4a]
  last := none
  zero := zeroIf4 (start.hostConfig settings) frag4a .unicast (piece4 frag4a)
  abandoned := false

def half : IpEvolvedState :=
  { start with q := { start.q with reasm := [(Host.key4 frag4a, waiting)] } }

def arrival : IpNativeRoutedEv := .evolved (.normal (.frag4 0 frag4a .unicast))

theorem waiting_open : ¬ ∃ n z, Finished waiting n z := not_finished_of_last_none waiting rfl

/-- Nothing but its timeout ends the reassembly. -/
theorem waiting_sound : IpLayerRuns.Sound waiting where
  ecn := ⟨2, by
    show ReassemblyEcn [piece4 frag4a] 2
    unfold ReassemblyEcn EcnReassembly piece4 frag4a frag4aHdr udp16Payload
    decide +kernel⟩
  within_known_end := fun _ _ _ none_ => by cases none_
  within_final_fragment := fun f inside final => by
    rw [List.mem_singleton.mp inside, frag4a_more] at final
    cases final

/-- The counters of Identifications, none used. -/
def counters : Ids4 := ⟨fun _ => (0, 0), 0, 0⟩

theorem start_reached : RoutedDrawsRun settings addresses [] [] noAddress6 (fun _ => True) counters [] start :=
  .start ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl,
    ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl⟩, trivial⟩ fun _ => rfl

theorem half_reached : RoutedDrawsRun settings addresses [] [] noAddress6 (fun _ => True) counters [arrival] half := by
  refine .snoc start_reached ⟨IpEvolvedStep.normal id _ (by intro h; cases h) ?_, IpEvolvedEv.noEnd4 rfl⟩ (.still rfl)
  have input := frag4a_input
  refine ⟨rfl, input.1, ⟨?_, ?_⟩, ?_, input.2.2.2, ⟨frag4a_aligned, frag4a_data⟩, waiting,
    .inl ⟨fun r inside => (List.not_mem_nil inside).elim, ⟨.inl rfl, fun _ _ inside => (List.not_mem_nil inside).elim⟩, ?_⟩, .inl ⟨waiting_open, rfl⟩⟩
  · unfold Clean4 optionsFault4 routeOpen4 frag4a frag4aHdr udp16Payload; decide +kernel
  · trivial
  · unfold Addressed4 frag4a frag4aHdr udp16Payload; decide +kernel
  · rw [frag4a_more]; rfl

theorem half_onTime : RoutedOnTimeLog settings addresses [] [] noAddress6 [arrival] :=
  ipNativeRouted_onTimeLog_snoc (l := []) (fun pre e post _ _ is => by simp at is) start_reached.runsAny
    fun _ _ ⟨_, _, inside, _⟩ => by cases inside

/-- At its deadline, 60000, the host still finishes the log with no call. -/
theorem half_finishes : ∃ ext,
    (∀ e ∈ ext, (ipNativeRoutedRfc settings addresses [] [] noAddress6).Own e ∧ e.finishes = true) ∧
      (ipNativeRoutedRfc settings addresses [] [] noAddress6).From 60000 ext ∧
      (ipNativeRoutedRfc settings addresses [] [] noAddress6).Finished ([arrival] ++ ext) :=
  ipNativeRouted_finishes_of_not_overdue (by decide) half_reached half_onTime rfl .nil ⟨[], rfl, fun _ inside => by cases inside⟩
    60000 fun ⟨_, _, inside, _, late⟩ => by
      cases List.mem_singleton.mp inside
      exact absurd late (by decide)

/-- Wrong: that it has nothing left to do. -/
theorem half_unfinished :
    ¬ (ipNativeRoutedRfc settings addresses [] [] noAddress6).Finished [arrival] := by
  rintro ⟨⟨st, run, _, _, none_, _⟩, _⟩
  have same := (ipNativeRoutedRuns_det (ipNativeRoutedRfcIds4_allowed run) half_reached.runsAny).2.2.2.2.1
  rw [none_] at same
  cases same

/-- Wrong: that the host may wait for a call that sets addresses, routes or a setting, or for a report
of the link that changes its IPv6 addresses. -/
theorem no_change_finishes (change : IpCommit) (setting : IpSettingEv) (ev : Whole.Ev) (addrs6 : Addresses6)
    (router : U128) (now : U64) (six : Whole.Six) :
    (IpNativeRoutedEv.evolved (.commit change)).finishes = false ∧
      (IpNativeRoutedEv.evolved (.setting setting)).finishes = false ∧
      (IpNativeRoutedEv.evolved (.configuredReconfig6 ev addrs6 router now six)).finishes = false :=
  ⟨rfl, rfl, rfl⟩

#print axioms half_finishes
#print axioms half_unfinished

end IpLayerTop.FinishWitness
