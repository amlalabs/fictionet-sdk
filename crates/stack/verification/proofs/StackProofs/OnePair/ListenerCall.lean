import StackProofs.OnePair.DialNumbers
import StackProofs.OnePair.ListenerNumbers
import StackProofs.Top.Glue.PollTcpListenerNumbers

/-! # A call on a listener keeps the numbers of a program's connections

It brings no segment and sends none, so no SYN comes on record in it and no number is chosen. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls (NoneDown NoneHeard belows)
open TcpLayerTopJoin (project)
open TcpProtoSpec.HostForm (subLog)
open TcpProtoSpec.HostCalls (toHostLog)
open TcpTop (DialClock Heard)

set_option autoImplicit false

namespace StackAccept.OnePair

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {i : p.Iface} {ss ss' : p.Sockets} {g told : Program} {r more : Records}
  {step : Step} {D : Type} {driver : device.Device D} {dev left : D} {done : List Step} {states : List (Program × Records)}

local notation "Mem" => p.tcp.fictionet_layer_tcpmemoryMemoryInst

/-- Such a call takes nothing from IP and gives it nothing. -/
private theorem nothing_passed (calls : CallsOnly more) : NoneHeard more.tcpEvents ∧ NoneDown more.tcpEvents :=
  ⟨fun _ here => (calls _ here).elim nofun nofun, fun _ here => (calls _ here).elim nofun nofun⟩

/-- TCP's state with its log, where it stands between two calls. -/
private theorem related (stands : Stands codeOffsets s n i ss g r) : TcpTop.TcpRel Mem p.storage.tcpLayer s.tcp s.tcpKey s.cookieKey
    s.mtu (tcpAtMtu ss.tcp.host s.mtu) r.tcpLog r.tcpEvents :=
  have ⟨_, _, stood⟩ := stands
  tcpRel_of_reached stood.with_.reached stood.with_.records stood.with_.holds

variable (stands : Stands codeOffsets s n i ss g r) (call : PublicCall (p.on driver) ⟨i, dev, ss⟩ ⟨i, left, ss'⟩)
  (one : call.onListener = true) (on : onListener step.call = true) (ran : ListenerTold s n i g r step ss ss' told more)
  (last : states[done.length]? = some (g, r))
include stands call one ran last

include on in
theorem DialsHeld.listener {after : Program} (dials : DialsHeld s (DialClock Mem ss.tcp.host) done states r)
    (long : states.length = done.length + 1) :
    DialsHeld s (DialClock Mem ss'.tcp.host) (done ++ [step]) (states ++ [(after, r.and more)]) (r.and more) := by
  have ⟨_, _, stood⟩ := stands
  refine dials.step long last (fun _ _ _ connects => ?_) (fun dialled clock => ?_) fun _ _ syn => ?_
  · rw [connects] at on
    cases on
  · rw [(quiet_of_listener on).2.1, ite_eq_right Bool.false_ne_true, Option.or_none]
    exact (stood.on driver dev).with_.reached.dial_clock_of_listener call one (stood.with_.records.tcpLog ▸ dialled) clock
  · exact (TcpTop.no_syn_of_quiet (related stands) (related ran.along.stands) (nothing_passed ran.along.calls).2 syn).elim

theorem ListenersHeld.listener {after : Program} (trail : Trail codeOffsets s done states)
    (held : ListenersHeld s ss.tcp.host done states r) :
    ListenersHeld s ss'.tcp.host (done ++ [step]) (states ++ [(after, r.and more)]) (r.and more) := by
  have before := related stands
  have after := related ran.along.stands
  have ⟨deaf, quiet⟩ := nothing_passed ran.along.calls
  refine held.step trail last (fun {nm _ _ _} inside is => ?_) fun plain _ numbered => ?_
  · have few := TcpTop.heard_in_call before.1.below after.1 nm
    rw [show belows more.tcpEvents = [] from List.filterMap_eq_nil_iff.mpr fun x here => by
      cases x <;> first | rfl | exact (deaf _ here).elim, List.countP_nil, Nat.le_zero, List.countP_eq_zero] at few
    exact (few _ inside (by simp [is, Heard])).elim
  · have steps := (call.listener_steps one .any trivial fun _ _ => trivial).1
    have numbered := (steps.numbered (p := p.on driver) before ⟨numbered.rows, numbered.sent⟩).grows plain before.1 after deaf quiet
    exact ⟨numbered.rows, numbered.sent⟩

end StackAccept.OnePair
