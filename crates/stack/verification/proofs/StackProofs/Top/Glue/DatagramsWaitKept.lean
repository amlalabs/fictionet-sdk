import StackProofs.Effect.Sockets.PullTransports
import StackProofs.Top.Glue.DatagramsWait
import StackProofs.Top.Glue.PollRankUdpFrame
import StackProofs.Top.Glue.WaitsKept

/-! # The paths of the datagrams UDP put off still wait, through a poll

UDP's part of the walk through a poll (`DatagramsWait.kept`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_core.addresses fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

private theorem EachPutOff.carried {Q : stackOn! p.link p.ip → U64 → Address → Address → U8 → Prop}
    (untold : ∀ {a b t source destination tos}, Q a t source destination tos → Untold a b → Q b t source destination tos) :
    WaitsCarried p (EachPutOff p Q) where
  untold waits same := waits.weaker (untold · same)
  told waits run _ := fun _ => (waits 0#u64).unblocked run
  failed waits failed run _ := fun _ => (waits 0#u64).failed_v6 failed run
  sync waits run _ := fun _ => (waits 0#u64).sync run
  marks := id
  table waits _ := waits
  clock := id

/-- What each call of a poll does to the datagrams UDP put off. Until UDP is asked for its reports, some may have been put
off before. -/
private theorem DatagramsWait.intake (p : PublicProfile) : WaitsIntake p (DatagramsMayWait p) (DatagramsWait p) where
  toWaitsCarried := EachPutOff.carried DatagramWaitsNow.untold
  first := EachPutOff.carried DatagramMayWait.untold
  before waits := waits.weaker DatagramWaitsNow.may
  arrive waits run := fun t => (waits t).arrive run
  learned waits run := fun t => (waits t).learned run
  pull waits run := fun t => (DatagramsPutOff.pull waits run t).weaker fun _ _ _ ⟨now_, waits⟩ => ⟨now_.symm, waits.2 now_.symm⟩
  textWaits waits _ := waits
  finish waits table run := fun t => (waits t).finish table run

/-- What each call of a poll that sends does to them. -/
theorem DatagramsWait.kept (p : PublicProfile) : WaitsKept p (DatagramsMayWait p) (DatagramsWait p) where
  toWaitsIntake := DatagramsWait.intake p
  reported waits run := by obtain ⟨_, _, _, rfl⟩ := StackEffect.socketSet_pull_tcp_iff.mp run; exact waits
  pulled waits run := by
    obtain ⟨_, _, _, -, pulled, rfl⟩ := udpPulled_ran run
    exact fun t => ((waits t).pull_all pulled).weaker fun _ _ _ => And.right
  runTimers _ waits _ := waits
  tcp here _ waits ran away :=
    have ⟨_, hears⟩ := tcp_step_sockets ran
    ((DatagramsWait.intake p).calls (by exact waits) hears).weaker
      (·.untold ((Untold.tcp_step here.choose_spec.1.lower.ready ran).resolve_right away))
  tcp_wrote _ waits _ _ := waits
  udp here rest waits ran away := waits.udp_step here rest.1 rest.2.routesNow ran away
  udp_wrote _ waits offered wrote := waits.wrote offered wrote

#print axioms DatagramsWait.kept

end StackGlue.Poll
