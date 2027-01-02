import StackProofs.Top.Glue.PathsWait
import StackProofs.Top.Glue.PollEndWakeTcp
import StackProofs.Top.Glue.PollTcpAtMtu
import TcpLayer.Top.Calls.CallsRan
import StackProofs.Top.Glue.PollTcpSetsNoLimit
import StackProofs.Top.Glue.WaitsKept

/-! # The paths of the segments TCP put off still wait: a poll and the calls on a socket

TCP's part of the walk through a poll (`PathsWait.kept`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

private theorem PutOffUpToNow.carried {Q : stackOn! p.link p.ip → U64 → Option fictionet_layer_tcp.Owed → fictionet_proto_tcp.segment.Network → U8 → Prop}
    (untold : ∀ {a b t who network tos}, Q a t who network tos → Untold a b → Q b t who network tos) :
    WaitsCarried p (PutOffUpToNow p Q) where
  untold waits same := fun t past => (waits t (same.clock ▸ past)).weaker fun _ _ _ waits => untold waits same
  told waits run _ := fun _ _ => SegmentsPutOff.unblocked (waits 0#u64 (Nat.zero_le _)) run
  failed waits failed run _ := fun _ _ => (SegmentsPutOff.failed_v6 (waits 0#u64 (Nat.zero_le _)) failed).unblocked run
  sync waits run _ := fun _ _ => SegmentsPutOff.sync (waits 0#u64 (Nat.zero_le _)) run
  marks := id
  table waits same := fun t past => by unfold SegmentsPutOff; rw [same]; exact waits t past
  clock waits := fun t past => (waits t past).at_micros

/-- What each call on the sockets does to the segments TCP put off. The pull of the reports leaves none of an earlier time. -/
private theorem PathsWait.intake (p : PublicProfile) : WaitsIntake p (PathsMayWait p) (PathsWait p) where
  toWaitsCarried := PutOffUpToNow.carried WaitsNow.untold
  first := PutOffUpToNow.carried MayWait.untold
  before waits := fun t past => (waits t past).weaker fun _ _ _ => And.right
  arrive waits run := fun t past => SegmentsPutOff.arrive (waits t past) run
  learned waits run := fun t past => SegmentsPutOff.learned (waits t past) run
  pull waits run := fun t past => (lt_or_ge t.val _).elim (SegmentsPutOff.pulled (waits t past) run)
    fun now_ => (SegmentsPutOff.pull (waits t past) run).weaker fun _ _ _ => .intro now_
  textWaits waits run := fun t past => .held_text_waits p.storage.tcpLayer (waits t past) run
  finish waits _ run := fun t past => SegmentsPutOff.finish (waits t past) run

/-- What each call of a poll that sends does to them. -/
theorem PathsWait.kept (p : PublicProfile) : WaitsKept p (PathsMayWait p) (PathsWait p) where
  toWaitsIntake := PathsWait.intake p
  reported waits run := fun t past => SegmentsPutOff.reported (waits t past) run
  pulled waits run := by obtain ⟨_, _, _, -, -, rfl⟩ := udpPulled_ran run; exact waits
  runTimers := fun ⟨_, at_, synced, _⟩ waits run t past =>
    .run_timers p.storage.tcpLayer (waits t past) (at_.tcp_rel synced) run
  tcp here rest waits ran away := waits.tcp_step here rest.1 rest.2.routesNow ran away
  tcp_wrote here waits offered wrote := fun t past =>
    have put := TcpTop.PutOffOnly.prepare p.storage.tcpLayer (waits t past) offered
    have ⟨_, _, _, _, offers, _⟩ := here.tcp_offers offered put
    put.emit p.storage.tcpLayer offers wrote
  udp here _ waits ran away :=
    have ⟨_, hears⟩ := udp_step_sockets ran
    PathsWait.untold ((PathsWait.intake p).calls (by exact waits) hears)
      ((Untold.udp_step here.choose_spec.1.lower.ready ran).resolve_right away)
  udp_wrote _ waits _ _ := waits

#print axioms PathsWait.kept

end StackGlue.Poll
