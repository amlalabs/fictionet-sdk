import StackProofs.Top.Glue.PathsWait
import StackProofs.Top.Glue.PollTcpHostRan
import StackProofs.Top.Glue.PollTcpSetsNoLimit
import StackProofs.Top.Glue.WaitsKept

/-! # The paths of the segments TCP put off still wait: a poll and the calls on a socket

TCP's part of the walk through a poll (`PathsWait.kept`), and the calls of the application on TCP's table. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

private theorem PathsWait.carried (p : PublicProfile) : WaitsCarried p (PathsWait p) where
  untold := PathsWait.untold
  told waits run _ := SegmentsPutOff.unblocked waits run
  failed waits failed run _ := (SegmentsPutOff.failed_v6 waits failed).unblocked run
  sync waits run _ := SegmentsPutOff.sync waits run
  count := id
  table waits same := by unfold PathsWait SegmentsPutOff; rw [same]; exact waits

/-- What each call on the sockets does to the segments TCP put off. -/
theorem PathsWait.kept (p : PublicProfile) : WaitsKept p (PathsWait p) (PathsWait p) where
  toWaitsCarried := .carried p
  first := .carried p
  before := id
  arrive waits run := SegmentsPutOff.arrive waits run
  learned waits run := SegmentsPutOff.learned waits run
  pull waits run := SegmentsPutOff.pull waits run
  pulled waits run := by obtain ⟨_, _, _, -, -, rfl⟩ := udpPulled_ran run; exact waits
  textWaits waits run := .held_text_waits p.storage.tcpLayer waits run
  runTimers waits run := .run_timers p.storage.tcpLayer waits run
  finish waits run := SegmentsPutOff.finish waits run
  tcp here rest waits ran := waits.tcp_step here rest.1 rest.2 ran
  udp here _ waits ran := by
    unfold PathsWait SegmentsPutOff
    rw [udp_step_keeps_tcp _ _ _ _ ran]
    exact waits.untold (.udp_step here.choose_spec.1.lower.ready ran)

/-- The calls of the application on TCP's table put nothing off, where none offers ECN. -/
theorem TcpHostRan.keeps_put_off {t : Nat} {Q : fictionet_proto_tcp.segment.Network → U8 → Prop} {mem laws deviceMtu opens now}
    {host last : fictionet_layer_tcp.Tcp p.TM p.TB p.TG p.TC p.TO} {calls config key cookieKey log events}
    (ran : TcpHostRan mem laws deviceMtu opens now host calls last)
    (live : TcpLayerTopJoin.OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu host log events)
    (options : ∀ {nm setting data answer}, (.inl (.Set nm setting, data), answer) ∈ calls → OfOptions setting)
    (put : TcpTop.PutOffOnly mem t Q host) : TcpTop.PutOffOnly mem t Q last := by
  induction ran generalizing log events with
  | nil => exact put
  | call admitted _ ran _ ih =>
    obtain ⟨_, _, _, native, after, -⟩ :=
      (TcpLayerTopJoin.tcp_meets_open_resolution_with_settle (laws := laws) (config := config) (key := key)
        (cookieKey := cookieKey)).call now _ admitted live
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans native)
    exact ih after (fun set => options (.tail _ set))
      (put.call laws live.1 ran fun _ is ⟨_, set⟩ => by subst is; exact options (setting := .Ecn true) (by rw [← set]; exact .head _))
  | rows same _ ih => exact ih (openResolutionRelWithSettle_of_rowsAgree same live) options (put.of_rows_agree same)
  | room held _ ih => exact ih (live.of_rowsHeld held) options (put.of_rows_held laws held)
  | sent place owned ran written _ ih =>
    obtain ⟨_, after, -⟩ := TcpLayerTopJoin.send_in_place_open _ _ live place owned ran written
    exact ih after (fun set => options (.tail _ set)) (put.send_in_place laws place ran)
  | received place owned some_ held consumed _ ih =>
    obtain ⟨_, after, -⟩ := TcpLayerTopJoin.consume_in_place_open _ live _ place owned some_ held consumed
    exact ih after (fun set => options (.tail _ set)) (put.consume_in_place laws place consumed)

#print axioms PathsWait.kept
#print axioms TcpHostRan.keeps_put_off

end StackGlue.Poll
