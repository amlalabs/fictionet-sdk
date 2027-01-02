import StackProofs.Top.Glue.PollPublicPollJoinStackClock
import StackProofs.Top.Glue.PollPublicPollJoinStackAcquiring
import StackProofs.Top.Glue.PollPublicPollJoinBetween
import StackProofs.Top.Glue.PollPublicPollJoinInside
import StackProofs.Top.Glue.PollPublicPollJoinStackLower
import StackProofs.Top.Glue.PollPublicPollJoinRoutesLaw
import StackProofs.Top.Glue.PollPublicPollJoinRxFrame
import StackProofs.Top.Glue.PollPublicPollJoinPullPhase
import StackProofs.Top.Glue.PollPublicPollJoinLookups
import StackProofs.Top.Glue.PollPublicPollJoinPlace
import StackProofs.Top.Glue.PollPublicPollJoinSocketsBootstrapRead
import StackProofs.Top.Glue.PollPublicPollJoinSocketsFinish
import StackProofs.Top.Glue.PollPublicPollJoinSocketsFull
import StackProofs.Top.Glue.PollPublicPollJoinSocketsPull
import StackProofs.Top.Glue.PollPublicPollJoinSocketsSlowSync
import StackProofs.Top.Glue.PollPublicPollJoinSocketsSweep
import StackProofs.Top.Glue.PollPublicPollJoinTurnPlaced
import StackProofs.Top.Glue.PollPublicPollJoinUdpLawful
import StackProofs.Top.Glue.PollPublicPollJoinIpClosed

/-! # The laws of the native steps of a poll, put together

The theorem has no premise: IP meets its law with the book of the control messages it owes
(`public_ip_law`), and UDP meets its own (`public_udp_lawful_since`). -/

set_option autoImplicit false

namespace StackGlue.Poll

theorem public_poll_step_laws (p : PublicProfile) : PublicPollStepLaws p where
  clock := public_clock_law p
  routes := public_routes_law p
  slowSync := public_slow_sync_law p
  bootstrapRead := public_bootstrap_read_law p
  acquiring := public_acquiring_law p
  frame := public_frame_law p (public_ip_law p)
  pullPhase := public_pull_phase_law (public_ip_law p)
  lowerStep := public_lower_step_law (public_ip_law p)
  inside := public_inside_law
  between := public_between_law p
  tcpStep := @public_tcp_step_law p (public_ip_law p) (public_udp_lawful_since p)
  udpStep := @public_udp_step_law p (public_ip_law p) (public_udp_lawful_since p)
  udpPull := public_udp_pull_law p
  place := public_place_law p
  lookups := public_lookups_law p
  textWaits := public_text_waits_law p
  runTimers := public_run_timers_law p
  sweep := public_sweep_law p
  finishPoll := public_finish_poll_law p

#print axioms public_poll_step_laws

end StackGlue.Poll
