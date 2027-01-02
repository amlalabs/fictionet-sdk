import RestsOnFoundations
import StackProofs.Acceptance.SizesRefused
import StackProofs.Acceptance.WrongListening
import StackProofs.OnePair.Delivers
import StackProofs.Top.Accept.Final
import StackProofs.Top.Accept.SendsWhatFits
import StackProofs.Top.Glue.ListenerMinted
import StackProofs.Top.Glue.PollBareIpLoopbackOwnedSend
import StackProofs.Top.Glue.PollNetTrace
import StackProofs.Top.Glue.PollNetTraceLoopbackExchange
import StackProofs.Top.Glue.PollNetTraceOwnedLoopbackExchange
import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleRuns
import StackProofs.Top.Glue.PollReturnsLoopback
import StackProofs.Top.HeadlineJoin
import StackProofs.Top.HeadlineJoinConcrete

/-! The release theorems of the library `stack`: each rests on Lean's
foundations alone (`RestsOnFoundations`). The first is the final theorem, the
whole stack as a program runs it (`StackAccept.ProgramMeetsRfc`), with the form of
it that the proof reaches first. The next is for one connection between two hosts:
what one program reads is the start of what the other wrote. Then `sendsWhatFits`: a
send takes what the status before it had room for. And `Crossed.size_refused`: each size
that a connection's log has as refused is one that IP refused. -/

#rests_on_foundations
  StackAccept.programMeetsRfc
  StackAccept.runMeetsRfc

#rests_on_foundations
  StackAccept.OnePair.pairDelivers

#rests_on_foundations
  StackAccept.sendsWhatFits
  StackAccept.Crossed.size_refused

#rests_on_foundations
  StackHeadlineJoin.stack_reach_joined_open_api
  StackHeadlineJoin.iface_reach_joined_open_api_borrowed
  StackHeadlineJoin.stack_reach_joined_open_api_borrowed
  StackHeadlineJoin.iface_reach_joined_open_api_vec
  StackHeadlineJoin.stack_reach_joined_open_api_vec

#rests_on_foundations
  StackGlue.Poll.bare_ip_loopback_owned_udp_exchange

#rests_on_foundations
  StackGlue.Poll.public_net_trace_correspondence
  StackGlue.Poll.loopback_exchange_runs
  StackGlue.Poll.loopback_exchange_device
  StackGlue.Poll.owned_loopback_exchange_runs
  StackGlue.Poll.owned_loopback_exchange_device
  StackGlue.Poll.TcpLoopback.tcp_loopback_full_runs
  StackGlue.Poll.TcpLoopback.tcp_loopback_rearmed_runs

#rests_on_foundations
  StackGlue.Poll.public_net_calls_return
  StackGlue.Poll.listener_minted
  StackAccept.accepts_nothing_wrong
  StackGlue.Poll.loopback_poll_returns
