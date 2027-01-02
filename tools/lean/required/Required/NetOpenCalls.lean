import RestsOnFoundations
import NetProofs.Acceptance.AcceptByHand
import NetProofs.Acceptance.BindGrowsFixed
import NetProofs.Acceptance.BindGrowsWrong
import NetProofs.Acceptance.ConnectionsGrowWrong
import NetProofs.Acceptance.OpenCallsWrong
import NetProofs.Acceptance.OpenCallsWrongBind
import NetProofs.Acceptance.OpenCallsWrongPlaces
import NetProofs.Acceptance.OpenCallsWrongRefused
import NetProofs.Acceptance.OptionsWrong
import NetProofs.Lemmas.Calls.ListenRun
import NetProofs.Top.BindAnswers
import NetProofs.Top.BindGrows
import NetProofs.Top.BindOpens
import NetProofs.Top.BindRefuses
import NetProofs.Top.Calls.Accept
import NetProofs.Top.Calls.BindUdpRow
import NetProofs.Top.Calls.Close
import NetProofs.Top.Calls.Listen
import NetProofs.Top.Calls.OpenNames
import NetProofs.Top.ConnectionsGrow
import NetProofs.Top.ListenAnswers
import NetProofs.Top.ListenRefused
import NetProofs.Top.OpenAnswers
import NetProofs.Top.OpenCalls
import NetProofs.Top.OpenFull
import NetProofs.Top.OpenOptions
import NetProofs.Top.Options
import NetProofs.Top.RefusalsMeet
import NetProofs.Top.TcpFreed

/-! The release theorems on the calls of `net` that open a socket, take a connection and close, the steps of the
public trace each one is, the tag of every handle a program gets, and the wrong calls their statement refuses. Each
rests on Lean's foundations alone (`RestsOnFoundations`).

`NetAccept.open_calls_are_the_stacks` is the whole of `OpenCallsAreTheStacks`. -/

#rests_on_foundations
  NetAccept.open_calls_are_the_stacks
  NetAccept.native_options_meet
  NetAccept.native_runs_meet
  NetAccept.connections_grow
  NetAccept.memory_goes_back
  NetAccept.waiting_has_no_memory
  NetAccept.bind_udp_grows
  NetAccept.queues_go_back

#rests_on_foundations
  NetAccept.listen_listens
  NetAccept.listen_returns
  NetAccept.listen_freed
  NetAccept.listened
  NetAccept.connect_returns
  NetAccept.connect_draws_returns
  NetAccept.connect_full
  NetAccept.connect_freed
  NetAccept.connect_refuses
  NetAccept.bind_udp_returns
  NetAccept.bind_udp_binds
  NetAccept.bind_udp_gives_back
  NetAccept.bind_udp_refuses

#rests_on_foundations
  NetCalls.listen
  NetCalls.connect
  NetCalls.bind_udp
  NetCalls.accept
  NetCalls.close_stream
  NetCalls.close_udp
  NetCalls.close_bootstrap
  NetCalls.close_listener
  NetCalls.connect_names
  NetCalls.listen_names
  NetCalls.BindUdpCalls.names
  NetCalls.accept_stream
  NetCalls.accept_listener

#rests_on_foundations
  NetAccept.OptionsWrong.deafNagle_refuted
  NetAccept.OptionsWrong.forgets_refuted
  NetAccept.OptionsWrong.noDelay_refuted
  NetAccept.ownOptions_refuted
  NetAccept.ownDial_refuted
  NetAccept.alwaysCloses_refuted
  NetAccept.deafAccept_refuted
  NetAccept.noRow_refuted
  NetAccept.oneWaits_refuted
  NetAccept.elsewhere_refuted
  NetAccept.keepsRow_refuted
  NetAccept.owesReset_refuted
  NetAccept.takesAny_refuted
  NetAccept.noSyn_refuted
  NetAccept.misnamed_refuted
  NetAccept.zeroPort_refuted
  NetAccept.noBind_refuted
  NetAccept.misnamedBind_refuted
  NetAccept.zeroPortBind_refuted
  NetAccept.ownBind_refuted
  NetAccept.misdirects_refuted
  NetAccept.anyTcpRow_refuted
  NetAccept.anyUdpRow_refuted
  NetAccept.fewerRuns_refuted
  NetAccept.endsSocket_refuted
  NetAccept.dropsDatagrams_refuted
  NetAccept.listenDrops_refuted
  NetAccept.open_calls_real_use

#rests_on_foundations
  NetAccept.neverListens_refuted
  NetAccept.neverConnects_refuted
  NetAccept.neverRefills_refuted
  NetAccept.shrinks_refuted
  NetAccept.onHeaps_listen_refuted
  NetAccept.onHeaps_connect_refuted
  NetAccept.onHeaps_accept_refuted
  NetAccept.free_tcp_row
  NetAccept.by_hand_lacks
  NetAccept.neverAsks_refuted
  NetAccept.bindsOnHeaps_refuted
  NetAccept.free_udp_row
  NetAccept.full_without_request
