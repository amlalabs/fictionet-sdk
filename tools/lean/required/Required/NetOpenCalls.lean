import RestsOnFoundations
import NetProofs.Top.Calls.BindUdpRow
import NetProofs.Top.Calls.OpenNames
import NetProofs.Top.ListenAnswers
import NetProofs.Top.OpenAnswers
import NetProofs.Top.OpenCalls
import NetProofs.Top.OpenFull
import NetProofs.Top.OpenOptions
import NetProofs.Top.OpenRefusals
import NetProofs.Top.Options
import NetProofs.Acceptance.OpenCallsWrong
import NetProofs.Acceptance.OpenCallsWrongRefused
import NetProofs.Acceptance.OptionsWrong

/-! The release theorems on the calls of `net` that open a socket, take a connection and close, the steps of the
public trace each one is, the tag of every handle a program gets, and the wrong calls their statement refuses. Each
rests on Lean's foundations alone (`RestsOnFoundations`).

`NetAccept.OpenCallsAreTheStacks` is not here. Of its three parts the first, what each call runs, is proved whole. Of
the second, `OpensMeet`, the clauses `listens`, `connectRefuses`, `binds`, `bindRefuses`, `listenReturns`,
`connectReturns`, `connectDrawsReturns` and `bindReturns` are, and of the third, `RefusalsMeet`, `bindUdp` and the second half of `listen` and of `connect`:
`Full` is answered only when no row is free. Not proved: `listenRefuses`, `connects` (a connect to an IPv4 remote
without a way to it is taken), and the first half of `listen` and of `connect` of `RefusalsMeet`, what a refusal other
than `Full` leaves. -/

#rests_on_foundations
  NetAccept.native_options_meet
  NetAccept.native_runs_meet
  NetAccept.listen_with_listens
  NetAccept.listen_with_returns
  NetAccept.connect_with_returns
  NetAccept.connect_with_draws_returns
  NetAccept.bind_udp_with_returns
  NetAccept.bind_udp_with_binds
  NetAccept.bind_udp_with_refuses
  NetAccept.listen_with_full
  NetAccept.connect_with_full
  NetAccept.connect_with_refuses
  NetAccept.bind_udp_with_refuses_option
  NetCalls.listen_with
  NetCalls.connect_with
  NetCalls.bind_udp_with
  NetCalls.accept
  NetCalls.close_stream
  NetCalls.close_udp
  NetCalls.close_bootstrap
  NetCalls.close_listener_none
  NetCalls.close_listener_some
  NetCalls.listen_with_names
  NetCalls.connect_with_names
  NetCalls.bind_udp_with_names
  NetCalls.accept_stream
  NetCalls.accept_listener
  NetAccept.OptionsWrong.deafNagle_refuted
  NetAccept.OptionsWrong.forgets_refuted
  NetAccept.OptionsWrong.noDelay_refuted
  NetAccept.ownOptions_refuted
  NetAccept.alwaysCloses_refuted
  NetAccept.deafAccept_refuted
  NetAccept.noRow_refuted
  NetAccept.elsewhere_refuted
  NetAccept.keepsRow_refuted
  NetAccept.owesReset_refuted
  NetAccept.noSyn_refuted
  NetAccept.endsSocket_refuted
  NetAccept.dropsDatagrams_refuted
  NetAccept.misnamed_refuted
  NetAccept.noBind_refuted
  NetAccept.misnamedBind_refuted
