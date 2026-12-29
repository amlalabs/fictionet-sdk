import NetProofs.Top.ConnectAnswers
import NetProofs.Top.ListenAnswers
import NetProofs.Top.OpenAnswers
import NetProofs.Top.OpenOptions
import NetProofs.Top.RefusedConnect

/-! # What the calls that open a socket answer

`native_opens_meet` is the second part of `OpenCallsMeet`, for the calls that run. -/

open NetCalls

set_option autoImplicit false

namespace NetAccept

theorem native_opens_meet : OpensMeet nativeOpens where
  listens := listen_with_listens
  listenRefuses := listen_with_refuses
  connects := connect_with_connects
  connectRefuses := connect_with_refuses
  connectLeaves := connect_with_leaves
  binds := bind_udp_with_binds
  bindRefuses := bind_udp_with_refuses_option
  connectNoPort := connect_with_no_port
  bindNoPort := bind_udp_with_no_port
  listenReturns := listen_with_returns
  connectReturns := connect_with_returns
  connectDrawsReturns := connect_with_draws_returns
  bindReturns := bind_udp_with_returns

#print axioms native_opens_meet

end NetAccept
