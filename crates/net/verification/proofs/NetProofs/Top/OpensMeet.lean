import NetProofs.Top.BindAnswers
import NetProofs.Top.BindOpens
import NetProofs.Top.BindRefuses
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
  listens := listen_listens
  listenRefuses := listen_refuses
  listenLeaves := listen_leaves
  connects := connect_connects
  connectRefuses := connect_refuses
  connectLeaves := connect_leaves
  binds := bind_udp_binds
  bindRefuses := bind_udp_refuses
  bindLeaves := bind_udp_leaves
  connectNoPort := connect_no_port
  bindNoPort := bind_udp_no_port
  listenReturns := listen_returns
  connectReturns := connect_returns
  connectDrawsReturns := connect_draws_returns
  bindReturns := bind_udp_returns

#print axioms native_opens_meet

end NetAccept
