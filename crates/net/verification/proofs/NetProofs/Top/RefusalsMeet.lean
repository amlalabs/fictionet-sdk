import NetProofs.Top.ListenRefused
import NetProofs.Top.OpenCalls
import NetProofs.Top.OpenFull
import NetProofs.Top.OpensMeet
import NetProofs.Top.TcpFreed

/-! # The calls that open a socket, take a connection and close are the stack's

`native_refusals_meet` is the third part of `OpenCallsMeet`, for the calls that run, and `open_calls_are_the_stacks` the
whole. -/

set_option autoImplicit false

namespace NetAccept

theorem native_refusals_meet : RefusalsMeet nativeOpens where
  listen := listen_freed
  connect reached converted ran :=
    have ⟨unasked, freed⟩ := connect_freed reached converted ran; ⟨unasked, freed, connect_full reached ran⟩
  bindUdp := bind_udp_gives_back

theorem open_calls_are_the_stacks : OpenCallsAreTheStacks := ⟨native_runs_meet, native_opens_meet, native_refusals_meet⟩

end NetAccept
