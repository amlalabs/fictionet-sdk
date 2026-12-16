import RestsOnFoundations
import StackProofs.Top.Glue.PollBareIpLoopbackOwnedSend
import StackProofs.Top.Glue.PollPublicFullRangeEmptyRoutes
import StackProofs.Top.HeadlineJoin
import StackProofs.Top.HeadlineJoinConcrete

/-! The release theorems of the library `stack`: each rests on Lean's
foundations alone (`RestsOnFoundations`). -/

#rests_on_foundations
  StackHeadlineJoin.stack_reach_joined_open_api
  StackHeadlineJoin.iface_reach_joined_open_api_borrowed
  StackHeadlineJoin.stack_reach_joined_open_api_borrowed
  StackHeadlineJoin.iface_reach_joined_open_api_vec
  StackHeadlineJoin.stack_reach_joined_open_api_vec

#rests_on_foundations
  StackGlue.Poll.public_full_range_empty_routes_poll_sequence_native_tx
  StackGlue.Poll.public_full_range_empty_routes_poll_sequence_exact_tx
  StackGlue.Poll.public_full_range_empty_routes_interleaved_then_poll_native_tx
  StackGlue.Poll.public_full_range_empty_routes_interleaved_then_poll_exact_tx
  StackGlue.Poll.bare_ip_loopback_owned_udp_exchange
