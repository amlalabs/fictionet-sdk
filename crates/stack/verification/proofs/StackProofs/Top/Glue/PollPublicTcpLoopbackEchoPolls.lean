import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoSpec
import StackProofs.Lemmas.StandardMessages

/-! # Constructive bare-IP loopback TCP echo poll execution

Proves Statement 1 (`bare_ip_loopback_tcp_echo_from_established`) and its
intermediate `recv_slice` counterpart
(`bare_ip_loopback_tcp_server_recv_slice_counterpart`) over real
`InterfaceOf.poll` calls for both two-row (`handoffFullUnarmed`) and three-row
(`handoffWithRearm`) fixtures. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv TcpLayerTopDataRing

set_option autoImplicit false

