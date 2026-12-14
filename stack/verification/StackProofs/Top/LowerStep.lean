import StackProofs.Effect.Tx.PrepareLowerIdle
import StackProofs.Effect.Tx.PrepareLowerRetry

/-! # The stack's lower step against the Link-IP chain

The fused `tx::Stack::prepare_lower` agrees with core's join of Link and IP
when both are idle (`StackDriven.Prepare.prepare_lower_idle`,
`prepare_lower_quiet_chain`) and when the Link answers an IP offer later or
never (`prepare_lower_ip_deferred`, `prepare_lower_ip_refused`); with
`StackDriven.Prepare.prepare_lower_link_now` and `prepare_lower_ip_now`
(`Effect/Tx/PrepareLower.lean`) these cover every branch. -/
