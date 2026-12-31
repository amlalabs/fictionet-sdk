import RestsOnFoundations
import SshEngine.Top.Slice
import SshEngine.Top.Strict
import SshEngine.Top.WindowRun
import StatementPin

#rests_on_foundations
  SshEngine.strict_send
  SshEngine.strict_run
  SshEngine.strict_run_slice
  SshEngine.window_run

/-! The pins of the packet order, over public calls and over the steps below them: for each file that has a part of its text, the hash of the definitions it rests on
there, outside the translation of the Rust. A change to one of them fails this file, and the new pin goes in with the commit that changes
the text. -/

/--
info: ReceiveBufferProofs.Core 11063985741010248738
SshEngine.Effect.Offers 6390063784589893122
SshEngine.Effect.Sending 18227195396706554079
SshEngine.Top.Run 6237887350821467399
SshEngine.Top.StrictRun 5907004010532140400
SshProtoSpec 11471469997423722527
SshStrictKex 7736051269588134380
-/
#guard_msgs in
#statement_pin SshEngine.strict_run

/--
info: ReceiveBufferProofs.Core 11063985741010248738
SshEngine.Effect.Offers 6390063784589893122
SshEngine.Effect.Sending 18227195396706554079
SshEngine.Top.Slice 14638262849455781414
SshEngine.Top.StrictRun 7635736097384974585
SshProtoSpec 11471469997423722527
SshStrictKex 7736051269588134380
-/
#guard_msgs in
#statement_pin SshEngine.strict_run_slice

/--
info: ReceiveBufferProofs.Core 11063985741010248738
SshEngine.Effect.Offers 6390063784589893122
SshEngine.Effect.Packets 2650677008746085205
SshEngine.Effect.Sending 15987867400876212657
SshEngine.Effect.Transport 4786185593460218860
SshEngine.Top.Strict 13327419124424875245
SshProtoSpec 14878306864579022292
SshStrictKex 3297991481943509698
-/
#guard_msgs in
#statement_pin SshEngine.strict_send

/-! The pins of a channel's window: how much the client may send, over public
calls. -/

/--
info: SshEngine.Top.StrictRun 7392996393854318244
SshEngine.Top.Window 7487493823473196420
SshEngine.Top.WindowRun 12140473490306526747
-/
#guard_msgs in
#statement_pin SshEngine.window_run
