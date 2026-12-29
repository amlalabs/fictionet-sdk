import StackProofs.Acceptance.OnMemory
import LinkLayer.Top.Called
import LinkLayer.Top.StationKept
import FictionetLayerLink.Groups.Link_takes_known

/-! # What the calls a poll makes of the link keep

`P t link` is a fact of the link while the stack's clock is `t`, the time the stack gives in each call. `LinkSends P`:
each call the stack makes of its link outside a setting and a frame's arrival leaves `P` true; `LinkKeeps P`: an arrival
does too; `LinkKeepsAll P`: the settings of a program do too. `LinkSendKeeps P` says it of the calls a transport makes to send, `LinkDrains P` of the ones a
lower step makes. `LinkSendLeads first P Q` says of the calls to send that they lead from `P` to `Q`. The walks through the native code (`PollPublicReachedSettingsLinkSend`, `PollPublicReachedSettingsLinkPolls`)
are stated once, for every such `P`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- The calls a transport makes of the link to send leave `P` true. -/
structure LinkSendKeeps (P : U64 → lm.State → Prop) : Prop where
  want {s now request s'} (before : P now s) (ran : lm.layer.want s now request = ok s') : P now s'
  send_to {s now request answer s'} (before : P now s) (ran : Link.send_to lm.mem s request = ok (answer, s')) : P now s'
  wrap_resolved {s now request mac out s' out'} (before : P now s)
    (ran : Link.wrap_resolved lm.mem s now request mac out = ok (s', out')) : P now s'

/-- The calls a transport makes of the link to send lead from `P` to `Q`: a lookup is the last of them. With `first` the
lookup takes the place of no known neighbor. -/
structure LinkSendLeads (first : Prop) (P Q : U64 → lm.State → Prop) : Prop where
  none {s now} (before : P now s) : Q now s
  want {s now request s'} (before : P now s) (unknown : first → Link.takes_known lm.mem s request.next_hop = ok false)
    (ran : lm.layer.want s now request = ok s') : Q now s'
  send_to {s now request answer s'} (before : P now s) (ran : Link.send_to lm.mem s request = ok (answer, s')) : P now s'
  wrap_resolved {s now request mac out s' out'} (before : P now s)
    (ran : Link.wrap_resolved lm.mem s now request mac out = ok (s', out')) : P now s'

theorem LinkSendKeeps.leads {P : U64 → lm.State → Prop} (keeps : LinkSendKeeps P) : LinkSendLeads False P P :=
  ⟨id, fun before _ => keeps.want before, keeps.send_to, keeps.wrap_resolved⟩

/-- The calls a lower step makes of the link leave `P` true. -/
structure LinkDrains (P : U64 → lm.State → Prop) : Prop where
  advance {s now s'} (before : P now s) (ran : Link.advance lm.mem s now = ok s') : P now s'
  prepare {s now answer s'} (before : P now s) (ran : lm.layer.prepare s now = ok (answer, s')) : P now s'
  emit {s now out s' out'} (before : P now s) (ran : lm.layer.emit s now out = ok (s', out')) : P now s'
  want_retry {s now request answer s'} (before : P now s)
    (ran : lm.layer.want_retry s now request = ok (answer, s')) : P now s'
  header {s now request answer s'} (before : P now s) (ran : lm.layer.header s request = ok (answer, s')) : P now s'
  wrap {s now request out s' out'} (before : P now s) (ran : lm.layer.wrap s now request out = ok (s', out')) : P now s'

/-- The calls a poll makes of the link once its frames were received leave `P` true. -/
structure LinkSends (P : U64 → lm.State → Prop) : Prop extends LinkSendKeeps P, LinkDrains P where
  pull {s now answer s'} (before : P now s) (ran : lm.takes.pull s now = ok (answer, s')) : P now s'

/-- The calls a poll makes of the link, a configuration apart, leave `P` true. -/
structure LinkKeeps (P : U64 → lm.State → Prop) : Prop extends LinkSends P where
  arrive {s now frame answer s'} (before : P now s) (ran : lm.takes.arrive s now frame = ok (answer, s')) : P now s'

/-- Every call the stack makes of the link leaves `P` true. -/
structure LinkKeepsAll (P : lm.State → Prop) : Prop extends LinkKeeps fun _ => P where
  learn {s address mac now insert announced merged s'} (before : P s)
    (ran : Link.learn lm.mem s address mac now insert announced = ok (merged, s')) : P s'
  address4 {s request s'} (before : P s) (ran : Link.address4 lm.mem s request = ok s') : P s'
  request {s now request s'} (before : P s) (ran : discovery.Link.request lm.mem s now request = ok s') : P s'
  set_ipv4_broadcasts {s broadcasts s'} (before : P s) (ran : Link.set_ipv4_broadcasts lm.mem s broadcasts = ok s') : P s'
  set_hardware_addr {s address taken s'} (before : P s)
    (ran : Link.set_hardware_addr lm.mem s address = ok (taken, s')) : P s'
  set_receive_limit {s limit s'} (before : P s) (ran : Link.set_receive_limit lm.mem s limit = ok s') : P s'

/-- That calls lead to the link is such a fact. -/
theorem linkCalled_calls {config : fictionet_layer_link.memory.Config} {defers : Prop} : LinkKeepsAll (lm := lm) (LinkCalled config defers) :=
  ⟨⟨⟨⟨.want, .send_to, .wrap_resolved⟩, ⟨.advance, .prepare, .emit, .want_retry, .header, .wrap⟩, .pull⟩, .arrive⟩,
    .learn, .address4, .request, .set_ipv4_broadcasts, .set_hardware_addr, .set_receive_limit⟩

/-- So is the medium of the link. -/
theorem medium_keeps (medium : Medium) : LinkKeeps (lm := lm) fun _ link => link.medium = medium where
  want before ran := (StationLater.want ran).medium.trans before
  send_to before ran := (StationLater.send_to ran).medium.trans before
  wrap_resolved before ran := (StationLater.wrap_resolved ran).medium.trans before
  advance before ran := (StationLater.advance ran).medium.trans before
  prepare before ran := (StationLater.prepare ran).medium.trans before
  emit before ran := (StationLater.emit ran).medium.trans before
  want_retry before ran := (StationLater.want_retry ran).medium.trans before
  header before ran := (StationLater.header ran).medium.trans before
  wrap before ran := (StationLater.wrap ran).medium.trans before
  pull before ran := (StationLater.pull ran).medium.trans before
  arrive before ran := (StationLater.arrive ran).medium.trans before

end StackGlue.Poll
