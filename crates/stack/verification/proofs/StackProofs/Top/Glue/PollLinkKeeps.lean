import StackProofs.Acceptance.OnMemory
import LinkLayer.Top.Called
import LinkLayer.Top.Reading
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

/-- So is all that a program knows of the link, but for its time. -/
theorem reading_keeps {P : Reading → Prop} (any_time : ∀ {known clock}, P known → P { known with clock }) :
    LinkKeeps (lm := lm) fun _ link => P (reading link) where
  want before ran := (Later.want ran).keeps any_time before
  send_to before ran := (Later.send_to ran).keeps any_time before
  wrap_resolved before ran := (Later.wrap_resolved ran).keeps any_time before
  advance before ran := (Later.advance ran).keeps any_time before
  prepare before ran := (Later.prepare ran).keeps any_time before
  emit before ran := (Later.emit ran).keeps any_time before
  want_retry before ran := (Later.want_retry ran).keeps any_time before
  header before ran := (Later.header ran).keeps any_time before
  wrap before ran := (Later.wrap ran).keeps any_time before
  pull before ran := (Later.pull ran).keeps any_time before
  arrive before ran := (Later.arrive ran).keeps any_time before

/-- So is its medium. -/
theorem medium_keeps (medium : Medium) : LinkKeeps (lm := lm) fun _ link => link.medium = medium := by
  simpa only [medium_reads] using reading_keeps (lm := lm) (P := (·.medium = medium)) id

/-- The settings of a program change no more of what a program knows of the link than the hardware address and the limit. -/
theorem reading_keeps_all {P : Reading → Prop} (any_time : ∀ {known clock}, P known → P { known with clock })
    (any_address : ∀ {known address}, P known → P { known with address })
    (any_limit : ∀ {known limit}, P known → P { known with limit }) : LinkKeepsAll (lm := lm) fun link => P (reading link) where
  toLinkKeeps := reading_keeps any_time
  learn before ran := (Later.learn ran).keeps any_time before
  address4 before ran := (Later.address4 ran).keeps any_time before
  request before ran := (Later.request ran).keeps any_time before
  set_ipv4_broadcasts before ran := (Later.set_ipv4_broadcasts ran).keeps any_time before
  set_hardware_addr before ran := set_hardware_addr_reads ran ▸ any_address before
  set_receive_limit before ran := set_receive_limit_reads ran ▸ any_limit before

end StackGlue.Poll
