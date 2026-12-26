import LinkLayer.Top.Called

/-! # What the calls a poll makes of the link keep

`LinkKeeps P`: each call the stack makes of its link outside a setting leaves `P` true. `LinkSendKeeps P` says it of
the calls a transport makes to send. The walks through the native
code (`PollPublicReachedSettingsLinkSend`, `PollPublicReachedSettingsLinkPolls`) are stated once, for every such `P`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

/-- The calls a transport makes of the link to send leave `P` true. -/
structure LinkSendKeeps (P : ArrayLink → Prop) : Prop where
  want {s now request s'} (before : P s) (ran : linkLayer.want s now request = ok s') : P s'
  send_to {s request answer s'} (before : P s) (ran : Link.send_to Mem s request = ok (answer, s')) : P s'
  wrap_resolved {s now request mac out s' out'} (before : P s)
    (ran : Link.wrap_resolved Mem s now request mac out = ok (s', out')) : P s'

/-- The calls a poll makes of the link, a configuration apart, leave `P` true. -/
structure LinkKeeps (P : ArrayLink → Prop) : Prop extends LinkSendKeeps P where
  advance {s now s'} (before : P s) (ran : Link.advance Mem s now = ok s') : P s'
  arrive {s now frame answer s'} (before : P s) (ran : linkTakes.arrive s now frame = ok (answer, s')) : P s'
  pull {s now answer s'} (before : P s) (ran : linkTakes.pull s now = ok (answer, s')) : P s'
  prepare {s now answer s'} (before : P s) (ran : linkLayer.prepare s now = ok (answer, s')) : P s'
  emit {s now out s' out'} (before : P s) (ran : linkLayer.emit s now out = ok (s', out')) : P s'
  want_retry {s now request answer s'} (before : P s)
    (ran : linkLayer.want_retry s now request = ok (answer, s')) : P s'
  header {s request answer s'} (before : P s) (ran : linkLayer.header s request = ok (answer, s')) : P s'
  wrap {s now request out s' out'} (before : P s) (ran : linkLayer.wrap s now request out = ok (s', out')) : P s'

/-- That calls lead to the link is such a fact. -/
theorem linkCalled_keeps {places : Usize} {defers : Prop} : LinkKeeps (LinkCalled places defers) :=
  ⟨⟨.want, .send_to, .wrap_resolved⟩, .advance, .arrive, .pull, .prepare, .emit, .want_retry, .header, .wrap⟩

end StackGlue.Poll
