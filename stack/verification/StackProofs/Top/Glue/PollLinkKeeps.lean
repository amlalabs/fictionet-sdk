import LinkLayer.Top.Called

/-! # What the calls a poll makes of the link keep

`P t link` is a fact of the link while the stack's clock is `t`, the time the stack gives in each call. `LinkSends P`:
each call the stack makes of its link outside a setting and a frame's arrival leaves `P` true; `LinkKeeps P`: an arrival
does too. `LinkSendKeeps P` says it of the calls a transport makes to send, `LinkDrains P` of the ones a
lower step makes. The walks through the native code (`PollPublicReachedSettingsLinkSend`, `PollPublicReachedSettingsLinkPolls`)
are stated once, for every such `P`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

/-- The calls a transport makes of the link to send leave `P` true. -/
structure LinkSendKeeps (P : U64 → ArrayLink → Prop) : Prop where
  want {s now request s'} (before : P now s) (ran : linkLayer.want s now request = ok s') : P now s'
  send_to {s now request answer s'} (before : P now s) (ran : Link.send_to Mem s request = ok (answer, s')) : P now s'
  wrap_resolved {s now request mac out s' out'} (before : P now s)
    (ran : Link.wrap_resolved Mem s now request mac out = ok (s', out')) : P now s'

/-- The calls a lower step makes of the link leave `P` true. -/
structure LinkDrains (P : U64 → ArrayLink → Prop) : Prop where
  advance {s now s'} (before : P now s) (ran : Link.advance Mem s now = ok s') : P now s'
  prepare {s now answer s'} (before : P now s) (ran : linkLayer.prepare s now = ok (answer, s')) : P now s'
  emit {s now out s' out'} (before : P now s) (ran : linkLayer.emit s now out = ok (s', out')) : P now s'
  want_retry {s now request answer s'} (before : P now s)
    (ran : linkLayer.want_retry s now request = ok (answer, s')) : P now s'
  header {s now request answer s'} (before : P now s) (ran : linkLayer.header s request = ok (answer, s')) : P now s'
  wrap {s now request out s' out'} (before : P now s) (ran : linkLayer.wrap s now request out = ok (s', out')) : P now s'

/-- The calls a poll makes of the link once its frames were received leave `P` true. -/
structure LinkSends (P : U64 → ArrayLink → Prop) : Prop extends LinkSendKeeps P, LinkDrains P where
  pull {s now answer s'} (before : P now s) (ran : linkTakes.pull s now = ok (answer, s')) : P now s'

/-- The calls a poll makes of the link, a configuration apart, leave `P` true. -/
structure LinkKeeps (P : U64 → ArrayLink → Prop) : Prop extends LinkSends P where
  arrive {s now frame answer s'} (before : P now s) (ran : linkTakes.arrive s now frame = ok (answer, s')) : P now s'

/-- That calls lead to the link is such a fact. -/
theorem linkCalled_keeps {places : Usize} {defers : Prop} : LinkKeeps fun _ => LinkCalled places defers :=
  ⟨⟨⟨.want, .send_to, .wrap_resolved⟩, ⟨.advance, .prepare, .emit, .want_retry, .header, .wrap⟩, .pull⟩, .arrive⟩

end StackGlue.Poll
