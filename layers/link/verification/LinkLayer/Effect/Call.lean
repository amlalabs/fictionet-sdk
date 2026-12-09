import LinkLayer.Effect.Advance

/-! # `Link::call`, the one place proofs read it

`call` advances the clock to the call's time, then does the call at the
link's clock: `address4`, `request`, `confirm6`, `report` or `parameters`.
Straight-line: `call_eq` gives the body over the functions it calls. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

/-- The answer `call` makes of what `report` reads. -/
def reportAnswer : Option fictionet_interface_packets.AddressReport →
    fictionet_interface_packets.LinkAnswer
  | none => .Unreported
  | some report => .Reported report

/-- What `call` does after it advanced the clock to `s`'s. -/
def callAt {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (s : Link M A N O N6 R6 D6 Ow OU) :
    fictionet_interface_packets.LinkCall →
      Result (fictionet_interface_packets.LinkAnswer × Link M A N O N6 R6 D6 Ow OU)
  | .Address4 rq => do let s2 ← Link.address4 mem s rq; ok (.Done, s2)
  | .Address rq => do let s2 ← discovery.Link.request mem s s.now rq; ok (.Done, s2)
  | .Confirm cf => do let s2 ← discovery.Link.confirm6 mem s s.now cf; ok (.Done, s2)
  | .Report a => do let o ← discovery.Link.report mem s a; ok (reportAnswer o, s)
  | .Parameters => do let lp ← discovery.Link.parameters mem s; ok (.Parameters lp, s)

/-- The effect of `Link::call`. -/
theorem call_eq {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (q : fictionet_interface_packets.LinkCall) :
    Link.call mem s now q = callAt mem (advancedLink s now) q := by
  unfold Link.call
  rw [advance_eq, Std.bind_ok]
  cases q with
  | Report a =>
    dsimp only [callAt]
    congr 1
    funext o
    cases o <;> rfl
  | _ => rfl

end LinkEffect
