import DnsEngine.Top.Resolver.Program

/-! # How long a program can wait

`Sleeps mem b wake`: when a resolver has nothing to give, `wake` says until when that stays so. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P A : Type}

/-- The time `now` is before `until`, where `none` is never. -/
def Before (now : fictionet_core.Time) (until_ : Option fictionet_core.Time) : Prop :=
  ∀ time, until_ = some time → now.micros.val < time.micros.val

/-- What a program does while it waits: it reads the clock, before `until`, it has draws for the
resolver, and it asks again for an output, in vain. -/
inductive Waiting (mem : resolver.Memory M L S T C R D P) (until_ : Option fictionet_core.Time)
    (r : resolver.Resolver M L S T C R D P) : resolver.Resolver M L S T C R D P → Prop
  | start : Waiting mem until_ r r
  | step (r₁ r₂ : resolver.Resolver M L S T C R D P) (waits : Waiting mem until_ r r₁)
      (now : fictionet_core.Time) (early : Before now until_) (taken : Bool)
      (call : resolver.Resolver.step mem r₁ now = ok (taken, r₂)) : Waiting mem until_ r r₂
  | draw (r₁ r₂ : resolver.Resolver M L S T C R D P) (waits : Waiting mem until_ r r₁)
      (draw : Draw) (answer : Answer)
      (call : resolver.Resolver.take_above mem r₁ (.Entropy draw) = ok (answer, r₂)) :
      Waiting mem until_ r r₂
  | give (r₁ r₂ : resolver.Resolver M L S T C R D P) (waits : Waiting mem until_ r r₁)
      (call : resolver.Resolver.give mem r₁ = ok (none, r₂)) : Waiting mem until_ r r₂

/-- The resolver `r` had nothing to give, at the time `now`, and `wake` answers `until`. When that
is later than `now`, a program that waits misses nothing: before `until` the resolver has nothing
to give, with a draw or without. Else the resolver takes a draw, so with one in hand it never
tells a program not to wait.

Any other call, such as a new lookup or a reply, ends this wait. The program then takes all that
the resolver gives, and asks `wake` again. The rule holds there too, for every lookup: `did` is
any run. -/
def Sleeps (mem : resolver.Memory M L S T C R D P) (b : builder.Builder A)
    (wake : resolver.Resolver M L S T C R D P → Result (Option fictionet_core.Time)) : Prop :=
  ∀ (did : List Did) (r₀ r : resolver.Resolver M L S T C R D P) (now : fictionet_core.Time)
    (until_ : Option fictionet_core.Time), Ran mem b did r₀ →
    (∀ asked answer, Did.above (.Lookup asked) answer ∈ did →
      DnsResponderRun.NameOk asked.question.name) →
    resolver.Resolver.give mem r₀ = ok (none, r) →
    resolver.Resolver.impl.now mem r = ok now → wake r = ok until_ →
    (Before now until_ → ∀ r', Waiting mem until_ r r' →
      ∃ r'', resolver.Resolver.give mem r' = ok (none, r'')) ∧
    (¬ Before now until_ → ∀ draw, ∃ r',
      resolver.Resolver.take_above mem r (.Entropy draw) = ok (.Consumed, r'))

end DnsResolver
