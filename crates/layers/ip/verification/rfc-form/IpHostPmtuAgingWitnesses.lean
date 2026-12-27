import RfcFormIpHost

/-!
# Witnesses: a learned IPv4 path MTU is forgotten only five minutes after its last Too Big

RFC 1191 3: "An attempt to detect an increase (by sending a datagram larger
than the current estimate) MUST NOT be done less than 5 minutes after a
Datagram Too Big message has been received for the given destination". The
host forgets a learned estimate (`Ev.age`, `Aged`) only once that holds of
the time recorded by `Pmtu4Cache.learnAt`. An equal report consistent with
the current lock restarts that time. An equal report without a floor lock
leaves the held floor and its recorded time in place.
-/

namespace FictionetSpec.Ip.Host.Whole.PmtuAgingWitnesses

open FictionetSpec.Ip.Host

/-- 192.0.2.7, the destination of the learned path. -/
def dst : BitVec 32 := 0xc0000207

/-- A four-bucket cache that learned at 1000 ms that the path to `dst` takes 1200 octets
(a 1500-octet datagram with a 20-octet header was too big). -/
def learned : Pmtu4Cache := (Pmtu4Cache.empty 4).learnAt 1500 dst 1200 1500 20 1000

/-- The same report again at 200000 ms. -/
def renewed : Pmtu4Cache := learned.learnAt 1500 dst 1200 1500 20 200000

/-- A host with nothing else, its IPv4 cache `c`. -/
def hostWith (c : Pmtu4Cache) : State :=
  { paths := ⟨[], [], [], []⟩, owed := [], errors6 := [], sent4 := [], sent6 := [],
    sent6Frag := [], reasm := [], slots := 1, ring := 1, pmtu4 := c }

/-- Forget every IPv4 bucket. -/
def forgetAll4 : Nat → Bool := fun _ => false

/-- `learned` with every bucket forgotten. -/
def forgottenCache : Pmtu4Cache := learned.keep forgetAll4

/-- The host of `learned` after it forgot every bucket at 301000 ms. -/
def forgotten : State := { (hostWith learned) with pmtu4 := forgottenCache, aged := 301000 }

theorem learned_limit : learned.limit 1500 dst = 1200 := by decide +kernel

theorem learned_at : learned.tooBigAt 3 = some 1000 := by decide +kernel

theorem learned_holds : (learned.entry 3).isSome = true := by decide +kernel

theorem renewed_at : renewed.tooBigAt 3 = some 200000 := by decide +kernel

/-- A low report installs a floor lock only for its selected destination. -/
theorem learned_floor4 :
    let cache := (Pmtu4Cache.empty 4).learnAt 1500 dst 496 1500 20 1000
    cache.limit 1500 dst = 552 ∧ cache.floorHeld dst = true ∧
      cache.floorHeld (dst + 4) = false := by decide +kernel

/-- The floor respects a smaller current link limit. -/
theorem learned_small_link_floor4 :
    let cache := (Pmtu4Cache.empty 4).learnAt 500 dst 508 1500 20 1000
    cache.limit 500 dst = 500 ∧ cache.floorHeld dst = true := by decide +kernel

/-- Equality with the floor cannot unlock or restart the held estimate's time. -/
theorem equal_report_keeps_held_floor4 :
    let cache := (Pmtu4Cache.empty 4).learnAt 1500 dst 496 1500 20 1000
    let equal := cache.learnAt 1500 dst 552 1500 20 400000
    equal.floorHeld dst = true ∧ equal.tooBigAt 3 = some 1000 := by decide +kernel

/-- Expiring a bucket drops the lock with the estimate. -/
theorem forget_floor4 :
    let cache := (Pmtu4Cache.empty 4).learnAt 1500 dst 496 1500 20 1000
    let forgotten := cache.keep forgetAll4
    forgotten.limit 1500 dst = 1500 ∧ forgotten.floorHeld dst = false := by decide +kernel

/-- Only bucket 3 ever got a time. -/
theorem tooBigAt_cases (c : Pmtu4Cache) (now i : Nat) :
    (c.learnAt 1500 dst 1200 1500 20 now).tooBigAt i = some now ∨
      (c.learnAt 1500 dst 1200 1500 20 now).tooBigAt i = c.tooBigAt i := by
  unfold Pmtu4Cache.learnAt
  dsimp only
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem learned_tooBigAt (i : Nat) : learned.tooBigAt i = some 1000 ∨ learned.tooBigAt i = none := by
  rcases tooBigAt_cases (Pmtu4Cache.empty 4) 1000 i with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- Positive witness (RFC 1191 3, 6.3): five minutes after its Too Big, the
learned estimate may be forgotten. -/
theorem forget_after_five_minutes (cfg : HostConfig) (ch : Choices) :
    Step cfg ch (hostWith learned) (.age 301000 forgetAll4 (fun _ => true)) forgotten := by
  refine ⟨fun i _ _ => ⟨fun t ht => ?_, fun t ht => by cases ht⟩,
    fun e he => by simp [hostWith] at he, rfl⟩
  rcases learned_tooBigAt i with h | h
  · change learned.tooBigAt i = some t at ht
    rw [h, Option.some.injEq] at ht
    omega
  · change learned.tooBigAt i = some t at ht
    rw [h] at ht
    cases ht

/-- Negative witness (RFC 1191 3): a minute short of five minutes after its Too
Big, the learned estimate may not be forgotten. -/
theorem forget_before_five_minutes_rejected (cfg : HostConfig) (ch : Choices) (q' : State) :
    ¬ Step cfg ch (hostWith learned) (.age 241000 forgetAll4 (fun _ => true)) q' := by
  rintro ⟨h4, -, -⟩
  have := (h4 3 rfl learned_holds).1 1000 learned_at
  omega

/-- Negative witness (RFC 1191 3): the same report again restarts the five
minutes, so five minutes after the first report the estimate is still kept. -/
theorem renewed_kept_rejected (cfg : HostConfig) (ch : Choices) (q' : State) :
    ¬ Step cfg ch (hostWith renewed) (.age 301000 forgetAll4 (fun _ => true)) q' := by
  rintro ⟨h4, -, -⟩
  have := (h4 3 rfl (by decide +kernel)).1 200000 renewed_at
  omega

end FictionetSpec.Ip.Host.Whole.PmtuAgingWitnesses
