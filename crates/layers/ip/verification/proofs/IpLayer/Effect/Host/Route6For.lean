import FictionetLayerIp
import CodecMeaning
import IpLayer.Effect.Host.Testing6

/-! # `Host::route6_for`, the one place proofs read it

`route6_for` finds the IPv6 next hop of a send, or why the send is refused.
An IPv4 source, a protocol number that names an extension header or No Next
Header, an unspecified, loopback or scope-0 multicast destination, an
interface-local one (scope 1) while the link does not loop back, or a loopback or
multicast source is refused (`Arguments`). An unspecified source
is allowed only for an initialization message (`initialization6`); then the
next hop is the route table's. Otherwise the host's last-route cache answers
when it names this source and destination and has not expired; if not, a
source the host holds, or one it accepts under its any-IP rule, gets the route
table's next hop. Any other source waits while the link tests it (`Later`),
else it is refused (`Arguments`).

`route6_for_effect` states a run as `Route6ForRun`. It is the only proof of this
layer that unfolds `Host.route6_for`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)

local notation "Answer6" => core.result.Result (Option fictionet_core.addresses.Address)
  (fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
    fictionet_interface_datagrams.SendRefusal)

/-- A protocol number an IPv6 send may not carry: Hop-by-Hop (0), Routing (43), Fragment
(44), RSVP (46), ESP (50), AH (51), No Next Header (59) and Destination Options (60). -/
def extensionProtocol6 (protocol : U8) : Prop :=
  protocol.val = 0 ∨ protocol.val = 43 ∨ protocol.val = 44 ∨ protocol.val = 46 ∨
    protocol.val = 50 ∨ protocol.val = 51 ∨ protocol.val = 59 ∨ protocol.val = 60

/-- A destination `route6_for` refuses: unspecified, loopback, multicast of scope 0, or
multicast of scope 1 when `loopback`, the host's setting, is off. `high16` and `high8` are the
destination shifted right by 112 and 120 bits. -/
def destinationRefused6 (loopback : Bool) (destination high16 high8 : U128) : Prop :=
  ((destination = 0#u128 || destination = 1#u128) ||
    (high8 = 255#u128 && ((UScalar.cast .U8 high16 &&& 15#u8) = 0#u8 ||
      ((UScalar.cast .U8 high16 &&& 15#u8) = 1#u8 && ¬ loopback)))) = true

/-- A source `route6_for` refuses: loopback or multicast. `high8` is the source shifted
right by 120 bits. -/
def sourceRefused6 (source high8 : U128) : Prop :=
  (source = 1#u128 || high8 = 255#u128) = true

/-- The next hop the host's last-route cache holds for `source` and `destination`, while the
host's clock is before the cache's expiry bound. -/
def cachedHop6 (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (source destination : U128) : Option U128 :=
  match host.last6.2.2 with
  | some hop =>
    if (host.last6.1 = source ∧ host.last6.2.1 = destination) ∧ host.now < host.last6_until then some hop
    else none
  | none => none

/-- What the cache answers is what it holds, and it has not expired. -/
theorem cachedHop6_hit {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {source destination hop : U128}
    (hit : cachedHop6 host source destination = some hop) :
    host.last6 = (source, destination, some hop) ∧ host.now.val < host.last6_until.val := by
  unfold cachedHop6 at hit
  grind

/-- The route table's next hop for a source the host holds or accepts. -/
inductive Lookup6 (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (source destination : U128) :
    Answer6 → Prop
  /-- A source the host holds. -/
  | held {hop : Option fictionet_core.addresses.Address}
      (holds : Host.holds6 mem host source = ok true)
      (route : Host.next_hop6 mem host destination = ok hop) : Lookup6 host source destination (.Ok hop)
  /-- A source the host accepts under its any-IP rule. -/
  | anyIp {hop : Option fictionet_core.addresses.Address}
      (holds : Host.holds6 mem host source = ok false)
      (ours : v6.Host.any_ip_ours6 mem host source = ok true)
      (route : Host.next_hop6 mem host destination = ok hop) : Lookup6 host source destination (.Ok hop)
  /-- Any other source: later while the link tests it, else refused. -/
  | later {answer : fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
        fictionet_interface_datagrams.SendRefusal}
      (holds : Host.holds6 mem host source = ok false)
      (ours : v6.Host.any_ip_ours6 mem host source = ok false)
      (turned : (if stillTested host.six source then .Later else .Never .Arguments) = answer) :
      Lookup6 host source destination (.Err answer)

/-- The next hop for a source and destination `route6_for` admits. -/
inductive Pick6 (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (send : fictionet_interface_datagrams.IpSend U32 Unit) (source destination : U128) :
    Answer6 → Prop
  /-- An unspecified source of an initialization message: the route table's next hop. -/
  | unspecified {hop : Option fictionet_core.addresses.Address} (zero : source = 0#u128)
      (initialization : initialization6 send destination = ok true)
      (route : Host.next_hop6 mem host destination = ok hop) :
      Pick6 host send source destination (.Ok hop)
  /-- An unspecified source of any other message: refused. -/
  | unspecifiedRefused (zero : source = 0#u128)
      (initialization : initialization6 send destination = ok false) :
      Pick6 host send source destination (.Err (.Never .Arguments))
  /-- The last-route cache names this source and destination. -/
  | cached {hop : U128} {address : fictionet_core.addresses.Address} (assigned : source ≠ 0#u128)
      (cache : cachedHop6 host source destination = some hop)
      (made : fictionet_core.addresses.Address.v6 hop = ok address) :
      Pick6 host send source destination (.Ok (some address))
  /-- The cache does not: the route table. -/
  | lookup {r : Answer6} (assigned : source ≠ 0#u128)
      (cache : cachedHop6 host source destination = none)
      (lookup : Lookup6 mem host source destination r) : Pick6 host send source destination r

/-- What `Host.route6_for mem host send destination` answers. -/
inductive Route6ForRun (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (send : fictionet_interface_datagrams.IpSend U32 Unit) (destination : U128) : Answer6 → Prop
  /-- An IPv4 source: refused. -/
  | v4Source {s : Std.Array U8 4#usize} (source : send.source = .V4 s) :
      Route6ForRun host send destination (.Err (.Never .Arguments))
  /-- A protocol that names an extension header: refused. -/
  | extension {s : Std.Array U8 16#usize} (source : send.source = .V6 s)
      (extension : extensionProtocol6 send.protocol) :
      Route6ForRun host send destination (.Err (.Never .Arguments))
  /-- A destination that may not be sent to: refused. -/
  | badDestination {s : Std.Array U8 16#usize} {high16 high8 : U128} (source : send.source = .V6 s)
      (plain : ¬ extensionProtocol6 send.protocol)
      (scopeShift : destination >>> 112#i32 = ok high16)
      (topShift : destination >>> 120#i32 = ok high8)
      (refused : destinationRefused6 host.config.loopback destination high16 high8) :
      Route6ForRun host send destination (.Err (.Never .Arguments))
  /-- A source that may not be sent from: refused. -/
  | badSource {s : Std.Array U8 16#usize} {high16 high8 first : U128} (source : send.source = .V6 s)
      (plain : ¬ extensionProtocol6 send.protocol)
      (scopeShift : destination >>> 112#i32 = ok high16)
      (topShift : destination >>> 120#i32 = ok high8)
      (allowed : ¬ destinationRefused6 host.config.loopback destination high16 high8)
      (sourceTop : core.num.U128.from_be_bytes s >>> 120#i32 = ok first)
      (refused : sourceRefused6 (core.num.U128.from_be_bytes s) first) :
      Route6ForRun host send destination (.Err (.Never .Arguments))
  /-- Source and destination admitted: the next hop `Pick6` says. -/
  | checked {s : Std.Array U8 16#usize} {high16 high8 first : U128} {r : Answer6}
      (source : send.source = .V6 s)
      (plain : ¬ extensionProtocol6 send.protocol)
      (scopeShift : destination >>> 112#i32 = ok high16)
      (topShift : destination >>> 120#i32 = ok high8)
      (allowed : ¬ destinationRefused6 host.config.loopback destination high16 high8)
      (sourceTop : core.num.U128.from_be_bytes s >>> 120#i32 = ok first)
      (sourceAllowed : ¬ sourceRefused6 (core.num.U128.from_be_bytes s) first)
      (pick : Pick6 mem host send (core.num.U128.from_be_bytes s) destination r) :
      Route6ForRun host send destination r

private theorem send_eta (send : fictionet_interface_datagrams.IpSend U32 Unit)
    {a : fictionet_core.addresses.Address} (kept : send.source = a) :
    ({ send with source := a, options := () } : fictionet_interface_datagrams.IpSend U32 Unit) = send := by
  subst kept
  rfl

private theorem not_extension {p : U8} (plain : ¬ extensionProtocol6 p) :
    p ≠ 0#u8 ∧ p ≠ 43#u8 ∧ p ≠ 44#u8 ∧ p ≠ 46#u8 ∧ p ≠ 50#u8 ∧ p ≠ 51#u8 ∧ p ≠ 59#u8 ∧
      p ≠ 60#u8 := by
  unfold extensionProtocol6 at plain
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e <;> exact plain (by decide)

set_option hygiene false in
/-- The route table's next hop, read off the translation (written twice there). -/
local macro "lookup6_to_run" : tactic => `(tactic| (
  obtain ⟨held, holds, run⟩ := CodecMeaning.bind_eq_ok run
  cases held with
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨hop, route, run⟩ := CodecMeaning.bind_eq_ok run
    simp only [ok.injEq] at run
    subst run
    exact .held holds route
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨accepted, ours, run⟩ := CodecMeaning.bind_eq_ok run
    cases accepted with
    | true =>
      simp only [↓reduceIte] at run
      obtain ⟨hop, route, run⟩ := CodecMeaning.bind_eq_ok run
      simp only [ok.injEq] at run
      subst run
      exact .anyIp holds ours route
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, testing6_effect, bind_ok] at run
      have answer : (.Err (if stillTested host.six (core.num.U128.from_be_bytes s) then .Later
          else .Never .Arguments) : Answer6) = r := by
        cases tested : stillTested host.six (core.num.U128.from_be_bytes s) <;>
          simpa only [tested, Bool.false_eq_true, ↓reduceIte, ok.injEq] using run
      subst answer
      exact .later holds ours rfl))

set_option hygiene false in
/-- The route table's next hop, written back into the translation. -/
local macro "lookup6_of_run" : tactic => `(tactic| (
  cases lookup with
  | held holds route => simp only [holds, ↓reduceIte, route, bind_ok]
  | anyIp holds ours route =>
    simp only [holds, Bool.false_eq_true, ↓reduceIte, ours, route, bind_ok]
  | later holds ours turned =>
    subst turned
    simp only [holds, Bool.false_eq_true, ↓reduceIte, ours, testing6_effect, bind_ok]
    split <;> rfl))

theorem route6_for_to_run {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {send : fictionet_interface_datagrams.IpSend U32 Unit} {destination : U128} {r : Answer6}
    (run : Host.route6_for mem host send destination = ok r) :
    Route6ForRun mem host send destination r := by
  unfold Host.route6_for at run
  cases source : send.source with
  | V4 s =>
    rw [source] at run
    simp only [ok.injEq] at run
    subst run
    exact .v4Source source
  | V6 s =>
    rw [source] at run
    dsimp only at run
    obtain ⟨isExtension, protocolCheck, run⟩ := CodecMeaning.bind_eq_ok run
    by_cases extension : extensionProtocol6 send.protocol
    · have named : isExtension = true := by
        have e := extension
        unfold extensionProtocol6 at e
        rcases e with e | e | e | e | e | e | e | e
        · rw [show send.protocol = (0#8#uscalar : U8) from UScalar.eq_of_val_eq (by rw [e]; rfl)] at protocolCheck
          simp only [ok.injEq] at protocolCheck
          exact protocolCheck.symm
        · rw [show send.protocol = (43#8#uscalar : U8) from UScalar.eq_of_val_eq (by rw [e]; rfl)] at protocolCheck
          simp only [ok.injEq] at protocolCheck
          exact protocolCheck.symm
        · rw [show send.protocol = (44#8#uscalar : U8) from UScalar.eq_of_val_eq (by rw [e]; rfl)] at protocolCheck
          simp only [ok.injEq] at protocolCheck
          exact protocolCheck.symm
        · rw [show send.protocol = (46#8#uscalar : U8) from UScalar.eq_of_val_eq (by rw [e]; rfl)] at protocolCheck
          simp only [ok.injEq] at protocolCheck
          exact protocolCheck.symm
        · rw [show send.protocol = (50#8#uscalar : U8) from UScalar.eq_of_val_eq (by rw [e]; rfl)] at protocolCheck
          simp only [ok.injEq] at protocolCheck
          exact protocolCheck.symm
        · rw [show send.protocol = (51#8#uscalar : U8) from UScalar.eq_of_val_eq (by rw [e]; rfl)] at protocolCheck
          simp only [ok.injEq] at protocolCheck
          exact protocolCheck.symm
        · rw [show send.protocol = (59#8#uscalar : U8) from UScalar.eq_of_val_eq (by rw [e]; rfl)] at protocolCheck
          simp only [ok.injEq] at protocolCheck
          exact protocolCheck.symm
        · rw [show send.protocol = (60#8#uscalar : U8) from UScalar.eq_of_val_eq (by rw [e]; rfl)] at protocolCheck
          simp only [ok.injEq] at protocolCheck
          exact protocolCheck.symm
      subst named
      simp only [↓reduceIte, ok.injEq] at run
      subst run
      exact .extension source extension
    · obtain ⟨n0, n43, n44, n46, n50, n51, n59, n60⟩ := not_extension extension
      split at protocolCheck <;> try contradiction
      simp only [ok.injEq] at protocolCheck
      subst protocolCheck
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨high16, scopeShift, run⟩ := CodecMeaning.bind_eq_ok run
      simp only [lift, bind_ok] at run
      obtain ⟨high8, topShift, run⟩ := CodecMeaning.bind_eq_ok run
      split at run
      next refused =>
        simp only [ok.injEq] at run
        subst run
        exact .badDestination source extension scopeShift topShift refused
      next allowed =>
        obtain ⟨first, sourceTop, run⟩ := CodecMeaning.bind_eq_ok run
        split at run
        next refused =>
          simp only [ok.injEq] at run
          subst run
          exact .badSource source extension scopeShift topShift allowed sourceTop refused
        next sourceAllowed =>
          refine .checked source extension scopeShift topShift allowed sourceTop sourceAllowed ?_
          split at run
          next zero =>
            obtain ⟨initial, initialization, run⟩ := CodecMeaning.bind_eq_ok run
            rw [send_eta send source] at initialization
            cases initial with
            | true =>
              simp only [↓reduceIte] at run
              obtain ⟨hop, route, run⟩ := CodecMeaning.bind_eq_ok run
              simp only [ok.injEq] at run
              subst run
              exact .unspecified zero initialization route
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at run
              subst run
              exact .unspecifiedRefused zero initialization
          next assigned =>
            rcases last : host.last6 with ⟨lastSource, lastDestination, lastHop⟩
            rw [last] at run
            cases lastHop with
            | none =>
              simp only [uncurry_apply_pair] at run
              have cache : cachedHop6 host (core.num.U128.from_be_bytes s) destination = none := by
                simp only [cachedHop6, last]
              refine .lookup assigned cache ?_
              lookup6_to_run
            | some hop =>
              simp only [uncurry_apply_pair] at run
              split at run
              next hit =>
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hit
                have cache : cachedHop6 host (core.num.U128.from_be_bytes s) destination =
                    some hop := by
                  simp only [cachedHop6, last, hit, and_self, ↓reduceIte]
                obtain ⟨address, made, run⟩ := CodecMeaning.bind_eq_ok run
                simp only [ok.injEq] at run
                subst run
                exact .cached assigned cache made
              next miss =>
                simp only [Bool.and_eq_true, decide_eq_true_eq] at miss
                have cache : cachedHop6 host (core.num.U128.from_be_bytes s) destination = none := by
                  simp only [cachedHop6, last, miss, ↓reduceIte]
                refine .lookup assigned cache ?_
                lookup6_to_run

theorem route6_for_of_run {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {send : fictionet_interface_datagrams.IpSend U32 Unit} {destination : U128} {r : Answer6}
    (run : Route6ForRun mem host send destination r) :
    Host.route6_for mem host send destination = ok r := by
  unfold Host.route6_for
  cases run with
  | v4Source source => simp only [source]
  | extension source extension =>
    simp only [source]
    unfold extensionProtocol6 at extension
    rcases extension with e | e | e | e | e | e | e | e
    · rw [show send.protocol = (0#8#uscalar : U8) from UScalar.eq_of_val_eq (by rw [e]; rfl)]
      simp only [bind_ok, ↓reduceIte]
    · rw [show send.protocol = (43#8#uscalar : U8) from UScalar.eq_of_val_eq (by rw [e]; rfl)]
      simp only [bind_ok, ↓reduceIte]
    · rw [show send.protocol = (44#8#uscalar : U8) from UScalar.eq_of_val_eq (by rw [e]; rfl)]
      simp only [bind_ok, ↓reduceIte]
    · rw [show send.protocol = (46#8#uscalar : U8) from UScalar.eq_of_val_eq (by rw [e]; rfl)]
      simp only [bind_ok, ↓reduceIte]
    · rw [show send.protocol = (50#8#uscalar : U8) from UScalar.eq_of_val_eq (by rw [e]; rfl)]
      simp only [bind_ok, ↓reduceIte]
    · rw [show send.protocol = (51#8#uscalar : U8) from UScalar.eq_of_val_eq (by rw [e]; rfl)]
      simp only [bind_ok, ↓reduceIte]
    · rw [show send.protocol = (59#8#uscalar : U8) from UScalar.eq_of_val_eq (by rw [e]; rfl)]
      simp only [bind_ok, ↓reduceIte]
    · rw [show send.protocol = (60#8#uscalar : U8) from UScalar.eq_of_val_eq (by rw [e]; rfl)]
      simp only [bind_ok, ↓reduceIte]
  | badDestination source plain scopeShift topShift refused =>
    simp only [source]
    obtain ⟨n0, n43, n44, n46, n50, n51, n59, n60⟩ := not_extension plain
    split <;> try contradiction
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, scopeShift, lift, topShift]
    split
    · rfl
    · next allowed => exact absurd refused allowed
  | badSource source plain scopeShift topShift allowed sourceTop refused =>
    simp only [source]
    obtain ⟨n0, n43, n44, n46, n50, n51, n59, n60⟩ := not_extension plain
    split <;> try contradiction
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, scopeShift, lift, topShift]
    split
    · next bad => exact absurd bad allowed
    · simp only [sourceTop, bind_ok]
      split
      · rfl
      · next fine => exact absurd refused fine
  | @checked s _ _ _ _ source plain scopeShift topShift allowed sourceTop sourceAllowed pick =>
    simp only [source]
    obtain ⟨n0, n43, n44, n46, n50, n51, n59, n60⟩ := not_extension plain
    split <;> try contradiction
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, scopeShift, lift, topShift]
    split
    · next bad => exact absurd bad allowed
    · simp only [sourceTop, bind_ok]
      split
      · next bad => exact absurd bad sourceAllowed
      · cases pick with
        | unspecified zero initialization route =>
          simp only [zero, ↓reduceIte, send_eta send source, initialization, bind_ok, route]
        | unspecifiedRefused zero initialization =>
          simp only [zero, ↓reduceIte, send_eta send source, initialization, bind_ok, Bool.false_eq_true]
        | cached assigned cache made =>
          simp only [assigned, ↓reduceIte]
          rcases last : host.last6 with ⟨lastSource, lastDestination, lastHop⟩
          simp only [cachedHop6, last] at cache
          cases lastHop with
          | none => simp only [reduceCtorEq] at cache
          | some hop =>
            dsimp only at cache
            split at cache
            · next hit =>
              simp only [Option.some.injEq] at cache
              subst cache
              simp only [uncurry_apply_pair, hit.1.1, hit.1.2, hit.2, decide_true, Bool.and_self, ↓reduceIte,
                made, bind_ok]
            · simp only [reduceCtorEq] at cache
        | lookup assigned cache lookup =>
          simp only [assigned, ↓reduceIte]
          rcases last : host.last6 with ⟨lastSource, lastDestination, lastHop⟩
          simp only [cachedHop6, last] at cache
          cases lastHop with
          | none =>
            simp only [uncurry_apply_pair]
            lookup6_of_run
          | some hop =>
            dsimp only at cache
            split at cache
            · simp only [reduceCtorEq] at cache
            · next miss =>
              have cond : ((decide (lastSource = core.num.U128.from_be_bytes s) &&
                  decide (lastDestination = destination)) && decide (host.now < host.last6_until)) = false := by
                simpa only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_and_or] using miss
              simp only [uncurry_apply_pair, cond, Bool.false_eq_true, ↓reduceIte]
              lookup6_of_run

theorem route6_for_effect (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (send : fictionet_interface_datagrams.IpSend U32 Unit) (destination : U128) (r : Answer6) :
    Host.route6_for mem host send destination = ok r ↔ Route6ForRun mem host send destination r :=
  ⟨route6_for_to_run mem, route6_for_of_run mem⟩

end IpEffect
