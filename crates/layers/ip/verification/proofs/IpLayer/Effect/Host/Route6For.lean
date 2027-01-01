import FictionetLayerIp
import CodecMeaning
import Library
import IpLayer.Effect.Host.Testing6

/-! # `Host::route6_for`, the one place proofs read it

`route6_for` finds the IPv6 next hop of a send, or why the send is refused.
An IPv4 source, IP options, which only IPv4 has, a protocol number that names an extension header or No Next
Header, an unspecified, loopback or scope-0 multicast destination, an
interface-local one (scope 1) while the link does not loop back, or a loopback or
multicast source is refused (`Arguments`). An unspecified source
is allowed only for an initialization message (`initialization6`); then the
next hop is the route table's. Otherwise the host's last-route cache answers
when it names this source and destination and has not expired; if not, a
source the host holds, or one it accepts under its any-IP rule, gets the route
table's next hop. Any other source waits while the link tests it (`Later`),
else it is refused (`Arguments`).

`route6_for_effect` states a run as `Route6OutRun`. It is the only proof of this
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

/-- What no IPv6 packet of the host carries: the options of an IPv4 header, or such a protocol. -/
def notCarried6 (send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) : Prop :=
  send.options.len ≠ 0#u8 ∨ extensionProtocol6 send.protocol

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
    (send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) (source destination : U128) :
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

/-- The answer to an IPv6 send whose source and destination may be sent from and to is `Pick`'s, by the source; any
other is refused. `loopback` is the host's setting. -/
inductive Route6ForRun (Pick : U128 → Answer6 → Prop) (loopback : Bool) (send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
    (destination : U128) : Answer6 → Prop
  /-- An IPv4 source: refused. -/
  | v4Source {s : Std.Array U8 4#usize} (source : send.source = .V4 s) :
      Route6ForRun Pick loopback send destination (.Err (.Never .Arguments))
  /-- Options of an IPv4 header, or a protocol that names an extension header: refused. -/
  | extension {s : Std.Array U8 16#usize} (source : send.source = .V6 s)
      (extension : notCarried6 send) :
      Route6ForRun Pick loopback send destination (.Err (.Never .Arguments))
  /-- A destination that may not be sent to: refused. -/
  | badDestination {s : Std.Array U8 16#usize} {high16 high8 : U128} (source : send.source = .V6 s)
      (plain : ¬ notCarried6 send)
      (scopeShift : destination >>> 112#i32 = ok high16)
      (topShift : destination >>> 120#i32 = ok high8)
      (refused : destinationRefused6 loopback destination high16 high8) :
      Route6ForRun Pick loopback send destination (.Err (.Never .Arguments))
  /-- A source that may not be sent from: refused. -/
  | badSource {s : Std.Array U8 16#usize} {high16 high8 first : U128} (source : send.source = .V6 s)
      (plain : ¬ notCarried6 send)
      (scopeShift : destination >>> 112#i32 = ok high16)
      (topShift : destination >>> 120#i32 = ok high8)
      (allowed : ¬ destinationRefused6 loopback destination high16 high8)
      (sourceTop : core.num.U128.from_be_bytes s >>> 120#i32 = ok first)
      (refused : sourceRefused6 (core.num.U128.from_be_bytes s) first) :
      Route6ForRun Pick loopback send destination (.Err (.Never .Arguments))
  /-- Source and destination admitted: what `Pick` says. -/
  | checked {s : Std.Array U8 16#usize} {high16 high8 first : U128} {r : Answer6}
      (source : send.source = .V6 s)
      (plain : ¬ notCarried6 send)
      (scopeShift : destination >>> 112#i32 = ok high16)
      (topShift : destination >>> 120#i32 = ok high8)
      (allowed : ¬ destinationRefused6 loopback destination high16 high8)
      (sourceTop : core.num.U128.from_be_bytes s >>> 120#i32 = ok first)
      (sourceAllowed : ¬ sourceRefused6 (core.num.U128.from_be_bytes s) first)
      (pick : Pick (core.num.U128.from_be_bytes s) r) :
      Route6ForRun Pick loopback send destination r

/-- What `Host.route6_for mem host send destination` answers. -/
abbrev Route6OutRun (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) (destination : U128) : Answer6 → Prop :=
  Route6ForRun (Pick6 mem host send · destination) host.config.loopback send destination

/-- Whether the host may send from the assigned address `source`: no next hop yet, or the refusal. -/
inductive From6 (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (source : U128) : Answer6 → Prop
  | held (holds : Host.holds6 mem host source = ok true) : From6 host source (.Ok none)
  | anyIp (holds : Host.holds6 mem host source = ok false)
      (ours : v6.Host.any_ip_ours6 mem host source = ok true) : From6 host source (.Ok none)
  | later {answer : fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
        fictionet_interface_datagrams.SendRefusal}
      (holds : Host.holds6 mem host source = ok false)
      (ours : v6.Host.any_ip_ours6 mem host source = ok false)
      (turned : (if stillTested host.six source then .Later else .Never .Arguments) = answer) :
      From6 host source (.Err answer)

/-- What `Host.check_send6` answers for a source and destination it admits: the hop of the last-route cache when it is
asked (`useCache`) and holds one, no hop when the caller is to choose it, or the refusal. -/
inductive Check6 (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) (useCache : Bool) (destination source : U128) :
    Answer6 → Prop
  | unspecified (zero : source = 0#u128) (initialization : initialization6 send destination = ok true) :
      Check6 host send useCache destination source (.Ok none)
  | unspecifiedRefused (zero : source = 0#u128) (initialization : initialization6 send destination = ok false) :
      Check6 host send useCache destination source (.Err (.Never .Arguments))
  | cached {hop : U128} {address : fictionet_core.addresses.Address} (assigned : source ≠ 0#u128)
      (asked : useCache = true) (cache : cachedHop6 host source destination = some hop)
      (made : fictionet_core.addresses.Address.v6 hop = ok address) :
      Check6 host send useCache destination source (.Ok (some address))
  | sender {r : Answer6} (assigned : source ≠ 0#u128)
      (cache : useCache = true → cachedHop6 host source destination = none)
      (sender : From6 mem host source r) : Check6 host send useCache destination source r

/-- The test of the protocol number, as the translation writes it. -/
private theorem extension_check (p : U8) :
    ∃ named, (match p with
      | 0#uscalar => ok true
      | 43#uscalar => ok true
      | 44#uscalar => ok true
      | 46#uscalar => ok true
      | 50#uscalar => ok true
      | 51#uscalar => ok true
      | 59#uscalar => ok true
      | 60#uscalar => ok true
      | _ => ok false : Result Bool) = ok named ∧ (named = true ↔ extensionProtocol6 p) := by
  unfold extensionProtocol6
  split
  case h_9 => exact ⟨false, rfl, by simp_all [UScalar.eq_equiv]; exact ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩⟩
  all_goals exact ⟨true, rfl, by decide⟩

/-- The test of the options, as the translation writes it. -/
private theorem options_check (options : fictionet_interface_datagrams.Leading) :
    ∃ front, options.octets = ok front ∧ ((front != 0#usize) = true ↔ options.len ≠ 0#u8) :=
  ⟨_, rfl, by simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv]; scalar_tac⟩

/-- Whether the host sends from an assigned address, as the translation reads it. -/
private theorem check_sender (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (source : U128) (r : Answer6) :
    (do
      let held ← Host.holds6 mem host source
      if held then ok (.Ok none) else do
      let accepted ← v6.Host.any_ip_ours6 mem host source
      if accepted then ok (.Ok none) else do
      let tested ← Host.testing6 mem host source
      if tested then ok (.Err .Later) else ok (.Err (.Never .Arguments))) = ok r ↔ From6 mem host source r := by
  constructor
  · intro run
    obtain ⟨held, holds, run⟩ := CodecMeaning.bind_eq_ok run
    cases held with
    | true => cases Library.ok_inj run; exact .held holds
    | false =>
      obtain ⟨accepted, ours, run⟩ := CodecMeaning.bind_eq_ok run
      cases accepted with
      | true => cases Library.ok_inj run; exact .anyIp holds ours
      | false =>
        simp only [testing6_effect, bind_ok, ← apply_ite ok, Bool.false_eq_true, ↓reduceIte] at run
        cases Library.ok_inj run
        rw [← apply_ite]
        exact .later holds ours rfl
  · intro run
    cases run with
    | held holds => simp [holds]
    | anyIp holds ours => simp [holds, ours]
    | later holds ours turned => subst turned; simp [holds, ours, testing6_effect]; split <;> rfl

theorem check_send6_effect (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) (destination : U128) (useCache : Bool) (r : Answer6) :
    Host.check_send6 mem host send destination useCache = ok r ↔
      Route6ForRun (Check6 mem host send useCache destination) host.config.loopback send destination r := by
  obtain ⟨front, count, none_⟩ := options_check send.options
  obtain ⟨named, check, extension⟩ := extension_check send.protocol
  unfold Host.check_send6
  constructor
  · intro run
    split at run
    next s source => cases Library.ok_inj run; exact .v4Source source
    next s source =>
      simp only [count, bind_ok] at run
      split at run
      next options => cases Library.ok_inj run; exact .extension source (.inl (none_.mp options))
      next bare =>
      obtain ⟨_, again, run⟩ := CodecMeaning.bind_eq_ok run
      cases Library.ok_inj (check.symm.trans again)
      split at run
      next isExtension => cases Library.ok_inj run; exact .extension source (.inr (extension.mp isExtension))
      next plain =>
        have plain := not_or.mpr ⟨fun e => bare (none_.mpr e), fun e => plain (extension.mpr e)⟩
        obtain ⟨high16, scopeShift, run⟩ := CodecMeaning.bind_eq_ok run
        simp only [lift, bind_ok] at run
        obtain ⟨high8, topShift, run⟩ := CodecMeaning.bind_eq_ok run
        split at run
        next refused => cases Library.ok_inj run; exact .badDestination source plain scopeShift topShift refused
        next allowed =>
        obtain ⟨first, sourceTop, run⟩ := CodecMeaning.bind_eq_ok run
        split at run
        next refused => cases Library.ok_inj run; exact .badSource source plain scopeShift topShift allowed sourceTop refused
        next sourceAllowed =>
        refine .checked source plain scopeShift topShift allowed sourceTop sourceAllowed ?_
        split at run
        next zero =>
          obtain ⟨initial, initialization, run⟩ := CodecMeaning.bind_eq_ok run
          cases initial with
          | true => cases Library.ok_inj run; exact .unspecified zero initialization
          | false => cases Library.ok_inj run; exact .unspecifiedRefused zero initialization
        next assigned =>
          cases useCache with
          | false => exact .sender assigned nofun ((check_sender mem host _ r).mp run)
          | true =>
            rcases last : host.last6 with ⟨lastSource, lastDestination, _ | hop⟩ <;>
              simp only [↓reduceIte, last, uncurry_apply_pair] at run
            · exact .sender assigned (fun _ => by simp only [cachedHop6, last]) ((check_sender mem host _ r).mp run)
            · split at run
              next hit =>
                obtain ⟨address, made, run⟩ := CodecMeaning.bind_eq_ok run
                cases Library.ok_inj run
                exact .cached assigned rfl (by simp only [cachedHop6, last]; exact ite_eq_left (by simpa using hit)) made
              next miss =>
                exact .sender assigned (fun _ => by simp only [cachedHop6, last]; exact ite_eq_right (by simpa using miss))
                  ((check_sender mem host _ r).mp run)
  · intro run
    cases run with
    | v4Source source => simp [source]
    | extension source isExtension =>
      simp only [source, count, bind_ok]
      by_cases options : send.options.len = 0#u8
      · simp only [mt none_.mp (not_not.mpr options)]
        refine Library.bind_eq_ok.mpr ⟨_, check, ?_⟩
        simp [extension.mpr (isExtension.resolve_left (not_not.mpr options))]
      · exact ite_eq_left (none_.mpr options)
    | badDestination source plain scopeShift topShift refused =>
      simp only [source, count, bind_ok, mt none_.mp (not_or.mp plain).1]
      refine Library.bind_eq_ok.mpr ⟨_, check, ?_⟩
      simp only [mt extension.mp (not_or.mp plain).2, scopeShift, lift, bind_ok, topShift]
      exact ite_eq_left refused
    | badSource source plain scopeShift topShift allowed sourceTop refused =>
      simp only [source, count, bind_ok, mt none_.mp (not_or.mp plain).1]
      refine Library.bind_eq_ok.mpr ⟨_, check, ?_⟩
      simp only [mt extension.mp (not_or.mp plain).2, scopeShift, lift, bind_ok, topShift, sourceTop]
      exact (ite_eq_right allowed).trans (ite_eq_left refused)
    | checked source plain scopeShift topShift allowed sourceTop sourceAllowed pick =>
      simp only [source, count, bind_ok, mt none_.mp (not_or.mp plain).1]
      refine Library.bind_eq_ok.mpr ⟨_, check, ?_⟩
      simp only [mt extension.mp (not_or.mp plain).2, scopeShift, lift, bind_ok, topShift, sourceTop]
      refine (ite_eq_right allowed).trans ((ite_eq_right sourceAllowed).trans ?_)
      cases pick with
      | unspecified zero initialization =>
        exact (ite_eq_left zero).trans (Library.bind_eq_ok.mpr ⟨_, initialization, rfl⟩)
      | unspecifiedRefused zero initialization =>
        exact (ite_eq_left zero).trans (Library.bind_eq_ok.mpr ⟨_, initialization, rfl⟩)
      | cached assigned asked cache made =>
        refine (ite_eq_right assigned).trans ((ite_eq_left asked).trans ?_)
        rcases last : host.last6 with ⟨lastSource, lastDestination, _ | hop⟩ <;> simp only [cachedHop6, last] at cache
        · cases cache
        · split at cache
          next hit =>
            cases cache
            exact (ite_eq_left (by simpa using hit)).trans (Library.bind_eq_ok.mpr ⟨_, made, rfl⟩)
          next => cases cache
      | sender assigned cache sender =>
        have answer := (check_sender mem host _ r).mpr sender
        refine (ite_eq_right assigned).trans ?_
        cases useCache with
        | false => exact answer
        | true =>
          have cache := cache rfl
          rcases last : host.last6 with ⟨lastSource, lastDestination, _ | hop⟩ <;> simp only [cachedHop6, last] at cache
          · exact answer
          · split at cache
            next => cases cache
            next miss => exact (ite_eq_left rfl).trans ((ite_eq_right (by simpa using miss)).trans answer)

theorem route6_for_effect (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) (destination : U128) (r : Answer6) :
    Host.route6_for mem host send destination = ok r ↔ Route6OutRun mem host send destination r := by
  unfold Host.route6_for
  constructor
  · intro run
    obtain ⟨answer, checked, run⟩ := CodecMeaning.bind_eq_ok run
    cases (check_send6_effect mem host send destination true answer).mp checked with
    | v4Source source => cases Library.ok_inj run; exact .v4Source source
    | extension source extension => cases Library.ok_inj run; exact .extension source extension
    | badDestination source plain scopeShift topShift refused =>
      cases Library.ok_inj run; exact .badDestination source plain scopeShift topShift refused
    | badSource source plain scopeShift topShift allowed sourceTop refused =>
      cases Library.ok_inj run; exact .badSource source plain scopeShift topShift allowed sourceTop refused
    | checked source plain scopeShift topShift allowed sourceTop sourceAllowed pick =>
      refine .checked source plain scopeShift topShift allowed sourceTop sourceAllowed ?_
      cases pick with
      | unspecified zero initialization =>
        obtain ⟨hop, route, run⟩ := CodecMeaning.bind_eq_ok run
        cases Library.ok_inj run
        exact .unspecified zero initialization route
      | unspecifiedRefused zero initialization => cases Library.ok_inj run; exact .unspecifiedRefused zero initialization
      | cached assigned _ cache made => cases Library.ok_inj run; exact .cached assigned cache made
      | sender assigned cache sender =>
        refine .lookup assigned (cache rfl) ?_
        cases sender with
        | later holds ours turned => cases Library.ok_inj run; exact .later holds ours turned
        | held holds =>
          obtain ⟨hop, route, run⟩ := CodecMeaning.bind_eq_ok run
          cases Library.ok_inj run
          exact .held holds route
        | anyIp holds ours =>
          obtain ⟨hop, route, run⟩ := CodecMeaning.bind_eq_ok run
          cases Library.ok_inj run
          exact .anyIp holds ours route
  · intro run
    have back := fun answer => (check_send6_effect mem host send destination true answer).mpr
    cases run with
    | v4Source source => simp [back _ (.v4Source source)]
    | extension source extension => simp [back _ (.extension source extension)]
    | badDestination source plain scopeShift topShift refused =>
      simp [back _ (.badDestination source plain scopeShift topShift refused)]
    | badSource source plain scopeShift topShift allowed sourceTop refused =>
      simp [back _ (.badSource source plain scopeShift topShift allowed sourceTop refused)]
    | checked source plain scopeShift topShift allowed sourceTop sourceAllowed pick =>
      have back := fun answer pick => back answer (.checked source plain scopeShift topShift allowed sourceTop sourceAllowed pick)
      cases pick with
      | unspecified zero initialization route => simp [back _ (.unspecified zero initialization), route]
      | unspecifiedRefused zero initialization => simp [back _ (.unspecifiedRefused zero initialization)]
      | cached assigned cache made => simp [back _ (.cached assigned rfl cache made)]
      | lookup assigned cache lookup =>
        cases lookup with
        | held holds route => simp [back _ (.sender assigned (fun _ => cache) (.held holds)), route]
        | anyIp holds ours route => simp [back _ (.sender assigned (fun _ => cache) (.anyIp holds ours)), route]
        | later holds ours turned => simp [back _ (.sender assigned (fun _ => cache) (.later holds ours turned))]

end IpEffect
