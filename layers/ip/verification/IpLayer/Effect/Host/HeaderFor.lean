import FictionetLayerIp
import CodecMeaning
import IpLayer.Effect.Host.HeaderAnyIp4

/-! # `Host::header_for`, the one place proofs read it

`header_for` gives the header a send gets, or why it is refused or must
wait. An IPv4 destination needs an IPv4 source. With a TTL of zero the send
is refused. A source in `0/8` is allowed only for the DHCP broadcast an
initializing host sends (`initialization4`); a source the host holds is
allowed; a source it accepts under its any-IP rule gets its header from
`header_any_ip4`; any other source is refused. For an allowed source a
destination in `0/8` or `127/8` is refused; otherwise the next hop is the
last-route cache's when it names this destination and the source is not
`0/8`, else the route table's, and `header_to` makes the header at the
destination's path limit. An IPv6 destination gets the next hop
`hop6_for` finds (or its refusal), and `header_to` makes the header at the
host's IPv6 payload limit.

`header_for_effect` states a run as `HeaderForRun`. It is the only proof
that unfolds `Host.header_for`. The translation writes the IPv4 tail (the
destination check, the next hop, the header) twice; here it is `Route4`
once, with the next hop as `Hop4`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)

local notation "Answer" => fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
  fictionet_interface_datagrams.SendRefusal

/-- The TTL an IPv4 send gets: its own hop limit, or the host's default. -/
def ttl4 (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (send : fictionet_interface_datagrams.IpSend U32 Unit) :
    U8 :=
  send.hop_limit.getD host.config.hop_limit

/-- The next hop the last-route cache `last` holds for `destination`. -/
def cachedHop4 (last : U32 × Option U32) (destination : U32) : Option U32 :=
  match last.2 with
  | some hop => if last.1 = destination then some hop else none
  | none => none

/-- The IPv4 next hop of a send whose source's first octet is `top`: the cache's when the
source is not in `0/8` and the cache names the destination, else the route table's. -/
inductive Hop4 (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (top source destination : U32) (tos : U8) :
    Option U32 → Prop
  /-- The route table's next hop. -/
  | lookup {hop : Option U32} (fresh : top = 0#u32 ∨ cachedHop4 host.last4 destination = none)
      (route : Host.next_hop4_for_at mem host source destination tos host.now = ok hop) :
      Hop4 host top source destination tos hop
  /-- The cache's next hop. -/
  | cached {hop : U32} (assigned : top ≠ 0#u32) (cache : cachedHop4 host.last4 destination = some hop) :
      Hop4 host top source destination tos (some hop)

/-- The IPv4 tail of `header_for` for an allowed source. -/
inductive Route4 (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (send : fictionet_interface_datagrams.IpSend U32 Unit) (top source destination : U32) :
    Answer → Prop
  /-- A destination in `0/8` or `127/8`: refused. -/
  | badDestination {first : U32} (destinationTop : destination >>> 24#i32 = ok first)
      (refused : first = 0#u32 ∨ first = 127#u32) :
      Route4 host send top source destination (.Never .Arguments)
  /-- The header toward the next hop. -/
  | routed {first most : U32} {hop : Option U32} {address : Option fictionet_core.addresses.Address}
      {r : Answer}
      (destinationTop : destination >>> 24#i32 = ok first)
      (notZero : first ≠ 0#u32) (notLoopback : first ≠ 127#u32)
      (found : Hop4 mem host top source destination send.tos hop)
      (made : Address4 hop address)
      (limit : Host.payload_max4 mem host destination = ok most)
      (header : header_to send v4.HEADER most address = ok r) :
      Route4 host send top source destination r

/-- What `Host.header_for mem host send` answers. -/
inductive HeaderForRun (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (send : fictionet_interface_datagrams.IpSend U32 Unit) : Answer → Prop
  /-- An IPv4 destination and an IPv6 source: refused. -/
  | mixed {d : Std.Array U8 4#usize} {s : Std.Array U8 16#usize}
      (destination : send.destination = .V4 d) (source : send.source = .V6 s) :
      HeaderForRun host send (.Never .Arguments)
  /-- A TTL of zero: refused. -/
  | zeroTtl {d s : Std.Array U8 4#usize}
      (destination : send.destination = .V4 d) (source : send.source = .V4 s)
      (ttl : ttl4 host send = 0#u8) : HeaderForRun host send (.Never .Arguments)
  /-- A source in `0/8` of a send that is not an initializing host's broadcast: refused. -/
  | unspecifiedRefused {d s : Std.Array U8 4#usize} {top : U32}
      (destination : send.destination = .V4 d) (source : send.source = .V4 s)
      (ttl : ttl4 host send ≠ 0#u8)
      (sourceTop : core.num.U32.from_be_bytes s >>> 24#i32 = ok top) (zero : top = 0#u32)
      (initialization : initialization4 send (core.num.U32.from_be_bytes s)
        (core.num.U32.from_be_bytes d) = ok false) :
      HeaderForRun host send (.Never .Arguments)
  /-- A source in `0/8` of an initializing host's broadcast: the IPv4 tail. -/
  | unspecified {d s : Std.Array U8 4#usize} {top : U32} {r : Answer}
      (destination : send.destination = .V4 d) (source : send.source = .V4 s)
      (ttl : ttl4 host send ≠ 0#u8)
      (sourceTop : core.num.U32.from_be_bytes s >>> 24#i32 = ok top) (zero : top = 0#u32)
      (initialization : initialization4 send (core.num.U32.from_be_bytes s)
        (core.num.U32.from_be_bytes d) = ok true)
      (route : Route4 mem host send top (core.num.U32.from_be_bytes s) (core.num.U32.from_be_bytes d) r) :
      HeaderForRun host send r
  /-- A source the host holds: the IPv4 tail. -/
  | held {d s : Std.Array U8 4#usize} {top : U32} {r : Answer}
      (destination : send.destination = .V4 d) (source : send.source = .V4 s)
      (ttl : ttl4 host send ≠ 0#u8)
      (sourceTop : core.num.U32.from_be_bytes s >>> 24#i32 = ok top) (assigned : top ≠ 0#u32)
      (holds : Host.holds4 mem host (core.num.U32.from_be_bytes s) = ok true)
      (route : Route4 mem host send top (core.num.U32.from_be_bytes s) (core.num.U32.from_be_bytes d) r) :
      HeaderForRun host send r
  /-- A source the host accepts under its any-IP rule: `header_any_ip4`. -/
  | anyIp {d s : Std.Array U8 4#usize} {top : U32} {r : Answer}
      (destination : send.destination = .V4 d) (source : send.source = .V4 s)
      (ttl : ttl4 host send ≠ 0#u8)
      (sourceTop : core.num.U32.from_be_bytes s >>> 24#i32 = ok top) (assigned : top ≠ 0#u32)
      (holds : Host.holds4 mem host (core.num.U32.from_be_bytes s) = ok false)
      (ours : v4.Host.any_ip_ours4 mem host (core.num.U32.from_be_bytes s) = ok true)
      (header : Host.header_any_ip4 mem host send (core.num.U32.from_be_bytes d) = ok r) :
      HeaderForRun host send r
  /-- Any other source: refused. -/
  | unowned {d s : Std.Array U8 4#usize} {top : U32}
      (destination : send.destination = .V4 d) (source : send.source = .V4 s)
      (ttl : ttl4 host send ≠ 0#u8)
      (sourceTop : core.num.U32.from_be_bytes s >>> 24#i32 = ok top) (assigned : top ≠ 0#u32)
      (holds : Host.holds4 mem host (core.num.U32.from_be_bytes s) = ok false)
      (ours : v4.Host.any_ip_ours4 mem host (core.num.U32.from_be_bytes s) = ok false) :
      HeaderForRun host send (.Never .Arguments)
  /-- An IPv6 destination with a next hop (or none): the header at the IPv6 payload limit. -/
  | v6 {d : Std.Array U8 16#usize} {hop : Option fictionet_core.addresses.Address} {r : Answer}
      (destination : send.destination = .V6 d)
      (found : Host.hop6_for mem host send (core.num.U128.from_be_bytes d) = ok (.Ok hop))
      (header : header_to send v6.HEADER host.payload_max.2 hop = ok r) : HeaderForRun host send r
  /-- An IPv6 destination `hop6_for` refuses: its answer. -/
  | v6Refused {d : Std.Array U8 16#usize} {r : Answer} (destination : send.destination = .V6 d)
      (found : Host.hop6_for mem host send (core.num.U128.from_be_bytes d) = ok (.Err r)) :
      HeaderForRun host send r

private theorem send_eta (send : fictionet_interface_datagrams.IpSend U32 Unit)
    {a b : fictionet_core.addresses.Address} {o : Option U8}
    (source : send.source = a) (destination : send.destination = b) (hopLimit : send.hop_limit = o) :
    ({ send with source := a, destination := b, hop_limit := o, options := () } :
      fictionet_interface_datagrams.IpSend U32 Unit) = send := by
  subst source destination hopLimit
  rfl

set_option hygiene false in
/-- The IPv4 tail, read off the translation (written twice there). -/
local macro "route4_to_run" : tactic => `(tactic| (
  obtain ⟨first, destinationTop, run⟩ := CodecMeaning.bind_eq_ok run
  split at run
  next refused =>
    simp only [ok.injEq] at run
    subst run
    exact .badDestination destinationTop (by simpa only [Bool.or_eq_true, decide_eq_true_eq] using refused)
  next allowed =>
    have notZero : first ≠ 0#u32 := fun e => allowed (by simp only [e, decide_true, Bool.true_or])
    have notLoopback : first ≠ 127#u32 := fun e => allowed (by simp only [e, decide_true, Bool.or_true])
    obtain ⟨⟨cache, hop⟩, found, afterHop⟩ := CodecMeaning.bind_eq_ok run
    try simp only [uncurry_apply_pair] at afterHop
    obtain ⟨address, addressed, afterAddress⟩ := CodecMeaning.bind_eq_ok afterHop
    obtain ⟨most, limit, header⟩ := CodecMeaning.bind_eq_ok afterAddress
    have made : Address4 hop address := by
      cases hop with
      | none =>
        simp only [ok.injEq] at addressed
        subst addressed
        exact .none
      | some nextHop =>
        dsimp only at addressed
        obtain ⟨a, made, addressed⟩ := CodecMeaning.bind_eq_ok addressed
        simp only [ok.injEq] at addressed
        subst addressed
        exact .some made
    first
    | (obtain ⟨hop1, route, found⟩ := CodecMeaning.bind_eq_ok found
       simp only [ok.injEq, Prod.mk.injEq] at found
       obtain ⟨rfl, rfl⟩ := found
       have limit : Host.payload_max4 mem host _ = ok _ := limit
       exact .routed destinationTop notZero notLoopback (.lookup (.inl zero) route) made limit header)
    | (rcases last : host.last4 with ⟨lastDestination, lastHop⟩
       rw [last] at found
       simp only [uncurry_apply_pair] at found
       obtain ⟨pick, picked, found⟩ := CodecMeaning.bind_eq_ok found
       simp only [ok.injEq, Prod.mk.injEq] at found
       obtain ⟨kept, rfl⟩ := found
       subst kept
       rw [← last] at limit
       have limit : Host.payload_max4 mem host _ = ok _ := limit
       cases lastHop with
       | none =>
         dsimp only at picked
         exact .routed destinationTop notZero notLoopback
           (.lookup (.inr (by simp only [cachedHop4, last])) picked) made limit header
       | some nextHop =>
         dsimp only at picked
         split at picked
         next hit =>
           simp only [ok.injEq] at picked
           subst picked
           exact .routed destinationTop notZero notLoopback
             (.cached assigned (by simp only [cachedHop4, last, hit, ↓reduceIte])) made limit header
         next miss =>
           exact .routed destinationTop notZero notLoopback
             (.lookup (.inr (by simp only [cachedHop4, last, miss, ↓reduceIte])) picked) made limit header)))

theorem header_for_to_run {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {send : fictionet_interface_datagrams.IpSend U32 Unit} {r : Answer}
    (run : Host.header_for mem host send = ok r) : HeaderForRun mem host send r := by
  unfold Host.header_for at run
  cases destination : send.destination with
  | V4 d =>
    rw [destination] at run
    dsimp only at run
    cases source : send.source with
    | V6 s =>
      rw [source] at run
      simp only [ok.injEq] at run
      subst run
      exact .mixed destination source
    | V4 s =>
      rw [source] at run
      dsimp only at run
      obtain ⟨⟨self1, limit, ttl⟩, limits, run⟩ := CodecMeaning.bind_eq_ok run
      obtain ⟨rfl, rfl, rfl⟩ : host = self1 ∧ send.hop_limit = limit ∧ ttl4 host send = ttl := by
        cases hopLimit : send.hop_limit with
        | none =>
          rw [hopLimit] at limits
          simp only [ok.injEq, Prod.mk.injEq] at limits
          obtain ⟨rfl, rfl, rfl⟩ := limits
          simp only [ttl4, hopLimit, Option.getD_none, and_self]
        | some k =>
          rw [hopLimit] at limits
          simp only [ok.injEq, Prod.mk.injEq] at limits
          obtain ⟨rfl, rfl, rfl⟩ := limits
          simp only [ttl4, hopLimit, Option.getD_some, and_self]
      simp only [uncurry_apply_pair] at run
      rw [send_eta send source destination rfl] at run
      split at run
      next zero =>
        simp only [ok.injEq] at run
        subst run
        exact .zeroTtl destination source zero
      next ttl =>
        simp only [lift, bind_ok] at run
        obtain ⟨top, sourceTop, run⟩ := CodecMeaning.bind_eq_ok run
        split at run
        next zero =>
          obtain ⟨initial, initialization, run⟩ := CodecMeaning.bind_eq_ok run
          cases initial with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at run
            subst run
            exact .unspecifiedRefused destination source ttl sourceTop zero initialization
          | true =>
            simp only [↓reduceIte] at run
            refine .unspecified destination source ttl sourceTop zero initialization ?_
            route4_to_run
        next assigned =>
          obtain ⟨isHeld, holds, run⟩ := CodecMeaning.bind_eq_ok run
          cases isHeld with
          | true =>
            simp only [↓reduceIte] at run
            refine .held destination source ttl sourceTop assigned holds ?_
            route4_to_run
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at run
            obtain ⟨accepted, ours, run⟩ := CodecMeaning.bind_eq_ok run
            cases accepted with
            | true =>
              simp only [↓reduceIte] at run
              exact .anyIp destination source ttl sourceTop assigned holds ours run
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at run
              subst run
              exact .unowned destination source ttl sourceTop assigned holds ours
  | V6 d =>
    rw [destination] at run
    dsimp only at run
    simp only [lift, bind_ok, send_eta send rfl destination rfl] at run
    obtain ⟨answer, found, run⟩ := CodecMeaning.bind_eq_ok run
    cases answer with
    | Ok hop =>
      dsimp only at run
      rcases payload : host.payload_max with ⟨most4, most6⟩
      rw [payload] at run
      exact .v6 destination found (by rw [payload]; exact run)
    | Err refusal =>
      simp only [ok.injEq] at run
      subst run
      exact .v6Refused destination found

set_option hygiene false in
/-- The next hop's address, the path limit and the header, written back into the translation. -/
local macro "tail4_of_run" : tactic => `(tactic| (
  cases made with
  | none =>
    simp only [bind_ok]
    erw [limit]
    simp only [bind_ok, header]
  | some made =>
    simp only [made, bind_ok]
    erw [limit]
    simp only [bind_ok, header]))

set_option hygiene false in
/-- The IPv4 tail, written back into the translation. -/
local macro "route4_of_run" : tactic => `(tactic| (
  cases route with
  | @badDestination first destinationTop refused =>
    have cond : (decide (first = 0#u32) || decide (first = 127#u32)) = true := by
      simpa only [Bool.or_eq_true, decide_eq_true_eq] using refused
    simp only [destinationTop, bind_ok, cond, ↓reduceIte]
  | @routed first _ _ _ _ destinationTop notZero notLoopback found made limit header =>
    have cond : (decide (first = 0#u32) || decide (first = 127#u32)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨notZero, notLoopback⟩
    simp only [destinationTop, bind_ok, cond, Bool.false_eq_true, ↓reduceIte]
    cases found with
    | lookup fresh route =>
      first
      | (simp only [route, bind_ok, uncurry_apply_pair]
         tail4_of_run)
      | (have missing := fresh.resolve_left assigned
         rcases last : host.last4 with ⟨lastDestination, lastHop⟩
         rw [last] at missing
         cases lastHop with
         | none =>
           simp only [uncurry_apply_pair, route, bind_ok]
           rw [← last]
           tail4_of_run
         | some nextHop =>
           simp only [cachedHop4] at missing
           split at missing
           · simp only [reduceCtorEq] at missing
           · next miss =>
             simp only [uncurry_apply_pair, miss, ↓reduceIte, route, bind_ok]
             rw [← last]
             tail4_of_run)
    | cached assigned cache =>
      first
      | exact absurd zero assigned
      | (rcases last : host.last4 with ⟨lastDestination, lastHop⟩
         rw [last] at cache
         cases lastHop with
         | none => simp only [cachedHop4, reduceCtorEq] at cache
         | some nextHop =>
           simp only [cachedHop4] at cache
           split at cache
           · next hit =>
             simp only [Option.some.injEq] at cache
             subst cache hit
             simp only [uncurry_apply_pair, ↓reduceIte, bind_ok]
             rw [← last]
             cases made with
             | some made =>
               simp only [made, bind_ok]
               erw [limit]
               simp only [bind_ok, header]
           · simp only [reduceCtorEq] at cache)))

set_option hygiene false in
/-- Past the destination, source and TTL checks of an IPv4 send. -/
local macro "v4_of_run" : tactic => `(tactic| (
  simp only [destination, source]
  cases hopLimit : send.hop_limit <;>
    simp only [ttl4, hopLimit, Option.getD_none, Option.getD_some] at ttl <;>
    simp only [bind_ok, uncurry_apply_pair, ttl, ↓reduceIte, send_eta send source destination hopLimit,
      lift, sourceTop]))

theorem header_for_of_run {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {send : fictionet_interface_datagrams.IpSend U32 Unit} {r : Answer}
    (run : HeaderForRun mem host send r) : Host.header_for mem host send = ok r := by
  unfold Host.header_for
  cases run with
  | mixed destination source => simp only [destination, source]
  | zeroTtl destination source ttl =>
    simp only [destination, source]
    cases hopLimit : send.hop_limit <;>
      simp only [ttl4, hopLimit, Option.getD_none, Option.getD_some] at ttl <;>
      simp only [bind_ok, uncurry_apply_pair, ttl, ↓reduceIte]
  | unspecifiedRefused destination source ttl sourceTop zero initialization =>
    v4_of_run
    all_goals simp only [zero, ↓reduceIte, initialization, bind_ok, Bool.false_eq_true]
  | unspecified destination source ttl sourceTop zero initialization route =>
    v4_of_run
    all_goals
      simp only [zero, ↓reduceIte, initialization, bind_ok]
      route4_of_run
  | held destination source ttl sourceTop assigned holds route =>
    v4_of_run
    all_goals
      simp only [assigned, ↓reduceIte, holds, bind_ok]
      route4_of_run
  | anyIp destination source ttl sourceTop assigned holds ours header =>
    v4_of_run
    all_goals simp only [assigned, ↓reduceIte, holds, bind_ok, Bool.false_eq_true, ours, header]
  | unowned destination source ttl sourceTop assigned holds ours =>
    v4_of_run
    all_goals simp only [assigned, ↓reduceIte, holds, bind_ok, Bool.false_eq_true, ours]
  | v6 destination found header =>
    simp only [destination, lift, bind_ok, send_eta send rfl destination rfl, found]
    rcases payload : host.payload_max with ⟨most4, most6⟩
    rw [payload] at header
    exact header
  | v6Refused destination found =>
    simp only [destination, lift, bind_ok, send_eta send rfl destination rfl, found]

theorem header_for_effect (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (send : fictionet_interface_datagrams.IpSend U32 Unit) (r : Answer) :
    Host.header_for mem host send = ok r ↔ HeaderForRun mem host send r :=
  ⟨header_for_to_run mem, header_for_of_run mem⟩

end IpEffect
