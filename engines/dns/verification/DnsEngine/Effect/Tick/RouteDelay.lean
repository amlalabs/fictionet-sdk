import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind

/-! # `Dns::route_delay`, the one place proofs read it

`route_delay route` is how long a send on `route` waits for its reply: on
UDP, `Config::udp_delay` of the round trip `predicted` for the route's two
endpoints; on TCP, the configured `tcp_wait`. `route_delay_effect` states a
run as `RouteDelayRun`; this file is the only proof that unfolds
`tick.Dns.route_delay`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Tick

variable {L S A C Q P X : Usize}

/-- What a run of `route_delay` answered. -/
inductive RouteDelayRun (s : Dns L S A C Q P X) : Route → U64 → Prop
  | udp {loc rem : Endpoint} {predicted d : U64}
      (predict : rtt.Dns.predicted s loc rem = ok predicted)
      (delay : Config.udp_delay s.config predicted = ok d) :
      RouteDelayRun s (.Udp loc rem) d
  | tcp {key : U64} : RouteDelayRun s (.Tcp key) s.config.tcp_wait

/-- The effect lemma of `Dns::route_delay`. -/
theorem route_delay_effect (s : Dns L S A C Q P X) (route : Route) (d : U64) :
    tick.Dns.route_delay s route = ok d ↔ RouteDelayRun s route d := by
  unfold tick.Dns.route_delay
  cases route with
  | Udp loc rem =>
    constructor
    · intro h
      obtain ⟨predicted, hp, h⟩ := bind_ok_inv h
      exact .udp hp h
    · intro run
      cases run with
      | udp predict delay => simp only [predict, bind_ok, delay]
  | Tcp key =>
    constructor
    · intro h; rw [← ok_inj h]; exact .tcp
    · intro run; cases run; rfl

/-- On TCP the wait is `tcp_wait`. -/
theorem route_delay_tcp (s : Dns L S A C Q P X) (key : U64) :
    tick.Dns.route_delay s (.Tcp key) = ok s.config.tcp_wait :=
  (route_delay_effect s _ _).mpr .tcp

end DnsEffect.Tick
