import FictionetLayerIp
import Library

/-! Only a validated header without a source route proceeds to IPv4 ingress.
`taken_ingress_effect` is the only proof that reads the translated wrapper. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

inductive TakenIngressRun (packet : Slice U8) : Option fictionet_proto_ip.ipv4.Header → Prop
  | invalid (parsed : v4.taken packet = ok none) : TakenIngressRun packet none
  | blocked {header : fictionet_proto_ip.ipv4.Header}
      (parsed : v4.taken packet = ok (some header))
      (routed : v4.source_routed header packet = ok true) : TakenIngressRun packet none
  | accepted {header : fictionet_proto_ip.ipv4.Header}
      (parsed : v4.taken packet = ok (some header))
      (noSourceRoute : v4.source_routed header packet = ok false) : TakenIngressRun packet (some header)

theorem taken_ingress_effect (packet : Slice U8) (result : Option fictionet_proto_ip.ipv4.Header) :
    v4.taken_ingress packet = ok result ↔ TakenIngressRun packet result := by
  unfold v4.taken_ingress
  constructor
  · intro run
    obtain ⟨parsed, parsedRun, rest⟩ := Library.bind_ok_inv run
    cases parsed with
    | none =>
      obtain rfl := Library.ok_inj rest
      exact .invalid parsedRun
    | some header =>
      obtain ⟨routed, routeRun, final⟩ := Library.bind_ok_inv rest
      cases routed with
      | false =>
        obtain rfl := Library.ok_inj final
        exact .accepted parsedRun routeRun
      | true =>
        obtain rfl := Library.ok_inj final
        exact .blocked parsedRun routeRun
  · intro run
    cases run with
    | invalid parsed => rw [parsed, bind_ok]
    | blocked parsed routed =>
      rw [parsed, bind_ok]
      dsimp only
      simp only [routed, bind_ok, ↓reduceIte]
    | accepted parsed noSourceRoute =>
      rw [parsed, bind_ok]
      dsimp only
      simp only [noSourceRoute, bind_ok, Bool.false_eq_true, ↓reduceIte]

end IpEffect
