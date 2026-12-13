import FictionetLayerIp
import CodecMeaning

/-! # `Host::hop6_for`, the one place proofs read it

`hop6_for` is `route6_for` with the path limit applied: what `route6_for`
refuses stays refused, no next hop stays no next hop, and a next hop is
kept only when the payload fits the destination's path limit
(`payload_max6`); a payload over it is refused (`TooLarge`).

`hop6_for_effect` states a run as `Hop6ForRun`. It is the only proof that
unfolds `Host.hop6_for`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)

/-- What `Host.hop6_for mem host send destination` answers. -/
inductive Hop6ForRun (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (send : fictionet_interface_datagrams.IpSend U32 Unit) (destination : U128) :
    core.result.Result (Option fictionet_core.addresses.Address)
      (fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
        fictionet_interface_datagrams.SendRefusal) → Prop
  /-- `route6_for` refuses: the same refusal. -/
  | refused {answer : fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
        fictionet_interface_datagrams.SendRefusal}
      (route : Host.route6_for mem host send destination = ok (.Err answer)) :
      Hop6ForRun host send destination (.Err answer)
  /-- `route6_for` finds no next hop. -/
  | noHop {most : U32} (route : Host.route6_for mem host send destination = ok (.Ok none))
      (limit : Host.payload_max6 mem host destination = ok most) :
      Hop6ForRun host send destination (.Ok none)
  /-- A next hop, and a payload over the path limit: refused. -/
  | tooLarge {nextHop : fictionet_core.addresses.Address} {most : U32}
      (route : Host.route6_for mem host send destination = ok (.Ok (some nextHop)))
      (limit : Host.payload_max6 mem host destination = ok most) (over : send.payload > most) :
      Hop6ForRun host send destination (.Err (.Never (.TooLarge most)))
  /-- A next hop, and a payload within the path limit. -/
  | fits {nextHop : fictionet_core.addresses.Address} {most : U32}
      (route : Host.route6_for mem host send destination = ok (.Ok (some nextHop)))
      (limit : Host.payload_max6 mem host destination = ok most) (within : ¬ send.payload > most) :
      Hop6ForRun host send destination (.Ok (some nextHop))

theorem hop6_for_to_run {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {send : fictionet_interface_datagrams.IpSend U32 Unit} {destination : U128}
    {r : core.result.Result (Option fictionet_core.addresses.Address)
      (fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
        fictionet_interface_datagrams.SendRefusal)}
    (run : Host.hop6_for mem host send destination = ok r) : Hop6ForRun mem host send destination r := by
  unfold Host.hop6_for at run
  obtain ⟨found, route, run⟩ := CodecMeaning.bind_eq_ok run
  cases found with
  | Err answer =>
    simp only [ok.injEq] at run
    subst run
    exact .refused route
  | Ok hop =>
    dsimp only at run
    obtain ⟨most, limit, run⟩ := CodecMeaning.bind_eq_ok run
    cases hop with
    | none =>
      simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        ok.injEq] at run
      subst run
      exact .noHop route limit
    | some nextHop =>
      simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte] at run
      by_cases over : send.payload > most
      · simp only [over, ↓reduceIte, ok.injEq] at run
        subst run
        exact .tooLarge route limit over
      · simp only [over, ↓reduceIte, ok.injEq] at run
        subst run
        exact .fits route limit over

theorem hop6_for_of_run {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {send : fictionet_interface_datagrams.IpSend U32 Unit} {destination : U128}
    {r : core.result.Result (Option fictionet_core.addresses.Address)
      (fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
        fictionet_interface_datagrams.SendRefusal)}
    (run : Hop6ForRun mem host send destination r) : Host.hop6_for mem host send destination = ok r := by
  unfold Host.hop6_for
  cases run with
  | refused route => simp only [route, bind_ok]
  | noHop route limit =>
    simp only [route, bind_ok, limit, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte]
  | tooLarge route limit over =>
    simp only [route, bind_ok, core.option.Option.is_some, Option.isSome_some, ↓reduceIte, limit, over]
  | fits route limit within =>
    simp only [route, bind_ok, core.option.Option.is_some, Option.isSome_some, ↓reduceIte, limit,
      within]

theorem hop6_for_effect (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (send : fictionet_interface_datagrams.IpSend U32 Unit) (destination : U128)
    (r : core.result.Result (Option fictionet_core.addresses.Address)
      (fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
        fictionet_interface_datagrams.SendRefusal)) :
    Host.hop6_for mem host send destination = ok r ↔ Hop6ForRun mem host send destination r :=
  ⟨hop6_for_to_run mem, hop6_for_of_run mem⟩

end IpEffect
