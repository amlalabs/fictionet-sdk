import TcpLayer.Lemmas.Cookie.Advertised
import TcpLayer.Top.Answers.Open

/-! # What an OPEN answers, as a call of the host

The call steps the clock first. No cause reads it, and a refusal changes nothing else. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec.HostCalls (TcpHostConfig)
open TcpLayerTopInv TcpLayerStepClock
open fictionet_interface_streams.tcp (TcpBound TcpHostAnswer)

set_option autoImplicit false

namespace TcpLayerAnswers

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s s' : Tcp M Bf Rn Rw Ow} {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)} {h : List LayerEv}
  {now : U64} {place : Usize} {answer : TcpHostAnswer}

theorem call_open_passive_says (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) {port : U16}
    {bound : TcpBound} (run : Tcp.host_call mem s now (.OpenPassive place port bound) = ok (answer, s')) :
    PassiveSays laws s place answer ∧ ∀ e, answer = .Refused e → s' = { s with clock := effNow s now } := by
  have clock := rel.clock_inv
  rw [TcpEffect.Tcp.host_call_eq, step_clock_eq, bind_ok, uncurry_apply_pair, stepped_eq] at run
  obtain ⟨said, leaves⟩ := open_passive_says (s := { s with clock := effNow s now }) laws clock.owed_start_lt
    clock.owed_cap_ok run
  exact ⟨said.of_clock, leaves⟩

theorem call_open_active_says (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    {la ra : fictionet_core.addresses.Address} {lp rp : U16}
    (run : Tcp.host_call mem s now (.OpenActive place la lp ra rp) = ok (answer, s')) :
    ActiveSays laws s place la ra lp rp answer ∧ (∀ e, answer = .Refused e → s' = { s with clock := effNow s now }) ∧
      ∀ nm, answer = .Named nm → ∃ net, network_of la ra = ok (some net) ∧ ¬ CookieQueued laws s' ⟨net, lp, rp⟩ := by
  have clock := rel.clock_inv
  obtain ⟨_, _, rows, -⟩ := rel.witness
  obtain ⟨_, count, -⟩ := rows.count_ok
  rw [TcpEffect.Tcp.host_call_eq, step_clock_eq, bind_ok, uncurry_apply_pair, stepped_eq] at run
  obtain ⟨said, leaves⟩ := open_active_says (s := { s with clock := effNow s now }) laws count clock.owed_start_lt
    clock.owed_cap_ok clock.owed_len_le (fun net => TcpLayerCookieAdvertised.deviceMss_pos net s.device_mtu
      (by rw [clock.device_mtu_eq]; exact clock.device_mtu_range)) run
  exact ⟨said.of_clock, leaves⟩

#print axioms call_open_passive_says
#print axioms call_open_active_says

end TcpLayerAnswers
