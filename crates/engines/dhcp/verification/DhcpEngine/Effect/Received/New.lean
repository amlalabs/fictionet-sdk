import FictionetEngineDhcp.Groups.Received
import DhcpEngine.Effect.Result
import DhcpEngine.Record.Build
import FictionetEngineDhcp.Groups.Received_impl_payload
import FictionetEngineDhcp.Groups.Received_new

/-! # `Received::new`, the one place proofs read it

Form: Run + iff (`ReceivedNewRun`, `received_new_effect`).

`Received::new` decodes the payload (`dhcp.decode`) and keeps the message
when it travels the right way (`dhcp.Message.direction_ok`); anything else
gives nothing. `received_new_effect` states a run as `ReceivedNewRun`. It is
the only proof that unfolds `Received.new`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B : Type _} (asRef : core.convert.AsRef B (Slice U8))

/-- A run of `Received::new`: one constructor per outcome. -/
inductive ReceivedNewRun (p : B) : Option (Received B) → Prop
  | undecoded {sl : Slice U8} {e : dhcp.Reject} (bytes : asRef.as_ref p = ok sl)
      (decode : dhcp.decode sl = ok (.Err e)) : ReceivedNewRun p none
  | wrong_way {sl : Slice U8} {rd : dhcp.Message} (bytes : asRef.as_ref p = ok sl)
      (decode : dhcp.decode sl = ok (.Ok rd)) (direction : dhcp.Message.direction_ok rd = ok false) :
      ReceivedNewRun p none
  | built {sl : Slice U8} {rd : dhcp.Message} (bytes : asRef.as_ref p = ok sl)
      (decode : dhcp.decode sl = ok (.Ok rd)) (direction : dhcp.Message.direction_ok rd = ok true) :
      ReceivedNewRun p (some (DhcpBuild.received p rd))

/-- The effect lemma of `Received::new`. -/
theorem received_new_effect (p : B) (r : Option (Received B)) :
    Received.new asRef p = ok r ↔ ReceivedNewRun asRef p r := by
  unfold Received.new
  constructor
  · intro h
    obtain ⟨sl, hs, h⟩ := bind_eq_ok.mp h
    obtain ⟨d, hd, h⟩ := bind_eq_ok.mp h
    cases d with
    | Err e => rw [← ok_inj h]; exact .undecoded hs hd
    | Ok rd =>
      obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
      cases b with
      | false => rw [← ok_inj h]; exact .wrong_way hs hd hb
      | true => rw [← ok_inj h]; exact .built hs hd hb
  · intro run
    cases run with
    | undecoded hs hd => exact bind_eq_ok.mpr ⟨_, hs, bind_eq_ok.mpr ⟨_, hd, rfl⟩⟩
    | wrong_way hs hd hb =>
      exact bind_eq_ok.mpr ⟨_, hs, bind_eq_ok.mpr ⟨_, hd, bind_eq_ok.mpr ⟨_, hb, rfl⟩⟩⟩
    | built hs hd hb =>
      exact bind_eq_ok.mpr ⟨_, hs, bind_eq_ok.mpr ⟨_, hd, bind_eq_ok.mpr ⟨_, hb, rfl⟩⟩⟩

end DhcpEffect
