import FictionetEngineDhcp.Groups.Client_locate
import DhcpEngine.Effect.Result
import FictionetEngineDhcp.Groups.Client_duration_option
import FictionetEngineDhcp.Groups.Client_word

/-! # `Client::duration_option`, the one place proofs read it

Form: Run + iff (`DurationOptionRun`, `duration_option_effect`).

`duration_option` reads the option `code` as a word (`Client.word`) and
turns it into a duration (`duration_of`). `duration_option_effect` states a
run as `DurationOptionRun`. It is the only proof that unfolds
`Client.duration_option`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- A run of `Client::duration_option`: one constructor per outcome. -/
inductive DurationOptionRun (c : Client B M V D W S OFFERS OUT) (m : Received B) (code : U8) :
    Option Duration × Client B M V D W S OFFERS OUT → Prop
  | absent {c₁ : Client B M V D W S OFFERS OUT}
      (word : Client.word asRef cl inst c m code = ok (none, c₁)) :
      DurationOptionRun c m code (none, c₁)
  | read {w : U32} {d : Duration} {c₁ : Client B M V D W S OFFERS OUT}
      (word : Client.word asRef cl inst c m code = ok (some w, c₁))
      (duration : duration_of w = ok d) :
      DurationOptionRun c m code (some d, c₁)

/-- The effect lemma of `Client::duration_option`. -/
theorem duration_option_effect (c : Client B M V D W S OFFERS OUT) (m : Received B) (code : U8)
    (r : Option Duration × Client B M V D W S OFFERS OUT) :
    Client.duration_option asRef cl inst c m code = ok r ↔
      DurationOptionRun asRef cl inst c m code r := by
  unfold Client.duration_option
  constructor
  · intro h
    obtain ⟨⟨o, c₁⟩, hw, h⟩ := bind_eq_ok.mp h
    cases o with
    | none => rw [← ok_inj h]; exact .absent hw
    | some w =>
      obtain ⟨d, hd, h⟩ := bind_eq_ok.mp h
      rw [← ok_inj h]
      exact .read hw hd
  · intro run
    cases run with
    | absent hw => exact bind_eq_ok.mpr ⟨_, hw, rfl⟩
    | read hw hd => exact bind_eq_ok.mpr ⟨_, hw, bind_eq_ok.mpr ⟨_, hd, rfl⟩⟩

end DhcpEffect
