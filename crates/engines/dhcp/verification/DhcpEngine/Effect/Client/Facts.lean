import FictionetEngineDhcp.Groups.Client_received_mask
import DhcpEngine.Effect.Result
import DhcpEngine.Record.Build
import FictionetEngineDhcp.Groups.Client_facts

/-! # `Client::facts`, the one place proofs read it

Form: Run + iff (`FactsRun`, `facts_effect`).

`facts` reads the server identifier (option 54) as a word
(`Client.word`), the lease, renewal and rebinding times (options 51, 58
and 59) as durations (`Client.duration_option`), and the subnet mask
(`Client.received_mask`), in that order. `facts_effect` states a run as
`FactsRun`. It is the only proof that unfolds `Client.facts`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- A run of `Client::facts`. -/
inductive FactsRun (c : Client B M V D W S OFFERS OUT) (m : Received B) :
    Facts × Client B M V D W S OFFERS OUT → Prop
  | run {o : Option U32} {o1 o2 o3 : Option Duration} {o4 : Option U32}
      {c₁ c₂ c₃ c₄ c₅ : Client B M V D W S OFFERS OUT}
      (server : Client.word asRef cl inst c m 54#u8 = ok (o, c₁))
      (lease : Client.duration_option asRef cl inst c₁ m 51#u8 = ok (o1, c₂))
      (renewal : Client.duration_option asRef cl inst c₂ m 58#u8 = ok (o2, c₃))
      (rebinding : Client.duration_option asRef cl inst c₃ m 59#u8 = ok (o3, c₄))
      (mask : Client.received_mask asRef cl inst c₄ m = ok (o4, c₅)) :
      FactsRun c m
        (DhcpBuild.facts o o1 o2 o3 o4, c₅)

/-- The effect lemma of `Client::facts`. -/
theorem facts_effect (c : Client B M V D W S OFFERS OUT) (m : Received B)
    (r : Facts × Client B M V D W S OFFERS OUT) :
    Client.facts asRef cl inst c m = ok r ↔ FactsRun asRef cl inst c m r := by
  unfold Client.facts
  constructor
  · intro h
    obtain ⟨⟨o, c₁⟩, h1, h⟩ := bind_eq_ok.mp h
    obtain ⟨⟨o1, c₂⟩, h2, h⟩ := bind_eq_ok.mp h
    obtain ⟨⟨o2, c₃⟩, h3, h⟩ := bind_eq_ok.mp h
    obtain ⟨⟨o3, c₄⟩, h4, h⟩ := bind_eq_ok.mp h
    obtain ⟨⟨o4, c₅⟩, h5, h⟩ := bind_eq_ok.mp h
    rw [← ok_inj h]
    exact .run h1 h2 h3 h4 h5
  · intro run
    cases run with
    | run h1 h2 h3 h4 h5 =>
      exact bind_eq_ok.mpr ⟨_, h1, bind_eq_ok.mpr ⟨_, h2, bind_eq_ok.mpr ⟨_, h3,
        bind_eq_ok.mpr ⟨_, h4, bind_eq_ok.mpr ⟨_, h5, rfl⟩⟩⟩⟩⟩

end DhcpEffect
