import DhcpClientStep

/-! # The closing theorem

The translated client refines the spec client's runs, under the machine
domain of owner decision 1 ("assuming the clock does not overflow"):

* `Reached s a acts os`: the translated client `s` stands for the spec
  state `a` (`Related`), with the invariant (`Inv`), settled, and `a` is
  the end of a spec run (`ClientRun`) of the actions `acts` with the
  observations `os`.
* `client_start`: a client `new` makes has `Reached s {} [] []` for a
  `Supported` spec configuration that the Rust configuration is; `new`
  refuses exactly the configurations that are no `Supported` one.
* `client_step`: from `Reached s a acts os`, an action in the machine
  domain (`ClientWithin a x`; a received message decoded from its payload)
  is either a spec transition appended to the run, the call's observation
  its view (`obs`) and `Reached` again, or `Refused` with the state
  unchanged exactly when the spec has no transition for the action.
  A received message that comes back (`Blocked`) is the message itself.

Outside the domain the call is refused with the state unchanged
(`step_spec`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

namespace DhcpClient

section Client

variable {B : Type} {OFFERS OUT : Usize} {inst : core.convert.AsRef B (Slice U8)}
  {cl : core.clone.Clone B} {bytes : B → Slice U8} {c : DhcpEngineSpec.ClientConfig}
  {E : Type} {einst : Entropy E} {e : E} {r : DhcpEngineSpec.Entropy}

/-- The translated client `s` stands for the end `a` of a spec run of
`acts` with the observations `os`, with the invariant, settled. -/
structure Reached (msg : Received B → DhcpEngineSpec.Message) (c : DhcpEngineSpec.ClientConfig)
    (r : DhcpEngineSpec.Entropy) (s : Client B OFFERS OUT) (a : DhcpEngineSpec.ClientState)
    (acts : List DhcpEngineSpec.ClientAction) (os : List DhcpEngineSpec.ClientObservation) :
    Prop where
  run : DhcpEngineSpec.ClientRun c r acts os a
  related : Related msg c s a
  inv : Inv msg c s a
  settled : Settled c a

/-- The start: `new` on every Rust configuration. A client it makes has
`Reached` with the empty run, for every entropy source, under a
`Supported` spec configuration that `cfg` is; a refusal means no such
configuration is `Supported`. -/
theorem client_start (OFFERS OUT : Usize) (inst : core.convert.AsRef B (Slice U8))
    (cl : core.clone.Clone B) (msg : Received B → DhcpEngineSpec.Message) (cfg : ClientConfig) :
    ∃ ret, Client.new OFFERS OUT inst cl cfg = ok ret ∧
      match ret with
      | some s => ∃ c, Configures OFFERS OUT cfg c ∧ Supported c ∧
          ∀ r, Reached msg c r s {} [] []
      | none => ∀ c, Configures OFFERS OUT cfg c → ¬ Supported c := by
  obtain ⟨ret, hr, hm⟩ := new_inv (msg := msg) OFFERS OUT inst cl cfg
  refine ⟨ret, hr, ?_⟩
  cases ret with
  | none => exact hm
  | some s =>
    obtain ⟨c, hc, h, hi, hs⟩ := hm
    exact ⟨c, hc, hs, fun r => ⟨.nil hs.1, h, hi, settled_start c⟩⟩

/-- One call of `step` from a reached state, in the machine domain. -/
theorem client_step (hb : AsBytes inst bytes) (hf : Faithful cl (msgOf bytes))
    (he : EntropyRel einst e r) (hOUT : OUT.val + 6 ≤ Usize.max) {s : Client B OFFERS OUT}
    {a : DhcpEngineSpec.ClientState} {acts : List DhcpEngineSpec.ClientAction}
    {os : List DhcpEngineSpec.ClientObservation} (hr : Reached (msgOf bytes) c r s a acts os)
    (x : Action B) (hx : ∀ m, x = .Receive m → Decoded bytes m) (hw : ClientWithin a x) :
    ∃ o s', Client.step inst cl einst s e x = ok (o, s') ∧
      (∀ m, x = .Receive m → ∀ back, o = .Blocked back → back = some m) ∧
      ((∃ ob a', obs (msgOf bytes) s o = some ob ∧
          Reached (msgOf bytes) c r s' a' (acts ++ [act (msgOf bytes) s x]) (os ++ [ob])) ∨
        (o = .Refused ∧ s' = s ∧
          ∀ o' t, ¬ DhcpEngineSpec.ClientTransition c r a (act (msgOf bytes) s x) o' t)) := by
  obtain ⟨o, s', hs, hback, hres⟩ := step_spec (inst := inst) (cl := cl) hb hf he hOUT
    hr.related hr.inv hr.settled x hx
  refine ⟨o, s', hs, hback, ?_⟩
  rcases hres with ⟨ob, a', hob, ht, h', hi', hs'⟩ | ⟨ho, hss, hn | hn⟩
  · exact Or.inl ⟨ob, a', hob, ⟨.append hr.run ht, h', hi', hs'⟩⟩
  · exact absurd hw hn
  · exact Or.inr ⟨ho, hss, hn⟩

end Client

end DhcpClient

#print axioms DhcpClient.client_start
#print axioms DhcpClient.client_step
