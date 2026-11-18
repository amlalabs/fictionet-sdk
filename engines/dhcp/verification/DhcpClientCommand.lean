import DhcpClientBoot
import DhcpClientEarly
import DhcpClientInform
import DhcpClientChanged
import DhcpClientRelease

/-! # Commands

`command_spec`: the translated `command`, for every Rust `Command`, from a
settled state with the invariant: the spec's operation for the command
(`command msg s k`) then the pump, keeping `Related`, `Inv` and
`Settled`; `Busy` with the state unchanged exactly when the spec's `busy`
applies; `Refused` with the state unchanged only past `LIMIT` or when
the spec has no operation for the command in this state. It is the five
command theorems, one per constructor. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

namespace DhcpClient

section Client

variable {B : Type} {OFFERS OUT : Usize} {inst : core.convert.AsRef B (Slice U8)}
  {cl : core.clone.Clone B} {msg : Received B → DhcpEngineSpec.Message}
  {c : DhcpEngineSpec.ClientConfig} {E : Type} {einst : Entropy E} {e : E}
  {r : DhcpEngineSpec.Entropy}

/-- `command`, two-sided, for every command. -/
theorem command_spec (he : EntropyRel einst e r) (hf : Faithful cl msg)
    (hOUT : OUT.val + 6 ≤ Usize.max) {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState}
    (h : Related msg c s a) (hi : Inv msg c s a) (hset : Settled c a) (k : Command B) :
    ∃ ans s', Client.command inst cl einst s e k = ok (ans, s') ∧
      ((ans = .Consumed ∧ ∃ a', DhcpEngineSpec.ClientTransition c r a
          (.command (command msg s k)) .consumed a' ∧
          Related msg c s' a' ∧ Inv msg c s' a' ∧ Settled c a') ∨
        (ans = .Busy ∧ s' = s ∧
          DhcpEngineSpec.ClientTransition c r a (.command (command msg s k)) .busy a) ∨
        (ans = .Refused ∧ s' = s ∧
          ((limit < a.now ∨ limit < a.entropyIndex ∨ limit < a.tries) ∨
            ∀ o t, ¬ DhcpEngineSpec.ClientOperation c r a (.command (command msg s k)) o t))) := by
  cases k with
  | Boot saved => exact command_boot_spec he hf hOUT h hi hset saved
  | NetworkChanged =>
    obtain ⟨ans, s', hs, hc | hb | ⟨ha, hss, hl⟩⟩ := command_changed_spec (inst := inst)
      he hf hOUT h hi hset
    · exact ⟨ans, s', hs, Or.inl hc⟩
    · exact ⟨ans, s', hs, Or.inr (Or.inl hb)⟩
    · exact ⟨ans, s', hs, Or.inr (Or.inr ⟨ha, hss, Or.inl hl⟩)⟩
  | Inform x => exact command_inform_spec he hf hOUT h hi hset x
  | RenewEarly => exact command_renew_spec he hf hOUT h hi hset
  | Release => exact command_release_spec he hf hOUT h hi hset

end Client

end DhcpClient

#print axioms DhcpClient.command_spec
