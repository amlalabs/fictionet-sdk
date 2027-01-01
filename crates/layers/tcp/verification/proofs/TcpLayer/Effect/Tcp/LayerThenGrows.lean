import TcpLayer.Effect.Tcp.GrowSent
import TcpLayer.Effect.Tcp.LayerEmit
import TcpLayer.Effect.Tcp.LayerUnsent

/-! # `emit` and `unsent` in two steps

Each writes the host first (`write_chosen`, `refusedChosen`); then the chosen row's table of sent
packets may grow (`grow_sent`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s after : Tcp M Bf Rn Rw Ow} {now : U64}

theorem Tcp.layer_emit_ok {out frame : Slice U8} :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit mem s now out =
        ok (after, frame) ↔
      ∃ written, Tcp.write_chosen mem s now out = ok (written, frame) ∧
        Tcp.grow_sent mem written s.prepared = ok after := by
  rw [Tcp.layer_emit_eq]
  constructor
  · intro run
    obtain ⟨⟨written, _⟩, write, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, grow, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨written, write, grow⟩
  · rintro ⟨_, write, grow⟩
    simp only [write, grow, bind_ok, uncurry_apply_pair]

theorem Tcp.layer_unsent_ok {why : fictionet_interface_datagrams.SendRefusal} :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unsent mem s now why =
        ok after ↔
      ∃ refused, Tcp.refusedChosen mem s now why = ok refused ∧
        Tcp.grow_sent mem refused s.prepared = ok after := by
  rw [Tcp.layer_unsent_eq]
  exact ⟨Library.bind_ok_inv, fun ⟨_, refuse, grow⟩ => by rw [refuse, bind_ok, grow]⟩

/-- With no row chosen, `emit` is `write_chosen`. -/
theorem Tcp.layer_emit_not_row (out : Slice U8) (notRow : ∀ r, s.prepared ≠ .Row r) :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit mem s now out =
      Tcp.write_chosen mem s now out := by
  simp only [Tcp.layer_emit_eq, Tcp.grow_sent_none mem _ notRow, bind_ok]
  exact Std.bind_pure _

end TcpEffect
