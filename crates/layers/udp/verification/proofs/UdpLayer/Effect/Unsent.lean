import UdpLayer.Effect.FirstCopy
import UdpLayer.Effect.MetaOptions
import UdpLayer.Effect.Refuse
import UdpLayer.Top.BehindOptions

/-! # What `unsent` does

It drops the chosen datagram, notes why it can't go, and moves the turn on. The only proof that unfolds
`unsent`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp fictionet_interface_datagrams

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- Every run of `unsent` refuses the next datagram of the chosen row, notes why, and moves the turn on. -/
theorem unsent_effect (s s' : Udp X M P R AD) (now : U64) (why : SendRefusal) :
    Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unsent mem s now why = ok s' ↔
      ∃ first s2 turn, Udp.first mem { s with chosen := core.num.Usize.MAX } s.chosen = ok first ∧
        Udp.refuse mem { s with chosen := core.num.Usize.MAX } s.chosen = ok s2 ∧ s.chosen + 1#usize = ok turn ∧
        s' = { s2 with turn, send_error := some (behindOptions (first.elim 0#usize UdpQueue.optionsOf) why),
                       send_error_at := s.chosen } := by
  constructor
  · intro run
    unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unsent at run
    obtain ⟨first, reads, run⟩ := Library.bind_ok_inv run
    obtain ⟨options, counted, run⟩ := Library.bind_ok_inv run
    obtain ⟨s2, refused, run⟩ := Library.bind_ok_inv run
    obtain ⟨turn, after, run⟩ := Library.bind_ok_inv run
    obtain rfl : first.elim 0#usize UdpQueue.optionsOf = options := by
      cases first with
      | none => exact Library.ok_inj counted
      | some m => exact Library.ok_inj ((UdpQueue.options_eq m).symm.trans counted)
    exact ⟨first, s2, turn, (first_copy_ok ..).1 reads, refused, after, by
      cases why <;> simp only [lift, bind_ok] at run <;> exact (Library.ok_inj run).symm⟩
  · rintro ⟨first, s2, turn, reads, refused, after, rfl⟩
    unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unsent
    rw [(first_copy_ok ..).2 reads, refused, after]
    cases first <;> cases why <;> simp [UdpQueue.options_eq, behindOptions, lift]

end UdpLayerSim
