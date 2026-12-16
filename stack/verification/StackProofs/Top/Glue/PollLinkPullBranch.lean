import StackProofs.Effect.Stack.DrainLinkUpLoop

/-! The native Link pull result excludes the unreachable Taken arm. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `Link.pull` never answers `Pulled.Taken`. -/
theorem link_pull_ne_taken {l l' : StackEffect.DrainLink} {now : U64} {p : _}
    (h : StackEffect.linkPull l now = ok (p, l')) : p ≠ .Taken := by
  unfold StackEffect.linkPull
    fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull at h
  split at h
  · cases (Library.ok_pair_inj h).1; intro hc; cases hc
  · unfold fictionet_layer_link.Link.pull_owed at h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    split at h
    · cases (Library.ok_pair_inj h).1; intro hc; cases hc
    · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨item, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      cases item with
      | Address _ | Parameters _ => cases (Library.ok_pair_inj h).1; intro hc; cases hc
      | Unreachable _ _ =>
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        cases (Library.ok_pair_inj h).1; intro hc; cases hc
      | Unreachable4 _ =>
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        cases (Library.ok_pair_inj h).1; intro hc; cases hc

end StackGlue.Poll
