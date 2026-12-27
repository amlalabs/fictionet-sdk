import LinkLayer.Effect.Advance
import LinkLayer.Inv.State.Memory

/-! # `Link::emit`, the steps it takes -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkEffect

/-- What goes at the link's clock: the first frame owed, else the Neighbor Discovery frame that is ready, else an ARP
request. -/
inductive EmitSteps (s : ArrayLink) (out : Slice U8) : ArrayLink → Prop
  | owed {item : Owed} {s' : ArrayLink} (some_ : s.owed_len ≠ 0#usize)
      (run : Link.pop_owed Mem s 0#usize = ok (item, s')) : EmitSteps s out s'
  | nd {s' : ArrayLink} {out' : Slice U8} (none_ : s.owed_len = 0#usize)
      (run : discovery.Link.write_nd_ready Mem s s.now out = ok (true, s', out')) : EmitSteps s out s'
  | arp {quiet s' : ArrayLink} {out' out'' : Slice U8} (none_ : s.owed_len = 0#usize)
      (idle : discovery.Link.write_nd_ready Mem s s.now out = ok (false, quiet, out'))
      (run : Link.write_request Mem quiet out' = ok (s', out'')) : EmitSteps s out s'

theorem emit_steps {s s' : ArrayLink} {now : U64} {out out' : Slice U8}
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem s now out = ok (s', out')) :
    EmitSteps (advancedLink s now) out s' := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at run
  rw [advance_eq, Std.bind_ok] at run
  split at run
  · next none_ =>
    obtain ⟨⟨wrote, s1, out1⟩, write, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    cases wrote with
    | true => exact (Library.ok_pair_inj run).1 ▸ .nd none_ write
    | false => exact .arp none_ write run
  · next some_ =>
    obtain ⟨⟨item, s1⟩, pop, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    have same : s1 = s' := by
      cases item with
      | Arp _ =>
        obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
        exact (Library.ok_pair_inj run).1
      | Nd _ =>
        obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
        obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
        exact (Library.ok_pair_inj run).1
    exact same ▸ .owed some_ pop

end LinkEffect
