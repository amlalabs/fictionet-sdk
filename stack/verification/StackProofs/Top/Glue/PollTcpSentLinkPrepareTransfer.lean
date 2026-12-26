import StackProofs.Effect.Tx.LinkIpChain
import LinkLayer.Effect.Discovery.SendingQuiet
import LinkLayer.Effect.WrapResolved
import StackProofs.Top.Driven.Call
import StackProofs.Effect.Tx.Memory
import LinkLayer.Top.Deps.Wrap
import LinkLayer.Top.Deps.SolicitAtInv
import LinkLayer.Top.Deps.NdReady
import LinkLayer.Top.RequestHeaderReads
import LinkLayer.Lemmas.Nd.NowRs

/-! Direct transfer of same-tick `Link.prepare = ok (none, ·)` across
`LinkQuietFields` (including `Link.request_header` / `Link.fail_due_arp`)
and `Link.wrap_resolved` on both IPv4 and IPv6 hops. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link
open StackDriven.Prepare (linkTakes)
open StackEffect.Tx (linkMem)
open LinkEffect (LinkQuietFields link_sending6_preserves_quiet_fields)

set_option autoImplicit false

namespace StackGlue.Poll

theorem link_prepare_none_of_quiet_fields {a b : StackDriven.LinkState} {tick : U64}
    (hf : LinkQuietFields a b)
    (hndA : a.now < a.due) (hndB : b.now < b.due) (hempty : a.owed_len = 0#usize)
    (hprep : linkTakes.LayerInst.prepare a tick = ok (none, a)) :
    linkTakes.LayerInst.prepare b tick = ok (none, b) := by
  have hge : min tick.val (U64.max - 1) ≤ a.now.val := LinkLayerTop.prepare_now_ge hprep
  have hadvNowA : LinkEffect.advancedNow a.now tick = a.now := by
    apply UScalar.eq_of_val_eq
    rw [LinkEffect.advancedNow_val]; omega
  have hadvA : Link.advance linkMem a tick = ok a := by
    rw [LinkEffect.advance_eq]; congr 1
    cases a; simp [LinkEffect.advancedLink, hadvNowA]
  have hadvB : Link.advance linkMem b tick = ok b := by
    rw [LinkEffect.advance_eq]; congr 1
    have hadvNowB : LinkEffect.advancedNow b.now tick = b.now := by rw [← hf.now]; exact hadvNowA
    cases b; simp [LinkEffect.advancedLink, hadvNowB]
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare linkMem a tick = ok (none, a) at hprep
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare linkMem b tick = ok (none, b)
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare at hprep ⊢
  rw [hadvA, Std.bind_ok] at hprep
  rw [hadvB, Std.bind_ok]
  have hnoO_a : ¬ (0#usize < a.owed_len) := by rw [hempty]; exact lt_irrefl _
  have hnoO_b : ¬ (0#usize < b.owed_len) := by rw [← hf.owed_len, hempty]; exact lt_irrefl _
  rw [ite_eq_right (not_le_of_gt hndA), Std.bind_ok, ite_eq_right hnoO_a, Std.bind_ok,
    ite_eq_left hempty, ite_eq_right (not_le_of_gt hndA)] at hprep
  rw [ite_eq_right (not_le_of_gt hndB), Std.bind_ok, ite_eq_right hnoO_b, Std.bind_ok,
    ite_eq_left (hf.owed_len.symm.trans hempty), ite_eq_right (not_le_of_gt hndB)]
  by_cases harp : a.now < a.arp_due
  · rw [ite_eq_left harp] at hprep
    rw [ite_eq_left (by rw [← hf.now, ← hf.arp_due]; exact harp)]
  · rw [ite_eq_right harp] at hprep
    rw [ite_eq_right (by rw [← hf.now, ← hf.arp_due]; exact harp)]
    obtain ⟨d, hdefA, hprep⟩ := Library.bind_ok_inv hprep
    have hdefB : Link.deferred_now linkMem b = ok d := by
      unfold Link.deferred_now at hdefA ⊢
      rw [← hf.deferred, ← hf.now]; exact hdefA
    rw [hdefB, Std.bind_ok]
    by_cases hd : d = true
    · rw [ite_eq_left hd]
    · rw [ite_eq_right hd] at hprep ⊢
      exact LinkLayerTop.request_header_none_reads hf.now.symm hf.arp_due.symm hf.neighbours.symm hf.addresses_len.symm
        hf.owed_up.symm hf.owed_up_start.symm hf.owed_up_len.symm hf.unreachable_ms.symm hprep

/-- `Link.wrap_resolved` on IPv4 or bare IP preserves raw `Link.prepare = ok (none, ·)`
unconditionally (zero clock bound). -/
theorem link_wrap_resolved_v4_keeps_prepare_none {l l' : StackDriven.LinkState} {tick : U64}
    {req : fictionet_interface_packets.Frame U32} {mac : Std.Array U8 6#usize}
    {out out' : Slice U8} {a : Std.Array U8 4#usize}
    (hhop : req.next_hop = .V4 a)
    (h : Link.wrap_resolved linkMem l tick req mac out = ok (l', out'))
    (hprep : linkTakes.LayerInst.prepare l tick = ok (none, l)) :
    linkTakes.LayerInst.prepare l' tick = ok (none, l') := by
  cases LinkEffect.wrap_resolved_to_run linkMem h with
  | bare _ => exact hprep
  | v4 _ _ _ _ => exact hprep
  | v6 _ h6 _ _ _ => rw [hhop] at h6; cases h6

/-- `Link.wrap_resolved` transfers raw `Link.prepare = ok (none, ·)` whenever
`l.now < l.due`, `l.owed_len = 0`, `l.now ≤ tick`, and `tick < U64.max - 1`
(including `Link.request_header = ok (none, ·)`). -/
theorem link_wrap_resolved_keeps_prepare_none_of_ndFuture_empty {l l' : StackDriven.LinkState}
    {tick : U64} {req : fictionet_interface_packets.Frame U32} {mac : Std.Array U8 6#usize}
    {out out' : Slice U8}
    (h : Link.wrap_resolved linkMem l tick req mac out = ok (l', out'))
    (hnd : l.now < l.due) (hempty : l.owed_len = 0#usize)
    (hclk : l.now.val ≤ tick.val) (hlt : tick.val < U64.max - 1)
    (hprep : linkTakes.LayerInst.prepare l tick = ok (none, l)) :
    linkTakes.LayerInst.prepare l' tick = ok (none, l') := by
  cases LinkEffect.wrap_resolved_to_run linkMem h with
  | bare _ => exact hprep
  | v4 _ _ _ _ => exact hprep
  | v6 _ _ hwrap _ _ =>
    unfold Link.wrapping6 at hwrap
    obtain ⟨s1, hadv, hwrap1⟩ := Library.bind_ok_inv hwrap
    have hge : min tick.val (U64.max - 1) ≤ l.now.val := LinkLayerTop.prepare_now_ge hprep
    have hs1Eq : s1 = l := by
      rw [LinkEffect.advance_eq] at hadv; cases Library.ok_inj hadv
      have hadvNow : LinkEffect.advancedNow l.now (Machines.callNow tick) = l.now := by
        apply UScalar.eq_of_val_eq
        rw [LinkEffect.advancedNow_val, Machines.callNow_val]; omega
      cases l; simp [LinkEffect.advancedLink, hadvNow]
    subst hs1Eq
    obtain ⟨_, _, hsend⟩ := Library.bind_ok_inv hwrap1
    obtain ⟨hf, hnd'⟩ := link_sending6_preserves_quiet_fields hempty hsend
    exact link_prepare_none_of_quiet_fields hf hnd
      (hnd' hnd (Nat.lt_of_le_of_lt hclk hlt)) hempty hprep


#print axioms link_wrap_resolved_v4_keeps_prepare_none
#print axioms link_wrap_resolved_keeps_prepare_none_of_ndFuture_empty

end StackGlue.Poll
