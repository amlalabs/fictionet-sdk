import StackProofs.Effect.Tx.Memory
import FictionetStack.Groups.IpArena
import FictionetLayerIp.Groups.routes_ROUTES
import LinkLayer.Inv.State.Memory
import StackProofs.Effect.Stack.SyncLinkDue
import Library
import FictionetStack.Groups.tx_Stack_prepare_ip

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_core

set_option autoImplicit false

namespace StackEffect.Tx

variable {R MB : Usize}

/-- IP's preparation. -/
abbrev ipPrepare (R MB : Usize) :=
  fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare (ipMem R MB)

/-- IP's answer to a frame the link will never send. -/
abbrev ipUnsent (R MB : Usize) :=
  fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent (ipMem R MB)

/-- The link's header for a frame IP asks for. -/
abbrev linkHeader :=
  fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header linkMem

/-- The link's retry for a frame it cannot head yet. -/
abbrev linkWantRetry :=
  fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry linkMem

/-- The exact IP preparation, including Link retry and terminal refusal. -/
theorem prepare_ip_eq (s : Stack R MB) :
    tx.Stack.prepare_ip s = (do
      let (offered, ip) ← ipPrepare R MB s.ip s.last_now
      match offered with
      | none => ok (none, {s with ip})
      | some unit =>
        let (sending, headed) ← linkHeader s.link unit.requested
        let (link, ip, result) ← match sending with
          | .Now header => do
            let total ← header.len + unit.len
            let frameLen ← if total < header.least then ok header.least else ok total
            ok (headed, ip, tx.IpStep.Emit
              { link_len := header.len, total, frame_len := frameLen, request := unit.requested })
          | .Later => do
            let (retry, link) ← linkWantRetry headed s.last_now unit.requested
            ok (link, ip, tx.IpStep.DrainLink retry)
          | .Never why => do
            let ip ← ipUnsent R MB ip s.last_now why
            ok (headed, ip, tx.IpStep.DrainLink none)
        let next ← Stack.sync_link_due {s with link, ip}
        ok (some result, next)) := rfl

/-- An empty IP preparation updates IP alone and leaves the Link deadline cached. -/
theorem prepare_ip_empty (s : Stack R MB) (ip : _)
    (prepared : ipPrepare R MB s.ip s.last_now = ok (none, ip)) :
    tx.Stack.prepare_ip s = ok (none, {s with ip}) := by
  rw [prepare_ip_eq, prepared, Std.bind_ok]
  rfl

/-- A pending link resolution preserves the exact retry and both layer writebacks. -/
theorem prepare_ip_later (s : Stack R MB) (ip : _)
    (unit : layer.Header (fictionet_interface_packets.Frame U32)) (link : _)
    (retry : Option layer.Retry)
    (prepared : ipPrepare R MB s.ip s.last_now = ok (some unit, ip))
    (resolved : linkHeader s.link unit.requested = ok (.Later, s.link))
    (wait : linkWantRetry s.link s.last_now unit.requested = ok (retry, link)) :
    tx.Stack.prepare_ip s = (do
      let next ← Stack.sync_link_due { s with link, ip }
      ok (some (.DrainLink retry), next)) := by
  rw [prepare_ip_eq]
  simp only [prepared, resolved, wait, Std.bind_ok, uncurry_apply_pair]

/-- A terminal link refusal returns the unsent IP writeback and a drain decision. -/
theorem prepare_ip_never (s : Stack R MB) (offeredIp nextIp : _)
    (unit : layer.Header (fictionet_interface_packets.Frame U32))
    (why : fictionet_interface_datagrams.SendRefusal)
    (prepared : ipPrepare R MB s.ip s.last_now = ok (some unit, offeredIp))
    (resolved : linkHeader s.link unit.requested = ok (.Never why, s.link))
    (returned : ipUnsent R MB offeredIp s.last_now why = ok nextIp) :
    tx.Stack.prepare_ip s = (do
      let next ← Stack.sync_link_due { s with ip := nextIp }
      ok (some (.DrainLink none), next)) := by
  rw [prepare_ip_eq]
  simp only [prepared, resolved, returned, Std.bind_ok, uncurry_apply_pair]

end StackEffect.Tx

namespace StackDifftest

variable {R MB : Usize}

/-- Re-entering native IP preparation uses its newly produced next hop and
the current Link header decision. Successful resolution yields the actual
Emit plan and exact returned IP state, including any legitimate settling. -/
theorem prepare_ip_ready_from_current_header (s : Stack R MB)
    (ip : fictionet_layer_ip.Ip (IpArena R MB) (Std.Array fictionet_layer_ip.Cidr4 4#usize)
      (Std.Array fictionet_layer_ip.Cidr6 4#usize)
      (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
      (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
      (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 R)
      (Std.Array fictionet_layer_ip.icmp.Message 4#usize) (Std.Array U8 MB) (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize))
    (ipHeader : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (linkHeader : fictionet_core.layer.Header fictionet_interface_frames.Device)
    (prepared : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
      (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage4ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
      s.ip s.last_now = ok (some ipHeader, ip))
    (link : _)
    (resolved : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      LinkLayerState.Mem s.link ipHeader.requested = ok (.Now linkHeader, link))
    (sumFits : linkHeader.len.val + ipHeader.len.val ≤ Usize.max) :
    ∃ plan next, tx.Stack.prepare_ip s = ok (some (.Emit plan), next) ∧
      plan.request = ipHeader.requested ∧ plan.link_len = linkHeader.len ∧
      plan.total.val = linkHeader.len.val + ipHeader.len.val ∧
      plan.frame_len.val = max plan.total.val linkHeader.least.val ∧
      next.ip = ip ∧ next.link = link ∧ next.last_now = s.last_now := by
  obtain ⟨total, added, totalVal⟩ := Library.ok_of_spec
    (Usize.add_spec (x := linkHeader.len) (y := ipHeader.len) (by scalar_tac))
  let frameLen := if total < linkHeader.least then linkHeader.least else total
  let plan : tx.IpOnlyPlan :=
    { link_len := linkHeader.len, total, frame_len := frameLen, request := ipHeader.requested }
  let next : Stack R MB :=
    { s with ip, link, link_due := if link.due < link.arp_due then link.due else link.arp_due }
  have length : frameLen.val = max total.val linkHeader.least.val := by
    by_cases pad : total < linkHeader.least
    · rw [show frameLen = linkHeader.least from ite_eq_left pad, Nat.max_eq_right (by scalar_tac)]
    · rw [show frameLen = total from ite_eq_right pad, Nat.max_eq_left (by scalar_tac)]
  refine ⟨plan, next, ?_, rfl, rfl, totalVal, length, rfl, rfl, rfl⟩
  rw [StackEffect.Tx.prepare_ip_eq]
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
    (StackEffect.Tx.ipMem R MB) s.ip s.last_now = _ at prepared
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
    StackEffect.Tx.linkMem s.link ipHeader.requested = _ at resolved
  simp only [prepared, resolved, added, Std.bind_ok, uncurry_apply_pair]
  by_cases pad : total < linkHeader.least <;>
    by_cases due : link.due.val < link.arp_due.val <;>
    simp [pad, due, plan, frameLen, next, StackEffect.sync_link_due_eq,
      show (link.due < link.arp_due) ↔ link.due.val < link.arp_due.val from Iff.rfl]

end StackDifftest
