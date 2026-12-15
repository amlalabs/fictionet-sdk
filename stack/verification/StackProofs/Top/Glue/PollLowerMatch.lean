import StackProofs.Top.Glue.PollLowerRun
import IpLayer.Effect.Ip.Unblocked

/-! Recover the joined receipts of a returned lower step. -/

open Aeneas Aeneas.Std Result fictionet_stack
open StackDriven.Prepare (chainPrepare ifacePrepare ifaceEmit linkTakes ipLayer)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : fictionet_layer_tcp.memory.Memory TM B G C O}
variable {udp : fictionet_layer_udp.memory.Memory UM U P Rows Addr}

local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr

/-- A returned lending call identifies the actual buffer and the writeback
closure. A short buffer is passed back untouched, just like a declined loan. -/
inductive TransmitReceipt (driver : device.Device D) (dev : D) (now : time.Instant) (len : Usize) :
    Option (Slice U8) → (Option (Slice U8) → D) → Prop
  | denied {raw : Option (Slice U8)} {back : Option (Slice U8) → D}
      (transmit : driver.transmit dev now len = ok (raw, back))
      (unavailable : raw = none ∨ ∃ buf, raw = some buf ∧ buf.len < len) :
      TransmitReceipt driver dev now len none (fun _ => back raw)
  | granted {buf : Slice U8} {back : Option (Slice U8) → D}
      (transmit : driver.transmit dev now len = ok (some buf, back))
      (enough : len ≤ buf.len) :
      TransmitReceipt driver dev now len (some buf)
        (fun result => back (some (match result with | some bytes => bytes | none => buf)))

theorem transmit_receipt_of_lent {dev : D} {len : Usize} {grant : Option (Slice U8)}
    {done : Option (Slice U8) → D}
    (returned : iface.egress.lent driver dev now len = ok (grant, done)) :
    TransmitReceipt driver dev now len grant done := by
  have lent := returned
  unfold iface.egress.lent at returned
  obtain ⟨⟨raw, back⟩, transmit, returned⟩ := Library.bind_ok_inv returned
  cases raw with
  | none =>
    cases Library.ok_inj returned
    exact .denied transmit (.inl rfl)
  | some buf =>
    by_cases enough : len ≤ buf.len
    · have lens := lent_granted driver dev now len buf back transmit enough
      cases Library.ok_inj (lens.symm.trans lent)
      exact .granted transmit enough
    · have short := lt_of_not_ge enough
      have lens := lent_short driver dev now len buf back transmit short
      cases Library.ok_inj (lens.symm.trans lent)
      exact .denied transmit (.inr ⟨buf, rfl, short⟩)

/-- A prepared lower offer fixes the native frame length, the full joined
reservation and its writeback before the device is asked. -/
theorem lower_offer_to_call
    {before : Point} {staged out : Stack R MB} {deviceOut : D} {answer : iface.Went}
    {plan : tx.LowerStep} {header : fictionet_core.layer.Header fictionet_interface_frames.Device}
    {stagedControl : Control} {stagedJoined : Joined R MB TM UM B G C O U P Rows Addr}
    (prepared : tx.Stack.prepare_lower before.concrete.ifaceState.stack = ok (some plan, staged))
    (length : tx.LowerStep.frame_len plan = ok header.len)
    (joinedPrep : ifacePrepare tcp udp R MB before.joined before.concrete.ifaceState.stack.last_now =
      ok (some header, stagedJoined))
    (related : Related { before.concrete.ifaceState with stack := staged }
      before.concrete.sockets stagedControl stagedJoined)
    (deviceSize : ∀ {buf : Slice U8} {back}, driver.transmit before.concrete.dev now header.len =
      ok (some buf, back) → header.len ≤ buf.len → buf.len = header.len)
    (emitMatch : ∀ {buf bytes : Slice U8} {stack}, buf.len = header.len →
      tx.Stack.emit_lower staged plan buf = ok (stack, bytes) →
      ∃ control joined, ifaceEmit tcp udp R MB stagedJoined before.concrete.ifaceState.stack.last_now
        buf = ok (joined, bytes) ∧ Related { before.concrete.ifaceState with stack }
        before.concrete.sockets control joined)
    (returned : iface.egress.InterfaceOf.lower_step driver before.concrete.ifaceState.stack now
      before.concrete.dev = ok (answer, out, deviceOut)) :
    ∃ control joined frame,
      let next : Point := ⟨{ before.concrete with ifaceState := { before.concrete.ifaceState with stack := out }, dev := deviceOut }, control, joined⟩
      LowerCall driver now tcp udp before answer frame next ∧
        Related next.concrete.ifaceState next.concrete.sockets next.control next.joined := by
  have step := returned
  unfold iface.egress.InterfaceOf.lower_step at returned
  rw [prepared, Std.bind_ok, uncurry_apply_pair] at returned
  change iface.egress.InterfaceOf.lower_send driver staged now before.concrete.dev plan = _ at returned
  unfold iface.egress.InterfaceOf.lower_send at returned
  rw [length, Std.bind_ok] at returned
  obtain ⟨⟨grant, done⟩, lent, rest⟩ := Library.bind_ok_inv returned
  cases transmit_receipt_of_lent lent with
  | denied transmit unavailable =>
    cases Library.ok_inj rest
    exact ⟨stagedControl, stagedJoined, none, .denied step joinedPrep rfl transmit unavailable rfl, related⟩
  | granted transmit enough =>
    have exactLen := deviceSize transmit enough
    obtain ⟨⟨stack, bytes⟩, emitted, rest⟩ := Library.bind_ok_inv rest
    obtain ⟨dev, sent, rest⟩ := Library.bind_ok_inv rest
    cases Library.ok_inj rest
    obtain ⟨control, joined, emission, related'⟩ := emitMatch exactLen emitted
    exact ⟨control, joined, some bytes, .sent step joinedPrep rfl transmit exactLen emission sent, related'⟩

/-- An idle network preparation still advances Link and IP. The returned
device and the transport pair are the original ones. -/
theorem lower_both_idle_to_call
    {before : Point} {out : Stack R MB} {deviceOut : D} {answer : iface.Went}
    {link : StackDriven.LinkState} {ip : StackDriven.IpState R MB}
    (related : Related before.concrete.ifaceState before.concrete.sockets before.control before.joined)
    (cache : before.concrete.ifaceState.stack.link_due.val =
      min before.concrete.ifaceState.stack.link.due.val before.concrete.ifaceState.stack.link.arp_due.val)
    (linkClock : before.concrete.ifaceState.stack.link.now.val ≤ before.concrete.ifaceState.stack.last_now.val)
    (ipClock : before.concrete.ifaceState.stack.ip.host.now.val ≤ before.concrete.ifaceState.stack.last_now.val)
    (linkIdle : linkTakes.LayerInst.prepare before.concrete.ifaceState.stack.link
      before.concrete.ifaceState.stack.last_now = ok (none, link))
    (ipIdle : (ipLayer R MB).prepare before.concrete.ifaceState.stack.ip
      before.concrete.ifaceState.stack.last_now = ok (none, ip))
    (returned : iface.egress.InterfaceOf.lower_step driver before.concrete.ifaceState.stack now
      before.concrete.dev = ok (answer, out, deviceOut)) :
    ∃ control joined,
      let next : Point := ⟨{ before.concrete with
        ifaceState := { before.concrete.ifaceState with stack := out }, dev := deviceOut }, control, joined⟩
      LowerCall driver now tcp udp before answer none next ∧
        Related next.concrete.ifaceState next.concrete.sockets next.control next.joined := by
  obtain ⟨fast, chain⟩ := prepare_lower_both_idle before.concrete.ifaceState.stack link ip
    before.control.networkPending cache linkClock ipClock linkIdle ipIdle
  obtain ⟨ran, prepared, kept⟩ := lower_step_nothing driver now before.concrete.dev
    before.concrete.ifaceState _ before.concrete.sockets before.control before.joined related fast chain rfl
  cases Library.ok_inj (ran.symm.trans returned)
  exact ⟨{ before.control with networkPending := .Nothing },
    ⟨⟨link, ip, .Nothing⟩, before.joined.upper, before.control.transportPending⟩,
    .idle ran prepared rfl rfl, kept⟩

/-- Match a prepared Link frame, including the IP lower-progress writeback,
using the exact-length emit receipt from the Link invariant. -/
theorem lower_link_ready_to_call
    {before : Point} {out : Stack R MB} {deviceOut : D} {answer : iface.Went}
    {link : StackDriven.LinkState} {header : fictionet_core.layer.Header fictionet_interface_frames.Device}
    (related : Related before.concrete.ifaceState before.concrete.sockets before.control before.joined)
    (cache : before.concrete.ifaceState.stack.link_due.val =
      min before.concrete.ifaceState.stack.link.due.val before.concrete.ifaceState.stack.link.arp_due.val)
    (linkClock : before.concrete.ifaceState.stack.link.now.val ≤ before.concrete.ifaceState.stack.last_now.val)
    (prepared : linkTakes.LayerInst.prepare before.concrete.ifaceState.stack.link
      before.concrete.ifaceState.stack.last_now = ok (some header, link))
    (emit : ∀ buf : Slice U8, buf.length = header.len.val →
      ∃ next bytes, linkTakes.LayerInst.emit link before.concrete.ifaceState.stack.last_now buf =
        ok (next, bytes) ∧ bytes.length = header.len.val)
    (deviceSize : ∀ {buf : Slice U8} {back}, driver.transmit before.concrete.dev now header.len =
      ok (some buf, back) → header.len ≤ buf.len → buf.len = header.len)
    (returned : iface.egress.InterfaceOf.lower_step driver before.concrete.ifaceState.stack now
      before.concrete.dev = ok (answer, out, deviceOut)) :
    ∃ control joined frame,
      let next : Point := ⟨{ before.concrete with
        ifaceState := { before.concrete.ifaceState with stack := out }, dev := deviceOut }, control, joined⟩
      LowerCall driver now tcp udp before answer frame next ∧
        Related next.concrete.ifaceState next.concrete.sockets next.control next.joined := by
  obtain ⟨fast, joinedPrep, kept⟩ := prepare_lower_iface_link_ready tcp udp before.concrete.ifaceState
    before.concrete.sockets before.control before.joined header link related cache linkClock prepared
  refine lower_offer_to_call fast rfl joinedPrep kept deviceSize ?_ returned
  intro buf bytes stack length emitted
  have size : buf.length = header.len.val := congrArg (fun n : Usize => n.val) length
  obtain ⟨link', bytes', wrote, size'⟩ := emit buf size
  have progress : ∃ ip', (ipLayer R MB).lower_progress before.concrete.ifaceState.stack.ip = ok ip' := by
    rcases IpEffect.ip_lower_progress_effect (ipMem R MB) before.concrete.ifaceState.stack.ip with h | h
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  obtain ⟨ip', progressed⟩ := progress
  have matchedEmit := StackDriven.Prepare.iface_link_emit tcp udp
    { before.concrete.ifaceState.stack with link, link_due := if link.due < link.arp_due then link.due else link.arp_due }
    before.concrete.sockets.tcp.host before.concrete.sockets.udp.udp before.control.holder
    buf bytes' link' ip' wrote progressed (size'.trans size.symm)
  rw [length] at matchedEmit
  have eq := Library.ok_inj (matchedEmit.1.symm.trans emitted)
  cases eq
  refine ⟨{ before.control with networkPending := .Nothing, transportPending := .Nothing },
    ⟨⟨link', ip', .Nothing⟩, before.joined.upper, .Nothing⟩, ?_, ?_⟩
  · have upper : before.joined.upper = (joinedView before.concrete.ifaceState before.concrete.sockets before.control).upper :=
      congrArg (fun j => j.upper) related
    rw [kept, upper]
    exact matchedEmit.2
  · exact Related.frame kept (fun j => { j with lower := ⟨link', ip', .Nothing⟩, pending := .Nothing }) rfl

/-- Recover the packet, Link wrap and padding from the actual IP emit.
The subsequence writebacks preserve the length of the original device grant. -/
theorem lower_ip_emit_match
    {before : Point} {staged final : Stack R MB}
    {control : Control} {joined : Joined R MB TM UM B G C O U P Rows Addr}
    {plan : tx.IpOnlyPlan} {buf bytes : Slice U8}
    (related : Related { before.concrete.ifaceState with stack := staged } before.concrete.sockets
      { control with networkPending := .Upper plan.link_len plan.request plan.total, transportPending := .Lower }
      joined)
    (clock : staged.last_now = before.concrete.ifaceState.stack.last_now)
    (head : plan.link_len ≤ plan.total) (room : plan.total ≤ plan.frame_len)
    (exactLen : buf.len = plan.frame_len)
    (returned : tx.Stack.emit_lower staged (.Ip plan) buf = ok (final, bytes)) :
    ∃ control' joined', ifaceEmit tcp udp R MB joined before.concrete.ifaceState.stack.last_now buf =
      ok (joined', bytes) ∧ Related { before.concrete.ifaceState with stack := final }
      before.concrete.sockets control' joined' := by
  have fit : plan.frame_len ≤ buf.len := le_of_eq exactLen.symm
  have ran := returned
  unfold tx.Stack.emit_lower tx.Stack.emit_ip at ran
  simp only [head, room, fit, decide_true, Bool.and_self, ↓reduceIte] at ran
  obtain ⟨⟨body, put⟩, part, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨ip, payload⟩, emitted, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨frame, wrap⟩, prefixOut, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨link, wire⟩, wrapped, ran⟩ := Library.bind_ok_inv ran
  have putSize : (put payload).length = buf.length := by
    have part' := part
    rw [Slice.index_mut_SliceIndexRangeUsizeSliceInst] at part'
    unfold core.slice.index.SliceIndexRangeUsizeSlice.index_mut at part'
    split at part'
    · have putEq := congrArg Prod.snd (Library.ok_inj part')
      change _ = put at putEq
      rw [← putEq]
      exact Slice.setSlice!_length _ _ _
    · rename_i invalid
      exact (invalid ⟨head, le_trans room fit⟩).elim
  have wrapSize : (wrap wire).length = (put payload).length := by
    have prefix' := prefixOut
    rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst] at prefix'
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.index_mut at prefix'
    split at prefix'
    · have wrapEq := congrArg Prod.snd (Library.ok_inj prefix')
      change _ = wrap at wrapEq
      rw [← wrapEq]
      exact Slice.setSlice!_length _ _ _
    · rename_i invalid
      exact (invalid (putSize.symm ▸ (le_trans room fit))).elim
  have same : (wrap wire).len = plan.frame_len := by
    apply UScalar.eq_of_val_eq
    exact (wrapSize.trans putSize).trans (congrArg (fun len : Usize => len.val) exactLen)
  obtain ⟨padded, paddedRun, _⟩ := Library.bind_ok_inv ran
  have tail := StackDriven.Prepare.tail_frame (wrap wire) plan.total
  rw [same] at tail
  have paddedEq : (if plan.total < plan.frame_len then do
      let (tailBytes, back) ← core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeFromUsizeSlice U8) (wrap wire) { start := plan.total }
      let zeros ← core.slice.Slice.fill core.clone.CloneU8 tailBytes 0#u8
      ok (back zeros)
    else ok (wrap wire)) = ok padded := by
    by_cases padding : plan.total < plan.frame_len
    · simpa only [padding, ↓reduceIte, tail] using paddedRun
    · simpa only [padding, ↓reduceIte] using paddedRun
  have matched := StackDriven.Prepare.iface_ip_emit tcp udp staged
    before.concrete.sockets.tcp.host before.concrete.sockets.udp.udp control.holder
    buf body payload frame wire put wrap link ip plan head room exactLen.symm part emitted prefixOut wrapped same padded paddedEq
  have eq := Library.ok_inj (matched.1.symm.trans returned)
  cases eq
  refine ⟨{ control with networkPending := .Nothing, transportPending := .Nothing },
    { joined with lower := ⟨link, ip, .Nothing⟩, pending := .Nothing }, ?_, ?_⟩
  · rw [related, ← clock]
    exact matched.2
  · exact Related.frame related
      (fun j => { j with lower := ⟨link, ip, .Nothing⟩, pending := .Nothing }) rfl

#print axioms lower_ip_emit_match

#print axioms lower_both_idle_to_call
#print axioms lower_link_ready_to_call

#print axioms transmit_receipt_of_lent
#print axioms lower_offer_to_call

end StackGlue.Poll
