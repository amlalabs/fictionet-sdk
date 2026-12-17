import StackProofs.Top.Glue.PollLowerRun
import IpLayer.Effect.Ip.Unblocked
import LayerRfc.Form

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
    (network : chainPrepare R MB before.joined.lower before.concrete.ifaceState.stack.last_now =
      ok (some header, stagedJoined.lower))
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
    exact ⟨stagedControl, stagedJoined, none, .denied step network joinedPrep rfl transmit unavailable rfl, related⟩
  | granted transmit enough =>
    have exactLen := deviceSize transmit enough
    obtain ⟨⟨stack, bytes⟩, emitted, rest⟩ := Library.bind_ok_inv rest
    obtain ⟨dev, sent, rest⟩ := Library.bind_ok_inv rest
    cases Library.ok_inj rest
    obtain ⟨control, joined, emission, related'⟩ := emitMatch exactLen emitted
    exact ⟨control, joined, some bytes, .sent step network joinedPrep rfl transmit exactLen emission sent, related'⟩

/-- Convert an empty matched network prepare into the exact lower-step receipt. -/
theorem lower_empty_to_call
    {before : Point} {out nextStack : Stack R MB} {deviceOut : D} {answer : iface.Went}
    (related : Related before.concrete.ifaceState before.concrete.sockets before.control before.joined)
    (fast : tx.Stack.prepare_lower before.concrete.ifaceState.stack = ok (none, nextStack))
    (chain : chainPrepare R MB
      ⟨before.concrete.ifaceState.stack.link, before.concrete.ifaceState.stack.ip, before.control.networkPending⟩
      before.concrete.ifaceState.stack.last_now = ok (none, ⟨nextStack.link, nextStack.ip, .Nothing⟩))
    (turn : nextStack.turn = before.concrete.ifaceState.stack.turn)
    (returned : iface.egress.InterfaceOf.lower_step driver before.concrete.ifaceState.stack now
      before.concrete.dev = ok (answer, out, deviceOut)) :
    ∃ control joined,
      let next : Point := ⟨{ before.concrete with
        ifaceState := { before.concrete.ifaceState with stack := out }, dev := deviceOut }, control, joined⟩
      LowerCall driver now tcp udp before answer none next ∧
        Related next.concrete.ifaceState next.concrete.sockets next.control next.joined := by
  obtain ⟨ran, prepared, kept⟩ := lower_step_nothing driver now before.concrete.dev
    before.concrete.ifaceState _ before.concrete.sockets before.control before.joined related fast chain turn
  cases Library.ok_inj (ran.symm.trans returned)
  exact ⟨{ before.control with networkPending := .Nothing },
    ⟨⟨out.link, out.ip, .Nothing⟩, before.joined.upper, before.control.transportPending⟩,
    .idle ran prepared rfl (congrArg (fun j => j.pending) related).symm rfl, kept⟩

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
  exact lower_empty_to_call related fast chain rfl returned

/-- Match a Link frame produced by any network preparation, including
a Link prepare after a deferred or refused IP frame. -/
theorem lower_link_plan_to_call
    {before : Point} {out staged : Stack R MB} {deviceOut : D} {answer : iface.Went}
    {header : fictionet_core.layer.Header fictionet_interface_frames.Device}
    (related : Related before.concrete.ifaceState before.concrete.sockets before.control before.joined)
    (fast : tx.Stack.prepare_lower before.concrete.ifaceState.stack = ok (some (.Link ⟨header.len, header.len⟩), staged))
    (chain : chainPrepare R MB
      ⟨before.concrete.ifaceState.stack.link, before.concrete.ifaceState.stack.ip, before.control.networkPending⟩
      before.concrete.ifaceState.stack.last_now = ok (some header, ⟨staged.link, staged.ip, .Lower⟩))
    (turn : staged.turn = before.concrete.ifaceState.stack.turn)
    (clock : staged.last_now = before.concrete.ifaceState.stack.last_now)
    (emit : ∀ buf : Slice U8, buf.length = header.len.val →
      ∃ next bytes, linkTakes.LayerInst.emit staged.link staged.last_now buf =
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
  obtain ⟨joinedPrep, kept⟩ := prepare_lower_lift_link_offer tcp udp before.concrete.ifaceState staged
    before.concrete.sockets before.control before.joined header related turn chain
  have networkState : before.joined.lower = ⟨before.concrete.ifaceState.stack.link,
      before.concrete.ifaceState.stack.ip, before.control.networkPending⟩ :=
    congrArg (fun j => j.lower) related
  refine lower_offer_to_call fast rfl (networkState.symm ▸ chain) joinedPrep kept deviceSize ?_ returned
  intro buf bytes stack length emitted
  have size : buf.length = header.len.val := congrArg (fun n : Usize => n.val) length
  obtain ⟨link', bytes', wrote, size'⟩ := emit buf size
  have progress : ∃ ip', (ipLayer R MB).lower_progress staged.ip = ok ip' := by
    rcases IpEffect.ip_lower_progress_effect (ipMem R MB) staged.ip with h | h
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  obtain ⟨ip', progressed⟩ := progress
  have matchedEmit := StackDriven.Prepare.iface_link_emit tcp udp
    staged
    before.concrete.sockets.tcp.host before.concrete.sockets.udp.udp before.control.holder
    buf bytes' link' ip' wrote progressed (size'.trans size.symm)
  rw [length] at matchedEmit
  have eq := Library.ok_inj (matchedEmit.1.symm.trans emitted)
  cases eq
  refine ⟨{ before.control with networkPending := .Nothing, transportPending := .Nothing },
    ⟨⟨link', ip', .Nothing⟩, before.joined.upper, .Nothing⟩, ?_, ?_⟩
  · have upper : before.joined.upper = (joinedView before.concrete.ifaceState before.concrete.sockets before.control).upper :=
      congrArg (fun j => j.upper) related
    rw [kept, upper, ← clock]
    simpa only [joinedView, turn] using matchedEmit.2
  · exact Related.frame kept (fun j => { j with lower := ⟨link', ip', .Nothing⟩, pending := .Nothing }) rfl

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
  let staged := { before.concrete.ifaceState.stack with
    link := link, link_due := if link.due < link.arp_due then link.due else link.arp_due }
  obtain ⟨fast, _, _⟩ := prepare_lower_iface_link_ready tcp udp before.concrete.ifaceState
    before.concrete.sockets before.control before.joined header link related cache linkClock prepared
  have chain : chainPrepare R MB
      ⟨before.concrete.ifaceState.stack.link, before.concrete.ifaceState.stack.ip, before.control.networkPending⟩
      before.concrete.ifaceState.stack.last_now = ok (some header, ⟨staged.link, staged.ip, .Lower⟩) := by
    unfold chainPrepare fictionet_core.layer.Chain.Insts.Fictionet_coreLayerLayer.prepare
      fictionet_core.layer.prepare_through
    rw [prepared, Std.bind_ok, uncurry_apply_pair, Std.bind_ok]
    rfl
  exact lower_link_plan_to_call (staged := staged) related fast chain rfl rfl emit deviceSize returned

/-- The Link RFC relation supplies the successful exact-length emission
of a ready frame. The clock and deadline-cache facts select the native arm. -/
theorem lower_live_link_ready_to_call
    {before : Point} {out : Stack R MB} {deviceOut : D} {answer : iface.Went}
    {link : StackDriven.LinkState} {header : fictionet_core.layer.Header fictionet_interface_frames.Device}
    {E F U W N Q A : Type} {api : Machines.Calls.Api StackDriven.LinkState Q A}
    {r : Machines.Rfc E F U W N} {reading bound back backUp linkRel sized sizedDown logs history}
    (spec : Machines.Calls.MeetsRfc linkTakes api r reading bound back backUp linkRel sized sizedDown)
    (live : linkRel before.concrete.ifaceState.stack.link logs history)
    (related : Related before.concrete.ifaceState before.concrete.sockets before.control before.joined)
    (cache : before.concrete.ifaceState.stack.link_due.val =
      min before.concrete.ifaceState.stack.link.due.val before.concrete.ifaceState.stack.link.arp_due.val)
    (linkClock : before.concrete.ifaceState.stack.link.now.val ≤ before.concrete.ifaceState.stack.last_now.val)
    (prepared : linkTakes.LayerInst.prepare before.concrete.ifaceState.stack.link
      before.concrete.ifaceState.stack.last_now = ok (some header, link))
    (deviceSize : ∀ {buf : Slice U8} {back}, driver.transmit before.concrete.dev now header.len =
      ok (some buf, back) → header.len ≤ buf.len → buf.len = header.len)
    (returned : iface.egress.InterfaceOf.lower_step driver before.concrete.ifaceState.stack now
      before.concrete.dev = ok (answer, out, deviceOut)) :
    ∃ control joined frame,
      let next : Point := ⟨{ before.concrete with
        ifaceState := { before.concrete.ifaceState with stack := out }, dev := deviceOut }, control, joined⟩
      LowerCall driver now tcp udp before answer frame next ∧
        Related next.concrete.ifaceState next.concrete.sockets next.control next.joined := by
  obtain ⟨offer, link', _, actual, _, _, offers, _⟩ := spec.prepare before.concrete.ifaceState.stack.last_now live
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (actual.symm.trans prepared))
  apply lower_link_ready_to_call related cache linkClock prepared _ deviceSize returned
  intro buf length
  obtain ⟨sent, bytes, _, wrote, preserved, _⟩ := (offers header rfl).2.2.2.1 buf length
  exact ⟨sent, bytes, wrote, preserved⟩

#print axioms lower_live_link_ready_to_call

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

/-- Match a prepared IP frame with an immediate Link header. Native emit
provides all the wrappings and padding consumed by the joined emit proof. -/
theorem lower_ip_ready_to_call
    {before : Point} {out : Stack R MB} {deviceOut : D} {answer : iface.Went}
    {link headed : StackDriven.LinkState} {ip : StackDriven.IpState R MB} {total : Usize}
    {unit : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)}
    {header : fictionet_core.layer.Header fictionet_interface_frames.Device}
    (related : Related before.concrete.ifaceState before.concrete.sockets before.control before.joined)
    (cache : before.concrete.ifaceState.stack.link_due.val =
      min before.concrete.ifaceState.stack.link.due.val before.concrete.ifaceState.stack.link.arp_due.val)
    (linkClock : before.concrete.ifaceState.stack.link.now.val ≤ before.concrete.ifaceState.stack.last_now.val)
    (ipClock : before.concrete.ifaceState.stack.ip.host.now.val ≤ before.concrete.ifaceState.stack.last_now.val)
    (linkIdle : linkTakes.LayerInst.prepare before.concrete.ifaceState.stack.link
      before.concrete.ifaceState.stack.last_now = ok (none, link))
    (ipReady : (ipLayer R MB).prepare before.concrete.ifaceState.stack.ip
      before.concrete.ifaceState.stack.last_now = ok (some unit, ip))
    (resolved : linkTakes.LayerInst.header link unit.requested = ok (.Now header, headed))
    (added : header.len + unit.len = ok total)
    (deviceSize : ∀ {len : Usize} {buf : Slice U8} {back}, driver.transmit before.concrete.dev now len =
      ok (some buf, back) → len ≤ buf.len → buf.len = len)
    (returned : iface.egress.InterfaceOf.lower_step driver before.concrete.ifaceState.stack now
      before.concrete.dev = ok (answer, out, deviceOut)) :
    ∃ control joined frame,
      let next : Point := ⟨{ before.concrete with
        ifaceState := { before.concrete.ifaceState with stack := out }, dev := deviceOut }, control, joined⟩
      LowerCall driver now tcp udp before answer frame next ∧
        Related next.concrete.ifaceState next.concrete.sockets next.control next.joined := by
  obtain ⟨fast, joinedPrep, kept, network⟩ := prepare_lower_iface_ip_ready tcp udp before.concrete.ifaceState
    before.concrete.sockets before.control before.joined unit header link headed ip total related
    cache linkClock ipClock linkIdle ipReady resolved added
  have sumSpec := UScalar.add_equiv header.len unit.len
  rw [added] at sumSpec
  have totalSize : total.val = header.len.val + unit.len.val := sumSpec.2.1
  have head : header.len ≤ total := by change header.len.val ≤ total.val; omega
  have room : total ≤ (if total < header.least then header.least else total) := by
    split
    · exact le_of_lt (by assumption)
    · exact le_rfl
  refine lower_offer_to_call fast rfl network joinedPrep kept deviceSize ?_ returned
  intro buf bytes final len emitted
  exact lower_ip_emit_match (before := before) (plan := {
    link_len := header.len, total, frame_len := if total < header.least then header.least else total,
    request := unit.requested }) kept rfl head room len emitted

/-- Finish a lower prepare that returned to Link after an IP refusal or
deferral. Preserve the IP writeback even when Link also has no frame. -/
theorem lower_reprepare_to_call
    {before : Point} {out staged : Stack R MB} {deviceOut : D} {answer : iface.Went}
    {offer : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (related : Related before.concrete.ifaceState before.concrete.sockets before.control before.joined)
    (fast : tx.Stack.prepare_lower before.concrete.ifaceState.stack =
      ok (offer.map (fun header => .Link ⟨header.len,
        if header.len < header.least then header.least else header.len⟩), staged))
    (chain : chainPrepare R MB
      ⟨before.concrete.ifaceState.stack.link, before.concrete.ifaceState.stack.ip, before.control.networkPending⟩
      before.concrete.ifaceState.stack.last_now =
      ok (offer, ⟨staged.link, staged.ip, offer.elim .Nothing (fun _ => .Lower)⟩))
    (turn : staged.turn = before.concrete.ifaceState.stack.turn)
    (clock : staged.last_now = before.concrete.ifaceState.stack.last_now)
    (leastZero : ∀ header, offer = some header → header.least = 0#usize)
    (emit : ∀ header, offer = some header → ∀ buf : Slice U8, buf.length = header.len.val →
      ∃ next bytes, linkTakes.LayerInst.emit staged.link staged.last_now buf =
        ok (next, bytes) ∧ bytes.length = header.len.val)
    (deviceSize : ∀ {len : Usize} {buf : Slice U8} {back}, driver.transmit before.concrete.dev now len =
      ok (some buf, back) → len ≤ buf.len → buf.len = len)
    (returned : iface.egress.InterfaceOf.lower_step driver before.concrete.ifaceState.stack now
      before.concrete.dev = ok (answer, out, deviceOut)) :
    ∃ control joined frame,
      let next : Point := ⟨{ before.concrete with
        ifaceState := { before.concrete.ifaceState with stack := out }, dev := deviceOut }, control, joined⟩
      LowerCall driver now tcp udp before answer frame next ∧
        Related next.concrete.ifaceState next.concrete.sockets next.control next.joined := by
  cases offer with
  | none =>
    obtain ⟨c, j, step, kept⟩ := lower_empty_to_call related fast chain turn returned
    exact ⟨c, j, none, step, kept⟩
  | some header =>
    have least := leastZero header rfl
    have fits : ¬ header.len < header.least := by rw [least]; scalar_tac
    simp only [Option.map_some, fits, ↓reduceIte] at fast
    exact lower_link_plan_to_call related fast chain turn clock (emit header rfl) deviceSize returned

#print axioms lower_reprepare_to_call

#print axioms lower_ip_ready_to_call

#print axioms lower_ip_emit_match

#print axioms lower_both_idle_to_call
#print axioms lower_link_ready_to_call

#print axioms transmit_receipt_of_lent
#print axioms lower_offer_to_call

end StackGlue.Poll
