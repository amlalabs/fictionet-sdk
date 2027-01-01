import FictionetStack.Groups.tx_Stack_emit_local_tcp_into
import FictionetStack.Groups.tx_Stack_emit_local_udp_into
import IpLayer.Top.Inside.Wrap
import Library
import StackProofs.Acceptance.OnMemory
import StackProofs.Effect.Tx.Memory
import IpLayer.Top.WrapBehind
import StackProofs.Lemmas.RangeWritten
import StackProofs.Lemmas.StackMemory

/-! # `emit_local_tcp_into`, `emit_local_udp_into`: a transport's packet to the host itself is written -/

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackEffect (StackIp)

set_option autoImplicit false

namespace StackEffect.Tx

variable {lm : _root_.Link.Calls.LinkMemory}

variable {im : IpMemory} {M Buffer Runs Rows Owed Meta Payload Addresses : Type}

/-- `memory` is that of IP's reassembly, written only where a packet inside the host has its place. -/
def WroteScratch (ip : StackIp im) (memory : im.Reassembly) : Prop :=
  ∃ len place before after, fictionet_layer_ip.reasm.Reassembly.local_scratch (ipMem im) ip.reasm len = ok (some place) ∧
    im.reassemblyRef.as_ref ip.reasm.memory = ok before ∧ im.reassemblyRef.as_ref memory = ok after ∧
    after.length = before.length ∧ ∀ p < place.val, after.val[p]? = before.val[p]?

/-- Memory that nothing was written to is as it was before the place. -/
theorem scratch_kept {ip : StackIp im} {len start : Usize}
    (room : fictionet_layer_ip.reasm.Reassembly.local_scratch (ipMem im) ip.reasm len = ok (some start)) :
    WroteScratch ip ip.reasm.memory :=
  let ⟨_, _, reads, _⟩ := im.reassemblyLaw ip.reasm.memory
  ⟨_, _, _, _, room, reads, reads, rfl, fun _ _ => rfl⟩

/-- What was written into the place is read there again. -/
theorem scratch_written {ip : StackIp im} {len start stop : Usize} {octets lent packet : Slice U8}
    {putBack : Slice U8 → im.Reassembly} {back : Slice U8 → Slice U8}
    (room : fictionet_layer_ip.reasm.Reassembly.local_scratch (ipMem im) ip.reasm len = ok (some start))
    (lends : im.reassemblyMut.as_mut ip.reasm.memory = ok (octets, putBack))
    (opened : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) octets { start, «end» := stop } =
      ok (lent, back)) (same : packet.length = lent.length) :
    WroteScratch ip (putBack (back packet)) ∧ im.reassemblyRef.as_ref (putBack (back packet)) = ok (back packet) ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) (back packet) { start, «end» := stop } =
        ok packet := by
  obtain ⟨_, _, reads, lends', law⟩ := im.reassemblyLaw ip.reasm.memory
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (lends'.symm.trans lends)
  have long := (Counted.len_index_mut_range opened).2.2 packet
  exact ⟨⟨_, _, _, _, room, reads, law _ long, long, fun _ => StackGlue.Poll.slice_range_before opened⟩, law _ long,
    StackGlue.Poll.slice_range_written opened same⟩

/-- The octets `packet` stand in the scratch space from `place` to `stop`. -/
abbrev Stands (s : stackOn! lm im) (place stop : Usize) (packet : Slice U8) : Prop :=
  ∃ octets, im.reassemblyRef.as_ref s.ip.reasm.memory = ok octets ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) octets { start := place, «end» := stop } = ok
        packet

/-- `room` is as long as the packet, and the transport's octets, `body`, were written behind the header into what `lent`
was. -/
def BodyWritten (plan : tx.IpPlan) (lent body room : Slice U8) : Prop :=
  ∃ whole back, whole.length = plan.total.val ∧
    core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) whole
      { start := plan.hdr_len, «end» := plan.total } = ok (lent, back) ∧ room = back body

theorem BodyWritten.stands {plan : tx.IpPlan} {lent body room : Slice U8} (written : BodyWritten plan lent body room)
    (same : body.length = lent.length) : lent.length + plan.hdr_len.val = plan.total.val ∧
      room.length = plan.total.val ∧ room.val.drop plan.hdr_len.val = body.val := by
  obtain ⟨whole, back, size, opened, rfl⟩ := written
  obtain ⟨reach, -, kept⟩ := Counted.len_index_mut_range opened
  exact ⟨reach, (kept _).trans size, StackGlue.Poll.slice_range_behind opened size.symm same⟩

/-- What `emit` writes in the room that it is lent. -/
def emitBody {Host : Type} (emit : Slice U8 → Result (Host × Slice U8)) (lent : Slice U8) : Result (Slice U8) := do
  let (_, body) ← emit lent
  ok body

/-- The place at `start` of the scratch space `memory` when `write` has put a transport's octets behind IP's header there, before
IP writes that header. -/
def localRoom (memory : im.Reassembly) (plan : tx.IpPlan) (start : Usize) (write : Slice U8 → Result (Slice U8)) :
    Result (Slice U8) := do
  let stop ← start + plan.total
  let (octets, _) ← im.reassemblyMut.as_mut memory
  let (whole, _) ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) octets { start := start, «end» := stop }
  let (lent, back) ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) whole
    { start := plan.hdr_len, «end» := plan.total }
  let body ← write lent
  ok (back body)

/-- What `emit_local_tcp_into` does: nothing when the packet does not fit, or TCP writes its unit and IP the header,
and the packet stands in the scratch space of the reassembly. -/
inductive EmitLocalTcp (mem : fictionet_layer_tcp.memory.Memory M Buffer Runs Rows Owed) (s : stackOn! lm im)
    (host : fictionet_layer_tcp.Tcp M Buffer Runs Rows Owed) (plan : tx.IpPlan) :
    Option (Usize × Slice U8) → stackOn! lm im → fictionet_layer_tcp.Tcp M Buffer Runs Rows Owed → Prop
  | full : EmitLocalTcp mem s host plan none s host
  | wrote {host' out out' start room packet wrapped memory}
      (header : plan.hdr_len ≤ plan.total) (fits : tx.can_wrap_local_len plan.request plan.total = ok true)
      (emitted : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit mem
        host s.last_now out = ok (host', out'))
      (wraps : fictionet_layer_ip.Host.wrap_inside (ipMem im) s.ip.host s.last_now plan.request room = ok (wrapped, packet))
      (written : WroteScratch s.ip memory) (body : BodyWritten plan out out' room)
      (placed : localRoom s.ip.reasm.memory plan start (emitBody
        (fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit mem host s.last_now)) =
          ok room) :
      EmitLocalTcp mem s host plan (some (start, packet))
        { s with ip := { s.ip with host := wrapped, reasm := { s.ip.reasm with memory := memory } }, turn := .Second } host'

theorem EmitLocalTcp.of_run {mem : fictionet_layer_tcp.memory.Memory M Buffer Runs Rows Owed} {s s' : stackOn! lm im}
    {host host' : fictionet_layer_tcp.Tcp M Buffer Runs Rows Owed} {plan : tx.IpPlan} {place : Option Usize}
    (run : tx.Stack.emit_local_tcp_into lm.mem im.mem mem s host plan = ok (place, s', host')) :
    (place = none ∧ EmitLocalTcp mem s host plan none s' host') ∨
      ∃ start stop packet, place = some start ∧ start + plan.total = ok stop ∧ Stands s' start stop packet ∧
        EmitLocalTcp mem s host plan (some (start, packet)) s' host' := by
  unfold tx.Stack.emit_local_tcp_into at run
  split at run
  · cases Library.ok_inj run; exact .inl ⟨rfl, .full⟩
  rename_i header
  obtain ⟨fits, asked, run⟩ := Library.bind_ok_inv run
  split at run
  swap
  · cases Library.ok_inj run; exact .inl ⟨rfl, .full⟩
  rename_i yes
  subst yes
  obtain ⟨room, gives, run⟩ := Library.bind_ok_inv run
  cases room with
  | none => cases Library.ok_inj run; exact .inl ⟨rfl, .full⟩
  | some place =>
    obtain ⟨⟨_, _⟩, lends, run⟩ := Library.bind_ok_inv run
    obtain ⟨stop, reach, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, opened, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, body, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, emitted, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, wraps, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    obtain ⟨written, reads, stands⟩ := scratch_written gives lends opened
      ((IpLayerTop.host_wrap_length (IpLayerTop.wrap_of_inside wraps)).trans ((Counted.len_index_mut_range body).2.2 _))
    exact .inr ⟨place, stop, _, rfl, reach, ⟨_, reads, stands⟩,
      .wrote (Nat.le_of_not_lt header) asked emitted wraps written
        ⟨_, _, StackGlue.Poll.slice_range_length opened reach, body, rfl⟩
        (by simp only [localRoom, emitBody, reach, show im.reassemblyMut.as_mut _ = _ from lends, opened, body, emitted, bind_ok,
          uncurry_apply_pair])⟩

/-- The packet was refused for its length or for want of room behind the reassemblies. -/
theorem emit_local_tcp_none {mem : fictionet_layer_tcp.memory.Memory M Buffer Runs Rows Owed} {s s' : stackOn! lm im}
    {host host' : fictionet_layer_tcp.Tcp M Buffer Runs Rows Owed} {plan : tx.IpPlan} (header : plan.hdr_len ≤ plan.total)
    (run : tx.Stack.emit_local_tcp_into lm.mem im.mem mem s host plan = ok (none, s', host')) :
    tx.can_wrap_local_len plan.request plan.total = ok false ∨
      fictionet_layer_ip.reasm.Reassembly.local_scratch (ipMem im) s.ip.reasm plan.total = ok none := by
  unfold tx.Stack.emit_local_tcp_into at run
  rw [ite_eq_right (show ¬ plan.hdr_len > plan.total from Nat.not_lt.mpr header)] at run
  obtain ⟨fits, asked, run⟩ := Library.bind_ok_inv run
  cases fits with
  | false => exact .inl asked
  | true =>
    obtain ⟨room, gives, run⟩ := Library.bind_ok_inv run
    cases room with
    | none => exact .inr gives
    | some =>
      iterate 6 obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run

/-- What `emit_local_udp_into` does: nothing when the packet does not fit, or UDP writes its unit and IP the header,
and the packet stands in the scratch space of the reassembly. -/
inductive EmitLocalUdp (mem : fictionet_layer_udp.memory.Memory M Meta Payload Rows Addresses) (s : stackOn! lm im)
    (host : fictionet_layer_udp.Udp M Meta Payload Rows Addresses) (plan : tx.IpPlan) :
    Option (Usize × Slice U8) → stackOn! lm im → fictionet_layer_udp.Udp M Meta Payload Rows Addresses → Prop
  | full : EmitLocalUdp mem s host plan none s host
  | wrote {host' out out' start room packet wrapped memory}
      (header : plan.hdr_len ≤ plan.total) (fits : tx.can_wrap_local_len plan.request plan.total = ok true)
      (emitted : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit mem
        host s.last_now out = ok (host', out'))
      (wraps : fictionet_layer_ip.Host.wrap_inside (ipMem im) s.ip.host s.last_now plan.request room = ok (wrapped, packet))
      (written : WroteScratch s.ip memory) (body : BodyWritten plan out out' room)
      (placed : localRoom s.ip.reasm.memory plan start (emitBody
        (fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit mem host s.last_now)) =
          ok room) :
      EmitLocalUdp mem s host plan (some (start, packet))
        { s with ip := { s.ip with host := wrapped, reasm := { s.ip.reasm with memory := memory } }, turn := .First } host'

theorem EmitLocalUdp.of_run {mem : fictionet_layer_udp.memory.Memory M Meta Payload Rows Addresses} {s s' : stackOn! lm im}
    {host host' : fictionet_layer_udp.Udp M Meta Payload Rows Addresses} {plan : tx.IpPlan} {place : Option Usize}
    (run : tx.Stack.emit_local_udp_into lm.mem im.mem mem s host plan = ok (place, s', host')) :
    (place = none ∧ EmitLocalUdp mem s host plan none s' host') ∨
      ∃ start stop packet, place = some start ∧ start + plan.total = ok stop ∧ Stands s' start stop packet ∧
        EmitLocalUdp mem s host plan (some (start, packet)) s' host' := by
  unfold tx.Stack.emit_local_udp_into at run
  split at run
  · cases Library.ok_inj run; exact .inl ⟨rfl, .full⟩
  rename_i header
  obtain ⟨fits, asked, run⟩ := Library.bind_ok_inv run
  split at run
  swap
  · cases Library.ok_inj run; exact .inl ⟨rfl, .full⟩
  rename_i yes
  subst yes
  obtain ⟨room, gives, run⟩ := Library.bind_ok_inv run
  cases room with
  | none => cases Library.ok_inj run; exact .inl ⟨rfl, .full⟩
  | some place =>
    obtain ⟨⟨_, _⟩, lends, run⟩ := Library.bind_ok_inv run
    obtain ⟨stop, reach, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, opened, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, body, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, emitted, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, wraps, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    obtain ⟨written, reads, stands⟩ := scratch_written gives lends opened
      ((IpLayerTop.host_wrap_length (IpLayerTop.wrap_of_inside wraps)).trans ((Counted.len_index_mut_range body).2.2 _))
    exact .inr ⟨place, stop, _, rfl, reach, ⟨_, reads, stands⟩,
      .wrote (Nat.le_of_not_lt header) asked emitted wraps written
        ⟨_, _, StackGlue.Poll.slice_range_length opened reach, body, rfl⟩
        (by simp only [localRoom, emitBody, reach, show im.reassemblyMut.as_mut _ = _ from lends, opened, body, emitted, bind_ok,
          uncurry_apply_pair])⟩

/-- The packet was refused for its length or for want of room behind the reassemblies. -/
theorem emit_local_udp_none {mem : fictionet_layer_udp.memory.Memory M Meta Payload Rows Addresses} {s s' : stackOn! lm im}
    {host host' : fictionet_layer_udp.Udp M Meta Payload Rows Addresses} {plan : tx.IpPlan} (header : plan.hdr_len ≤ plan.total)
    (run : tx.Stack.emit_local_udp_into lm.mem im.mem mem s host plan = ok (none, s', host')) :
    tx.can_wrap_local_len plan.request plan.total = ok false ∨
      fictionet_layer_ip.reasm.Reassembly.local_scratch (ipMem im) s.ip.reasm plan.total = ok none := by
  unfold tx.Stack.emit_local_udp_into at run
  rw [ite_eq_right (show ¬ plan.hdr_len > plan.total from Nat.not_lt.mpr header)] at run
  obtain ⟨fits, asked, run⟩ := Library.bind_ok_inv run
  cases fits with
  | false => exact .inl asked
  | true =>
    obtain ⟨room, gives, run⟩ := Library.bind_ok_inv run
    cases room with
    | none => exact .inr gives
    | some =>
      iterate 6 obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run

/-- The packet is written without a look at the link or the generation: a change of them goes through the call. -/
theorem emit_local_tcp_link {mem : fictionet_layer_tcp.memory.Memory M Buffer Runs Rows Owed} {s : stackOn! lm im}
    {host : fictionet_layer_tcp.Tcp M Buffer Runs Rows Owed} {plan : tx.IpPlan} (change : type_of% s.link → type_of% s.link)
        (gen : U64) :
    tx.Stack.emit_local_tcp_into lm.mem im.mem mem { s with link := change s.link, config_gen := gen } host plan =
      (tx.Stack.emit_local_tcp_into lm.mem im.mem mem s host plan >>= fun r =>
        ok (r.1, { r.2.1 with link := change r.2.1.link, config_gen := gen }, r.2.2)) := by
  unfold tx.Stack.emit_local_tcp_into
  simp only [bind_tc_eq]
  split
  · simp only [bind_ok]
  simp only [Std.bind_assoc]
  refine Library.bind_congr_of_ok fun yes _ => ?_
  cases yes with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
  | true =>
    simp only [↓reduceIte, Std.bind_assoc]
    refine Library.bind_congr_of_ok fun room _ => ?_
    cases room with
    | none => simp only [bind_ok]
    | some =>
      simp only [Std.bind_assoc]
      refine Library.bind_congr_of_ok fun ⟨_, _⟩ _ => ?_
      simp only [uncurry_apply_pair, Std.bind_assoc]
      refine Library.bind_congr_of_ok fun _ _ => ?_
      iterate 4
        refine Library.bind_congr_of_ok fun ⟨_, _⟩ _ => ?_
        simp only [uncurry_apply_pair, Std.bind_assoc, bind_ok]

/-- The packet is written without a look at the link or the generation: a change of them goes through the call. -/
theorem emit_local_udp_link {mem : fictionet_layer_udp.memory.Memory M Meta Payload Rows Addresses} {s : stackOn! lm im}
    {host : fictionet_layer_udp.Udp M Meta Payload Rows Addresses} {plan : tx.IpPlan} (change : type_of% s.link → type_of% s.link)
        (gen : U64) :
    tx.Stack.emit_local_udp_into lm.mem im.mem mem { s with link := change s.link, config_gen := gen } host plan =
      (tx.Stack.emit_local_udp_into lm.mem im.mem mem s host plan >>= fun r =>
        ok (r.1, { r.2.1 with link := change r.2.1.link, config_gen := gen }, r.2.2)) := by
  unfold tx.Stack.emit_local_udp_into
  simp only [bind_tc_eq]
  split
  · simp only [bind_ok]
  simp only [Std.bind_assoc]
  refine Library.bind_congr_of_ok fun yes _ => ?_
  cases yes with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
  | true =>
    simp only [↓reduceIte, Std.bind_assoc]
    refine Library.bind_congr_of_ok fun room _ => ?_
    cases room with
    | none => simp only [bind_ok]
    | some =>
      simp only [Std.bind_assoc]
      refine Library.bind_congr_of_ok fun ⟨_, _⟩ _ => ?_
      simp only [uncurry_apply_pair, Std.bind_assoc]
      refine Library.bind_congr_of_ok fun _ _ => ?_
      iterate 4
        refine Library.bind_congr_of_ok fun ⟨_, _⟩ _ => ?_
        simp only [uncurry_apply_pair, Std.bind_assoc, bind_ok]

end StackEffect.Tx
