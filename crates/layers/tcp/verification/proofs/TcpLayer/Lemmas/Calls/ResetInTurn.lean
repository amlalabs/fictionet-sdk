import TcpLayer.Effect.Tcp.LayerPrepare
import TcpLayer.Lemmas.Dispatch.FindDispatchRfc
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.Queue.QueuedBytes
import TcpLayer.Lemmas.Queue.ReplyOrRow
import TcpLayer.Lemmas.Timers.Reset.SendOfOwedFields

/-! # An owed reset goes now, or after one segment of a connection

Replies owed to no connection and the segments of connections go in turn, so neither holds the other back.

* `prepare_emit_reset_rfc`: when it is the replies' turn, the oldest one goes, a segment that meets
  `TcpProtoSpec.RstFormOk` (RFC 9293 3.5.2).
* `prepare_emit_reset_after_row_rfc`: whoever's turn it is, the oldest one goes, or a segment of a connection
  goes and the oldest one next.

Both are about a host that has put nothing off. The second says what follows when `prepare`, and then `emit`,
returned. That they return, in every state that calls reach and for every buffer of the header's length, is the
clause `prepare` of `Machines.Calls.MeetsRfc`, which `TcpTop.tcp_meets_rfc` proves of this layer. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option quotPrecheck false

namespace TcpLayerCalls

/-! ## Notations into `rfc/tcp` (no package definitions in statements) -/

local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l

local notation "net⟦" n "⟧" => (match (generalizing := false) n with
  | fictionet_proto_tcp.segment.Network.V4 s d =>
    TcpProtoSpec.Network.ipv4 (UScalar.bv s) (UScalar.bv d)
  | fictionet_proto_tcp.segment.Network.V6 s d =>
    TcpProtoSpec.Network.ipv6 (UScalar.bv s) (UScalar.bv d))

/-- The reply that the host `s` owes in the place `nth`, counted from the oldest. -/
local notation "owed⟦" lw ", " s ", " nth "⟧" =>
  (Slice.val (PoolProofs.Lawful.view lw (Tcp.owed s)))[
    (UScalar.val (Tcp.owed_start s) + nth) % Slice.length (PoolProofs.Lawful.view lw (Tcp.owed s))]?

/-- The owed reply `o` goes: `prepare` answers its header, and `emit` writes into `out` a segment that answers
`s_in`, a reset of the form RFC 9293 asks or the SYN,ACK of a cookie. -/
local notation "goes⟦" mem ", " s ", " now ", " out ", " o ", " sg ", " s_in ", " rep "⟧" =>
  ∃ (hdr : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)) (s1 : Tcp _ _ _ _ _),
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare mem s now =
      ok (some hdr, s1) ∧
    hdr.len.val = (if Owed.syn_mss o = 0#u16 then 20 else 24) ∧
    hdr.requested.protocol = 6#u8 ∧
    hdr.least = 0#usize ∧
    ∃ (s2 : Tcp _ _ _ _ _) (out' : Slice U8) (r : TcpProtoSpec.Segment),
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit mem s1 now out =
        ok (s2, out') ∧
      s2.prepared = .Nothing ∧
      TcpProtoSpec.Encodes net⟦conn.Ends.network (Owed.ends o)⟧ r ⟪out'.val⟫ ∧
      ((match (generalizing := false) rep with
        | arrive.Reply.None => False
        | arrive.Reply.Advise => False
        | arrive.Reply.Reset q => Owed.seq o = q ∧ Owed.ack o = 0#u32 ∧ Owed.flags o = arrive.RST
        | arrive.Reply.ResetAck a =>
          Owed.seq o = 0#u32 ∧ Owed.ack o = a ∧ Owed.flags o = (arrive.RST ||| arrive.ACK)) →
        TcpProtoSpec.RstFormOk s_in r) ∧
      (Owed.flags o = (arrive.SYN ||| arrive.ACK) →
        Owed.ack o = core.num.U32.wrapping_add (arrive.Seg.seq sg) 1#u32 → Owed.syn_mss o ≠ 0#u16 →
        r.header.srcPort = (TcpProtoSpec.Segment.header s_in).dstPort ∧
        r.header.dstPort = (TcpProtoSpec.Segment.header s_in).srcPort ∧
        r.header.seq = UInt32.ofNat (UScalar.val (Owed.seq o)) ∧
        r.header.ack = (TcpProtoSpec.Segment.header s_in).seq + 1 ∧
        r.header.flags = TcpProtoSpec.Cookie.synAckOnly ∧ r.header.window = 0 ∧
        r.options = [TcpProtoSpec.TcpOption.mss (UInt16.ofNat (UScalar.val (Owed.syn_mss o)))] ∧
        0 < (UInt16.ofNat (UScalar.val (Owed.syn_mss o))).toNat ∧ r.data = [])

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst mem.coreconvertAsMutSelf_OwedSliceOwedInst)
  {s : Tcp M Bf Rn Rw Ow} (now : U64) (out : Slice U8) (sg : arrive.Seg) (s_in : TcpProtoSpec.Segment)
  (rep : arrive.Reply) {o : Owed}
  (hstart : s.owed_start.val < (lw.view s.owed).length)
  (hlen : s.owed_len.val ≤ (lw.view s.owed).length)
  (hpos : 0 < s.owed_len.val) (hdef : s.deferred_mask = 0#u8)
  (oldest : owed⟦lw, s, 0⟧ = some o)
  (hout : out.length = if o.syn_mss = 0#u16 then 20 else 24)
  (hts : o.ts_present = false)
  (hseq : s_in.header.seq = UInt32.ofNat sg.seq.val)
  (hack : s_in.header.ack = UInt32.ofNat sg.ack.val)
  (hf : s_in.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val)
  (ht : sg.text.val = s_in.data.length) (hlt : sg.text.val < 4294967296)
  (hrst : s_in.header.flags.rst = false)
  (hrep : arrive.reset_for sg = ok rep)
  (hports : UInt16.ofNat o.ends.local_port.val = s_in.header.dstPort ∧
    UInt16.ofNat o.ends.remote_port.val = s_in.header.srcPort)

/-- A host that owes a reply and has put nothing off asks to be polled at once. -/
private theorem wake_owing (hpos : 0 < s.owed_len.val) (hdef : s.deferred_mask = 0#u8) :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake mem s = ok 0#u64 := by
  unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake Tcp.earliest
  rw [TcpEffect.Tcp.chosen_owed_eq, bind_ok, TcpEffect.chosenOwed_first (by rw [hdef]; simp),
    ite_eq_left (show 0#usize < s.owed_len from hpos)]

include hout hts hseq hack hf ht hlt hrst hrep hports in
/-- The oldest reply goes when `choose_len` chooses it. -/
theorem goes_of_chosen {chosen : Tcp M Bf Rn Rw Ow}
    (choice : Tcp.choose_len mem s now = ok (some (TcpEffect.wireLen o), chosen))
    (isReply : chosen.prepared = .Reset) (ring : TcpLayerTopInv.OwedRing lw chosen)
    (reply : TcpLayerTopInv.ChosenReply lw chosen o)
    (clock : (TcpLayerStepClock.effNow s now).val ≤ chosen.clock.val) :
    goes⟦mem, s, now, out, o, sg, s_in, rep⟧ := by
  have read := TcpEffect.Tcp.owed_at_chosen ring reply
  have size : (TcpEffect.wireLen o).val = if o.syn_mss = 0#u16 then 20 else 24 := by
    rw [TcpEffect.wireLen_val, hts]
    by_cases none_ : o.syn_mss = 0#u16 <;> simp [none_]
  obtain ⟨ip, hip⟩ := TcpLayerHost.send_of_owed_ok o (TcpEffect.wireLen o)
  obtain ⟨s2, out', r, write, encodes, resets, cookie⟩ := TcpLayerDispatch.write_reset_rfc lw
    chosen out sg s_in rep ring.start_lt ring.len_le (TcpEffect.Tcp.chosen_owed_eq mem chosen) reply.below
    read hout hts hseq hack hf ht hlt hrst hrep hports
  refine ⟨_, chosen, (TcpEffect.Tcp.prepare_effect mem s now _ _).mpr (.reset choice isReply read hip),
    size, (TcpLayerTopTimersReset.send_of_owed_fields o _
      ((TcpLayerTopInv.wireLen_le o).trans (by decide)) ip hip).2.2.1, rfl,
    { s2 with reply_last := true, prepared := .Nothing }, out', r, ?_, rfl, encodes, resets, cookie⟩
  rw [TcpEffect.Tcp.layer_emit_not_row out (by simp [isReply]), TcpEffect.Tcp.write_chosen_eq,
    TcpLayerStepClock.step_clock_of_le mem chosen now
      (by rw [TcpLayerStepClock.effNow_val] at clock; exact (Nat.le_max_left _ _).trans clock), bind_ok]
  simp only [uncurry_apply_pair, isReply, write, bind_ok]

include hstart hlen hpos hdef oldest hout hts hseq hack hf ht hlt hrst hrep hports

/-- When it is the replies' turn, the oldest one goes. -/
theorem prepare_emit_reset_rfc (turn : s.reply_last = false) :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake mem s = ok 0#u64 ∧
    goes⟦mem, s, now, out, o, sg, s_in, rep⟧ :=
  ⟨wake_owing hpos hdef, goes_of_chosen lw now out sg s_in rep hout hts hseq hack hf ht hlt hrst hrep hports
    (TcpLayerQueue.choose_len_first ⟨hstart, hlen⟩ hpos turn hdef oldest now) rfl ⟨hstart, hlen⟩
    (.first (s := { s with clock := TcpLayerStepClock.effNow s now, prepared := .Reset })
      (by simp [hdef]) hpos oldest) le_rfl⟩

/-- Whoever's turn it is, what `prepare` chose is the oldest reply, or a segment of a connection that leaves
every owed reply in its place, and then the oldest one goes next, whenever that is. -/
theorem prepare_emit_reset_after_row_rfc
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {answer : Option (fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))}
    {s1 : Tcp M Bf Rn Rw Ow}
    (prepared : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare mem s now =
      ok (answer, s1)) :
    goes⟦mem, s, now, out, o, sg, s_in, rep⟧ ∨
    ∃ hdr at_, answer = some hdr ∧ s1.prepared = .Row at_ ∧
      ∀ (first first' : Slice U8) (s2 : Tcp M Bf Rn Rw Ow),
        Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit mem s1 now first =
          ok (s2, first') →
        s.owed_len.val ≤ s2.owed_len.val ∧
        (∀ nth < s.owed_len.val, owed⟦lw, s2, nth⟧ = owed⟦lw, s, nth⟧) ∧
        Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake mem s2 = ok 0#u64 ∧
        ∀ later : U64, goes⟦mem, s2, later, out, o, sg, s_in, rep⟧ := by
  have run := (TcpEffect.Tcp.prepare_effect mem s now _ _).mp prepared
  obtain ⟨offered, choice⟩ : ∃ offered, Tcp.choose_len mem s now = ok (offered, s1) := by
    cases run <;> exact ⟨_, ‹_›⟩
  obtain ⟨owes, ⟨rfl, isReply, reply⟩ | ⟨at_, len, _, rfl, row, there⟩⟩ :=
    TcpLayerQueue.choose_len_owed rows ⟨hstart, hlen⟩ hpos hdef oldest choice
  · exact .inl (goes_of_chosen lw now out sg s_in rep hout hts hseq hack hf ht hlt hrst hrep hports
      choice isReply owes.places.ring reply owes.clock)
  · obtain ⟨hdr, rfl⟩ : ∃ hdr, answer = some hdr := by cases run <;> simp_all
    refine .inr ⟨hdr, at_, rfl, row, fun first first' s2 emitted => ?_⟩
    obtain ⟨kept, start, length, mask, turn⟩ := TcpLayerQueue.emit_row row emitted
    have places : ∀ nth < s.owed_len.val, owed⟦lw, s2, nth⟧ = owed⟦lw, s, nth⟧ := fun nth below => by
      rw [kept, start]; exact owes.places.places nth below
    have more : s.owed_len.val ≤ s2.owed_len.val := length ▸ owes.places.len
    have next (later : U64) := prepare_emit_reset_rfc lw later out sg s_in rep
      (by rw [kept, start]; exact owes.places.ring.start_lt) (by rw [kept, length]; exact owes.places.ring.len_le)
      (hpos.trans_le more) (mask.trans owes.free) ((places 0 hpos).trans oldest) hout hts hseq hack hf ht hlt
      hrst hrep hports turn
    exact ⟨more, places, (next 0#u64).1, fun later => (next later).2⟩

#print axioms prepare_emit_reset_rfc
#print axioms prepare_emit_reset_after_row_rfc

end TcpLayerCalls
