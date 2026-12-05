import MptcpProofs.Lemmas.Read
import MptcpProofs.Lemmas.Encode

/-! # The MPTCP option codec against RFC 8684

`decode_rfc`: `MptcpOption::parser()` fed any octets one at a time (the
`Bytewise` byte, as `pull` feeds it) and then read (`Source::next`) holds
exactly what `MptcpSpec.decode` (`rfc/mptcp`, RFC 8684 §3 and RFC 6824
§3.1) says of the octets it was fed:

* a value `v` when, and only when, the first Length octets are an MPTCP
  option, and they are the only prefix that is: on every segment the spec
  decodes them exactly when the segment is one the form belongs to (MP_CAPABLE
  and MP_JOIN tie their forms to SYN and ACK, §3.1 and §3.2, which the codec
  does not see), and to the spec's value of `v`;
* an error, or nothing yet, when no prefix of the octets decodes on any
  segment.

The statement names only the translation, the RFC spec and Lean's core: the
map from translated values to the spec's is written out in it.

`encode_rfc`: `MptcpOption::emitter` given any value, then `emit` into room
for forty octets:

* writes the whole option and says it is done; there is a segment the
  value's form belongs to whose flags keep the spec's segment rules, so
  every option it writes is an RFC encoding on some segment; and on every
  segment the value's form belongs to and whose flags keep the spec's segment rules
  (`senderSegmentOk`, which the caller chooses), the octets are what
  `MptcpSpec.Encodes` lets a sender emit for the spec's value of it: the
  spec decodes them to that value, and they keep the reserved-zero bits and
  the sender value rules; the value meets the spec's sender form
  (`SenderForm`: address lengths, identifier counts, the E flag and the
  HMAC);
* or refuses, and then the value has no such encoding on any segment, or
  names octets outside the caller's, or carries an MP_CAPABLE version or C
  bit the spec's value cannot hold (a version above 1; C in version 0). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_mptcp

namespace MptcpOptionRfc

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
-- The notations below write out the map from translated values to the
-- spec's; their bodies bind pattern variables the precheck cannot see.
set_option quotPrecheck false

/-- Translated octets as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

theorem decode_rfc (m : List U8) :
    (do let p ← mptcp.MptcpOption.parser; m.foldlM mptcp.Parser.Insts.Fictionet_codecParseBytewise.byte p)
      ⦃ s => mptcp.Parser.Insts.Fictionet_codecMachineSourceResultFedMptcpOptionError.next s ⦃ r _ =>
        match r with
        | some (.Ok (.Last v)) =>
          ∀ (ctx : MptcpSpec.SegFlags) (k : Nat) (o : MptcpSpec.MptcpOption), k ≤ m.length →
            (MptcpSpec.decode ctx (wire (m.take k)) = .ok o ↔
              (k = (m[1]!).val ∧
               (match v with
                | .Capable c =>
                  match c.keys with
                  | .Absent => c.version.val ≠ 0 ∧ ctx.syn = true ∧ ctx.ack = false
                  | .Sender _ =>
                    if c.version.val = 0 then ctx.syn = true else ctx.syn = true ∧ ctx.ack = true
                  | .Both _ _ => ctx.syn = false ∧ ctx.ack = true
                  | .Data _ _ _ _ => c.version.val ≠ 0 ∧ ctx.syn = false ∧ ctx.ack = true
                | .Join (.Syn ..) => ctx.syn = true ∧ ctx.ack = false
                | .Join (.SynAck ..) => ctx.syn = true ∧ ctx.ack = true
                | .Join (.Ack _) => ctx.syn = false ∧ ctx.ack = true
                | _ => True) ∧
               o = (match v with
                | .Capable c => .capable
                  (if c.version.val = 0 then
                    match c.keys with
                    | .Sender key =>
                      if ctx.ack then
                        .synAckV0 ⟨c.checksum_required, c.algorithms.val⟩ (UInt64.ofNat key.val)
                      else .synV0 ⟨c.checksum_required, c.algorithms.val⟩ (UInt64.ofNat key.val)
                    | .Both key rkey =>
                      .ackV0 ⟨c.checksum_required, c.algorithms.val⟩ (UInt64.ofNat key.val)
                        (UInt64.ofNat rkey.val)
                    | _ => .synV1 0 ⟨c.checksum_required, c.no_new_subflows, c.algorithms.val⟩
                  else
                    match c.keys with
                    | .Absent => .synV1 c.version.val
                        ⟨c.checksum_required, c.no_new_subflows, c.algorithms.val⟩
                    | .Sender key => .synAckV1 ⟨c.checksum_required, c.no_new_subflows, c.algorithms.val⟩
                        (UInt64.ofNat key.val)
                    | .Both key rkey => .ackV1 ⟨c.checksum_required, c.no_new_subflows, c.algorithms.val⟩
                        (UInt64.ofNat key.val) (UInt64.ofNat rkey.val)
                    | .Data key rkey n cs =>
                      .ackDataV1 ⟨c.checksum_required, c.no_new_subflows, c.algorithms.val⟩
                        (UInt64.ofNat key.val) (UInt64.ofNat rkey.val) (UInt16.ofNat n.val)
                        (cs.map (fun x => UInt16.ofNat x.val)))
                | .Join (.Syn b id tok rnd) =>
                  .joinSyn b (UInt8.ofBitVec id.bv) (UInt32.ofNat tok.val) (UInt32.ofNat rnd.val)
                | .Join (.SynAck b id h rnd) =>
                  .joinSynAck b (UInt8.ofBitVec id.bv) (MptcpSpec.u64 (wire h.val)) (UInt32.ofNat rnd.val)
                | .Join (.Ack h) => .joinAck (wire h.val)
                | .Dss d => .dss
                    ⟨d.data_ack.map (fun q => match q with
                      | .Short x => .short (UInt32.ofNat x.val)
                      | .Long x => .long (UInt64.ofNat x.val)),
                     d.mapping.map (fun mp =>
                      ⟨match mp.data_sequence_number with
                       | .Short x => .short (UInt32.ofNat x.val)
                       | .Long x => .long (UInt64.ofNat x.val),
                       UInt32.ofNat mp.subflow_sequence_number.val,
                       UInt16.ofNat mp.data_level_length.val, mp.checksum.map (fun c => UInt16.ofNat c.val)⟩),
                     d.data_fin⟩
                | .AddAddr a => .addAddr
                    (MptcpSpec.AddAddr.mk a.hmac.isNone (UInt8.ofBitVec a.address_id.bv)
                      (match a.address with
                       | .V4 o => .v4 (wire o.val)
                       | .V6 o => .v6 (wire o.val))
                      (a.port.map (fun p => UInt16.ofNat p.val))
                      (a.hmac.map (fun h => MptcpSpec.u64 (wire h.val))))
                | .RemoveAddr sp => .removeAddr (((wire (m.take k)).take sp.«end».val).drop sp.start.val)
                | .Prio b => .prio b
                | .Fail n => .fail (UInt64.ofNat n.val)
                | .FastClose key => .fastClose (UInt64.ofNat key.val)
                | .TcpRst t rc => .tcpRst t (MptcpSpec.TcpRstReason.ofCode (UInt8.ofBitVec rc.bv))
                | .Experimental lo sp =>
                  .experimental lo.val (((wire (m.take k)).take sp.«end».val).drop sp.start.val))))
        | some (.Ok (.More _)) => False
        | some (.Err _) => ∀ ctx k o, MptcpSpec.decode ctx (wire (m.take k)) ≠ .ok o
        | none => ∀ ctx k o, MptcpSpec.decode ctx (wire (m.take k)) ≠ .ok o ⦄ ⦄ := by
  obtain ⟨s0, h0, hp0⟩ := MptcpOptionRead.pre_parser
  obtain ⟨s', hf, ho⟩ := MptcpOptionRead.run m [] s0 hp0
  rw [h0]
  simp only [bind_ok]
  rw [hf, WP.spec_ok]
  rw [MptcpProofs.Effect.parser_next_effect s', WP.spec_ok, WP.uncurry'_pair]
  simp only [MptcpOptionRead.Outcome, List.nil_append] at ho
  revert ho
  rcases s'.out with _ | ⟨_ | e⟩
  · exact id
  · rename_i f
    rcases f with _ | v
    · exact id
    · exact id
  · exact id

/-- The spec's value of an option the emitter takes, on a segment with flags
`ctx`; `o` is the caller's octets, which the spans name. -/
local notation "spec_value" ctx:max o:max v:max => (match v with
  | mptcp.MptcpOption.Capable c => MptcpSpec.MptcpOption.capable
    (if c.version.val = 0 then
      match c.keys with
      | .Sender k =>
        if MptcpSpec.SegFlags.ack ctx then
          .synAckV0 ⟨c.checksum_required, c.algorithms.val⟩ (UInt64.ofNat k.val)
        else .synV0 ⟨c.checksum_required, c.algorithms.val⟩ (UInt64.ofNat k.val)
      | .Both k r => .ackV0 ⟨c.checksum_required, c.algorithms.val⟩ (UInt64.ofNat k.val) (UInt64.ofNat r.val)
      | _ => .synV1 0 ⟨c.checksum_required, c.no_new_subflows, c.algorithms.val⟩
    else
      match c.keys with
      | .Absent => .synV1 c.version.val ⟨c.checksum_required, c.no_new_subflows, c.algorithms.val⟩
      | .Sender k => .synAckV1 ⟨c.checksum_required, c.no_new_subflows, c.algorithms.val⟩ (UInt64.ofNat k.val)
      | .Both k r => .ackV1 ⟨c.checksum_required, c.no_new_subflows, c.algorithms.val⟩
          (UInt64.ofNat k.val) (UInt64.ofNat r.val)
      | .Data k r n cs => .ackDataV1 ⟨c.checksum_required, c.no_new_subflows, c.algorithms.val⟩
          (UInt64.ofNat k.val) (UInt64.ofNat r.val) (UInt16.ofNat n.val) (cs.map (fun x => UInt16.ofNat x.val)))
  | .Join (.Syn b id tok rnd) =>
    .joinSyn b (UInt8.ofBitVec id.bv) (UInt32.ofNat tok.val) (UInt32.ofNat rnd.val)
  | .Join (.SynAck b id h rnd) =>
    .joinSynAck b (UInt8.ofBitVec id.bv) (MptcpSpec.u64 (wire h.val)) (UInt32.ofNat rnd.val)
  | .Join (.Ack h) => .joinAck (wire h.val)
  | .Dss d => .dss
      ⟨d.data_ack.map (fun q => match q with
        | .Short x => .short (UInt32.ofNat x.val)
        | .Long x => .long (UInt64.ofNat x.val)),
       d.mapping.map (fun mp =>
        ⟨match mp.data_sequence_number with
         | .Short x => .short (UInt32.ofNat x.val)
         | .Long x => .long (UInt64.ofNat x.val),
         UInt32.ofNat mp.subflow_sequence_number.val,
         UInt16.ofNat mp.data_level_length.val, mp.checksum.map (fun c => UInt16.ofNat c.val)⟩),
       d.data_fin⟩
  | .AddAddr a => .addAddr
      { echo := a.hmac.isNone,
        addrId := UInt8.ofBitVec a.address_id.bv,
        addr := (match a.address with
          | .V4 x => .v4 (wire x.val)
          | .V6 x => .v6 (wire x.val)),
        port := a.port.map (fun p => UInt16.ofNat p.val),
        truncHmac := a.hmac.map (fun h => MptcpSpec.u64 (wire h.val)) }
  | .RemoveAddr sp => .removeAddr (((wire o).take sp.«end».val).drop sp.start.val)
  | .Prio b => .prio b
  | .Fail n => .fail (UInt64.ofNat n.val)
  | .FastClose k => .fastClose (UInt64.ofNat k.val)
  | .TcpRst t rc => .tcpRst t (MptcpSpec.TcpRstReason.ofCode (UInt8.ofBitVec rc.bv))
  | .Experimental lo sp => .experimental lo.val (((wire o).take sp.«end».val).drop sp.start.val)
  : MptcpSpec.MptcpOption)

/-- The segments the form of an option the emitter takes belongs to (RFC
8684 §3.1, §3.2). -/
local notation "fits" ctx:max v:max => (match v with
  | mptcp.MptcpOption.Capable c =>
    match c.keys with
    | .Absent => c.version.val ≠ 0 ∧ MptcpSpec.SegFlags.syn ctx = true ∧ MptcpSpec.SegFlags.ack ctx = false
    | .Sender _ =>
      if c.version.val = 0 then MptcpSpec.SegFlags.syn ctx = true
      else MptcpSpec.SegFlags.syn ctx = true ∧ MptcpSpec.SegFlags.ack ctx = true
    | .Both _ _ => MptcpSpec.SegFlags.syn ctx = false ∧ MptcpSpec.SegFlags.ack ctx = true
    | .Data _ _ _ _ =>
      c.version.val ≠ 0 ∧ MptcpSpec.SegFlags.syn ctx = false ∧ MptcpSpec.SegFlags.ack ctx = true
  | .Join (.Syn ..) => MptcpSpec.SegFlags.syn ctx = true ∧ MptcpSpec.SegFlags.ack ctx = false
  | .Join (.SynAck ..) => MptcpSpec.SegFlags.syn ctx = true ∧ MptcpSpec.SegFlags.ack ctx = true
  | .Join (.Ack _) => MptcpSpec.SegFlags.syn ctx = false ∧ MptcpSpec.SegFlags.ack ctx = true
  | _ => True : Prop)

/-- `valid_rfc`: what the parser holds against `MptcpSpec.Valid`, the octet
strings that are MPTCP options on a segment: once it holds a value, a
prefix of the octets is valid exactly when it is the first Length octets
and the segment is one the value's form belongs to; when it holds an error
or nothing, no prefix is valid on any segment. -/
theorem valid_rfc (m : List U8) :
    (do let p ← mptcp.MptcpOption.parser; m.foldlM mptcp.Parser.Insts.Fictionet_codecParseBytewise.byte p)
      ⦃ s => mptcp.Parser.Insts.Fictionet_codecMachineSourceResultFedMptcpOptionError.next s ⦃ r _ =>
        match r with
        | some (.Ok (.Last v)) =>
          ∀ (ctx : MptcpSpec.SegFlags) (k : Nat), k ≤ m.length →
            (MptcpSpec.Valid ctx (wire (m.take k)) ↔ k = (m[1]!).val ∧ (fits ctx v))
        | some (.Ok (.More _)) => False
        | some (.Err _) => ∀ ctx k, ¬ MptcpSpec.Valid ctx (wire (m.take k))
        | none => ∀ ctx k, ¬ MptcpSpec.Valid ctx (wire (m.take k)) ⦄ ⦄ := by
  obtain ⟨s0, h0, hp0⟩ := MptcpOptionRead.pre_parser
  obtain ⟨s', hf, ho⟩ := MptcpOptionRead.run m [] s0 hp0
  rw [h0]
  simp only [bind_ok]
  rw [hf, WP.spec_ok]
  rw [MptcpProofs.Effect.parser_next_effect s', WP.spec_ok, WP.uncurry'_pair]
  simp only [MptcpOptionRead.Outcome, List.nil_append] at ho
  revert ho
  rcases s'.out with _ | (f | e)
  · intro ho ctx k ⟨o, h⟩
    exact ho ctx k o h
  · rcases f with f | v
    · exact id
    · intro ho ctx k hk
      exact ⟨fun ⟨o, h⟩ => ⟨((ho ctx k o hk).mp h).1, ((ho ctx k o hk).mp h).2.1⟩,
        fun ⟨h1, h2⟩ => ⟨_, (ho ctx k _ hk).mpr ⟨h1, h2, rfl⟩⟩⟩
  · intro ho ctx k ⟨o, h⟩
    exact ho ctx k o h

theorem encode_rfc (v : mptcp.MptcpOption) (bytes out : Slice U8) (hout : 40 ≤ out.length) :
    mptcp.MptcpOption.emitter v bytes ⦃ r => match r with
    | .Ok e =>
      ∃ n e' out', mptcp.Encoder.Insts.Fictionet_codecEmitEmit.emit e out = ok ((n, true), e', out') ∧
        n.val ≤ 40 ∧
        (∃ (ctx : MptcpSpec.SegFlags), (fits ctx v) ∧
          MptcpSpec.senderSegmentOk ctx (spec_value ctx bytes.val v)) ∧
        ∀ (ctx : MptcpSpec.SegFlags), (fits ctx v) →
          MptcpSpec.senderSegmentOk ctx (spec_value ctx bytes.val v) →
          MptcpSpec.Encodes ctx (spec_value ctx bytes.val v) (wire (out'.val.take n.val)) ∧
          MptcpSpec.SenderForm ctx (spec_value ctx bytes.val v)
    | .Err _ =>
      (match v with
       | .RemoveAddr sp => ¬ (sp.start.val ≤ sp.«end».val ∧ sp.«end».val ≤ bytes.length)
       | .Experimental _ sp => ¬ (sp.start.val ≤ sp.«end».val ∧ sp.«end».val ≤ bytes.length)
       | .Capable c => 1 < c.version.val ∨ (c.version.val = 0 ∧ c.no_new_subflows = true)
       | _ => False) ∨
      ∀ (ctx : MptcpSpec.SegFlags), ¬ (MptcpSpec.SenderForm ctx (spec_value ctx bytes.val v) ∧
        MptcpSpec.senderValueOk (spec_value ctx bytes.val v)) ⦄ := by
  rcases MptcpOptionEncode.emits v bytes with ⟨l, hrun, hlen, henc⟩ | ⟨err, hrun, href⟩
  · rw [hrun, WP.spec_ok]
    obtain ⟨em⟩ := MptcpProofs.Effect.emit_enc_effect l out hlen hout
    exists em.n, em.enc', em.out'
    refine ⟨em.call, by have := em.lenEq; omega, MptcpOptionEncode.writes_segment ⟨l, hrun, hlen, henc⟩, ?_⟩
    intro ctx hfit hseg
    rw [em.lenEq, em.takeEq]
    have h := henc ctx hfit hseg
    exact ⟨h, MptcpSpec.decode_senderForm ctx _ _ h.1⟩
  · rw [hrun, WP.spec_ok]
    rcases href with h | h
    · left
      rcases v <;> simp_all [MptcpProofs.Effect.SpanIn, Slice.length]
    · right
      exact h

end MptcpOptionRfc

namespace MptcpOptionEmit

theorem emit_enc (l : List U8) (out : Slice U8) (h40 : l.length ≤ 40) (hout : 40 ≤ out.length) :
    ∃ n e out', mptcp.Encoder.Insts.Fictionet_codecEmitEmit.emit (MptcpProofs.Effect.enc l) out =
        ok ((n, true), e, out') ∧
      n.val = l.length ∧ out'.val.take l.length = l := by
  obtain ⟨em⟩ := MptcpProofs.Effect.emit_enc_effect l out h40 hout
  refine ⟨em.n, em.enc', em.out', ?_⟩
  exact ⟨em.call, em.lenEq, em.takeEq⟩

end MptcpOptionEmit
