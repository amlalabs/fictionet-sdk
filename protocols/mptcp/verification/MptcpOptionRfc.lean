import MptcpOptionRead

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
map from translated values to the spec's is written out in it. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_mptcp

namespace MptcpOptionRfc

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- Translated octets as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

theorem decode_rfc (m : List U8) :
    (do let p ← mptcp.MptcpOption.parser; m.foldlM mptcp.Parser.Insts.Fictionet_codecParseBytewise.byte p)
      ⦃ s => mptcp.Parser.Insts.Fictionet_coreSourceResultFedMptcpOptionError.next s ⦃ r _ =>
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
                    ⟨a.hmac.isNone, UInt8.ofBitVec a.address_id.bv,
                     (match a.address with
                      | .V4 o => .v4 (wire o.val)
                      | .V6 o => .v6 (wire o.val)),
                     a.port.map (fun p => UInt16.ofNat p.val),
                     a.hmac.map (fun h => MptcpSpec.u64 (wire h.val))⟩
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
  rw [show mptcp.Parser.Insts.Fictionet_coreSourceResultFedMptcpOptionError.next s' =
      ok (s'.out, { s' with out := none }) from rfl, WP.spec_ok, WP.uncurry'_pair]
  simp only [MptcpOptionRead.Outcome, List.nil_append] at ho
  revert ho
  rcases s'.out with _ | ⟨_ | e⟩
  · exact id
  · rename_i f
    rcases f with _ | v
    · exact id
    · exact id
  · exact id

end MptcpOptionRfc
