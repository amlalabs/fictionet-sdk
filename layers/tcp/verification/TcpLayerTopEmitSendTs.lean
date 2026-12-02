import TcpLayerTopEmitSendHeader
import TcpLayerTopHandshakeSynSentDropRow
import TcpLayerTopTimersRowEmit

/-! # Row emit: the timestamp clauses of `SendRules`

The three Timestamps clauses of `TcpProtoSpec.SendRules` for the segment a row emits:
the `<SYN,ACK>` clause, the "agreed and not RST" clause, and the TSval / TSecr clause. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

namespace TcpLayerTopEmitSendTs

variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
  {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
  {seg : Segment}

/-- The agreed-and-not-RST clause: `Snd.TS.OK` (`tsOkNow`) gives a Timestamps option on the
segment. A row in SYN-SENT has no peer SYN (`peerSyn_none_of_synSent`), so `handshakeSeen` is
false there; otherwise `agreed_sync` ties `inc.agreed.tsOk` to `row.agreed.stamps = On`.

Premise `hts_on` comes from `write_wire_facts` (its TS conjunct:
`(!seg.tsValues.isEmpty) = (stampsIsOn c.incarnation.agreed.stamps || ...)`), taken at the
assembly's `output.Conn.write` (`hwr`) and `Encodes` (`hencs`) for the emitted segment. -/
theorem tsValues_ne_nil_of_tsOkNow (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hts_on : row.incarnation.agreed.stamps = conn.Stamps.On → seg.tsValues ≠ []) :
    tsOkNow inc.agreed inc.proto = true → seg.header.flags.rst = false → seg.tsValues ≠ [] := by
  intro htsok _
  by_cases hss : row.state = .SynSent
  · exfalso
    have hpn := TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent hss hrm0
    simp only [tsOkNow, handshakeSeen, hpn, Bool.and_eq_true, Option.isSome_none] at htsok
    exact absurd htsok.1.1.1.1 (by decide)
  · obtain ⟨_, _, _, htsOk, _⟩ := hrm0.agreed_sync hft hss
    have ha : inc.agreed.tsOk = true := by
      simp only [tsOkNow, Bool.and_eq_true] at htsok
      exact htsok.1.1.2
    have hon : row.incarnation.agreed.stamps = conn.Stamps.On := by
      rw [ha] at htsOk
      cases h : row.incarnation.agreed.stamps
      · rw [h] at htsOk; exact absurd htsOk (by decide)
      · rfl
    exact hts_on hon

/-- The `<SYN,ACK>` clause: a `<SYN,ACK>` with Timestamps is answered by the peer's initial SYN
carrying them, or by crossing SYNs with our own initial SYN carrying them.

NOT PROVED in this pass: the passive case needs `syn_ack_ts_offer` (the peer's initial SYN
with Timestamps and `passiveSynOffer`) and the crossing case needs the `AgreedOk` crossing
branch (`TcpProtoSpec.AgreedOk`, the `hag` of the assembly, `inc.proto` form). -/
theorem synAck_ts_clause {v : IpVersion} {r : Nat} (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hag : AgreedOk v r inc.proto inc.agreed)
    (hts_on : row.incarnation.agreed.stamps = conn.Stamps.On → seg.tsValues ≠ []) :
    seg.isSynAck = true → seg.tsValues ≠ [] →
      peerInitialSynHas inc.proto (fun o => !o.tsValues.isEmpty) = true ∨
      (crossingSyns inc.proto = true ∧
        (ourSyns inc.proto).any (fun o => o.isInitialSyn && !o.tsValues.isEmpty) = true) := by
  sorry

/-- The TSval / TSecr clause. Its TSval conjunct needs `tx_tsval` (`tx_tsval_spec`: now plus
`ts_offset`) to equal `cfg.tsValue` for this connection, and its TSecr conjunct needs
`tsState`'s `tsRecent` (`ts_sync`) or the `none` branch (`synAck` with crossing SYNs).

NOT PROVED in this pass. Premise `hwire` is the per-option conjunct of `write_wire_facts`. -/
theorem tsval_tsecr_clause (rb : Usize) (key : Std.Array U8 32#usize) (x : Tx)
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hwire : ∀ q ∈ x.seg.tsValues,
      (∃ tv, conn.Conn.tx_tsval bR bM eR eM row = ok tv ∧ q.1 = UInt32.ofNat tv.val) ∧
      q.2 = (if x.seg.header.flags.syn && !x.seg.header.flags.ack then 0
             else UInt32.ofNat row.incarnation.ts_recent.val)) :
    ∀ q ∈ x.seg.tsValues,
      (q.1 = (tcpLocalConfigOf rb key).tsValue (TcpLayerTopTimersRowEmit.rowNet row.ends.network) x.seg.header.srcPort
          x.seg.header.dstPort x.t ∨
        (x.seg.header.flags.rst = true ∧ (ended inc.proto = true ∨ awaitingRstClose inc.proto = true ∨
          tsOkNow inc.agreed inc.proto = false) ∧ q.1 = 0)) ∧
      (x.seg.header.flags.ack = true →
        (match tsState inc.agreed inc.proto with
         | some c => q.2 = c.st.tsRecent
         | none => x.seg.isSynAck = true ∧ crossingSyns inc.proto = true) ∨
        (x.seg.header.flags.rst = true ∧ q.2 ∈ lastRxTsVals inc.proto)) := by
  sorry

end TcpLayerTopEmitSendTs
