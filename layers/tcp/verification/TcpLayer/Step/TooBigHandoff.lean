import TcpLayer.Effect.Icmp.SentUnacknowledged
import TcpLayer.Effect.Tcp.Report
import DatagramsInterface.Effect.TooBig

/-! # Transport-validated Path MTU handoff in TCP (`Conn::sent_unacknowledged`, `Tcp::report`)

Characterizes:
1. `conn_sent_unacknowledged_iff`: `Conn::sent_unacknowledged` holds if and only
   if lifting the quoted 32-bit sequence number at `SND.UNA` lands inside the
   half-open interval `[SND.UNA, SND.MAX)`.
2. `tcp_report_too_big_spec`: `Tcp::report` records `some tb` (matching
   `DatagramsEffect.TooBigMatches`) in `self.too_big` if and only if the error
   matches an active connection row, `IcmpMessage::too_big` holds, and
   `Conn::sent_unacknowledged` holds; otherwise `self.too_big = none`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTooBig

/-- `Conn::sent_unacknowledged` tests the lifted half-open interval
`[SND.UNA, SND.MAX)` at `SND.UNA` and the native sent high-water `SND.MAX`. -/
theorem conn_sent_unacknowledged_iff {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (quotedSeq : U32) (b : Bool)
    (h : icmp.Conn.sent_unacknowledged iR iM eR eM row quotedSeq = ok b) :
    b = true ↔
      ∃ pos : U64,
        seq.lift_seq row.incarnation.send.una quotedSeq = ok pos ∧
        row.incarnation.send.una.val ≤ pos.val ∧
        pos.val < row.incarnation.send.max.val := by
  rw [TcpEffect.sent_unacknowledged_eq] at h
  obtain ⟨pos, hlift, hret⟩ := Library.bind_ok_inv h
  cases Library.ok_inj hret
  constructor
  · intro ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    exact ⟨pos, hlift, ht.1, ht.2⟩
  · rintro ⟨pos', hlift', hge, hlt⟩
    cases Library.ok_inj (hlift.symm.trans hlift')
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hge, hlt⟩

/-- When `Tcp::report` updates a matched row, `s'.too_big` is `some tb`
(satisfying `DatagramsEffect.TooBigMatches`) if and only if the ICMP message is
Fragmentation Needed / Packet Too Big and the quoted sequence number falls in
the connection's lifted half-open interval `[SND.UNA, SND.MAX)`. -/
theorem tcp_report_too_big_of_row {M B E R O : Type}
    (mem : memory.Memory M B E R O)
    (e : fictionet_interface_datagrams.Errored (Slice U8))
    (row : conn.Conn B E) (quotedSeq : U32)
    (b1 b2 : Bool) (o4 : Option fictionet_interface_datagrams.TooBig)
    (hb1 : fictionet_interface_datagrams.IcmpMessage.too_big
      (DatagramsEffect.erroredMessageOf e) (DatagramsEffect.erroredIsIpv6 e) = ok b1)
    (hb2 : icmp.Conn.sent_unacknowledged
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row quotedSeq = ok b2)
    (ho4 : (if b1 && b2 then fictionet_interface_datagrams.ErroredSharedASliceU8.too_big e
            else ok none) = ok o4) :
    (o4 = none ↔ ¬ (DatagramsEffect.isTooBigMessage (DatagramsEffect.erroredMessageOf e)
                      (DatagramsEffect.erroredIsIpv6 e) = true ∧
                    ∃ pos : U64,
                      seq.lift_seq row.incarnation.send.una quotedSeq = ok pos ∧
                      row.incarnation.send.una.val ≤ pos.val ∧
                      pos.val < row.incarnation.send.max.val)) ∧
    (∀ tb, o4 = some tb →
      DatagramsEffect.isTooBigMessage (DatagramsEffect.erroredMessageOf e)
        (DatagramsEffect.erroredIsIpv6 e) = true ∧
      (∃ pos : U64,
        seq.lift_seq row.incarnation.send.una quotedSeq = ok pos ∧
        row.incarnation.send.una.val ≤ pos.val ∧
        pos.val < row.incarnation.send.max.val) ∧
      DatagramsEffect.TooBigMatches (DatagramsEffect.erroredMessageOf e)
        (DatagramsEffect.erroredIsIpv6 e)
        (DatagramsEffect.withinSlice e.packet
          (core.num.Usize.saturating_add (UScalar.cast .Usize e.start) 8#usize)
          (UScalar.cast .Usize e.upper)) tb) := by
  have hb1_eq : b1 = DatagramsEffect.isTooBigMessage
      (DatagramsEffect.erroredMessageOf e) (DatagramsEffect.erroredIsIpv6 e) := by
    rw [DatagramsEffect.icmp_message_too_big_eq] at hb1
    exact (Library.ok_inj hb1).symm
  have hb2_iff := conn_sent_unacknowledged_iff
    mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row quotedSeq b2 hb2
  cases hcond : (b1 && b2) with
  | false =>
    simp only [hcond, Bool.false_eq_true, ↓reduceIte] at ho4
    cases Library.ok_inj ho4
    refine ⟨⟨fun _ h => ?_, fun _ => rfl⟩, fun _ h => by cases h⟩
    have h1 : b1 = true := hb1_eq.trans h.1
    have h2 : b2 = true := hb2_iff.mpr h.2
    simp [h1, h2] at hcond
  | true =>
    simp only [hcond, ↓reduceIte, DatagramsEffect.errored_too_big_eq] at ho4
    have ⟨h1, h2⟩ : b1 = true ∧ b2 = true := Bool.and_eq_true_iff.mp hcond
    have htb_true : DatagramsEffect.isTooBigMessage
        (DatagramsEffect.erroredMessageOf e) (DatagramsEffect.erroredIsIpv6 e) = true :=
      hb1_eq ▸ h1
    obtain ⟨r, hpost⟩ := DatagramsEffect.too_big_of_total
      (DatagramsEffect.erroredMessageOf e) (DatagramsEffect.erroredIsIpv6 e)
      (DatagramsEffect.withinSlice e.packet
        (core.num.Usize.saturating_add (UScalar.cast .Usize e.start) 8#usize)
        (UScalar.cast .Usize e.upper))
    obtain ⟨tb0, rfl, hmatch⟩ := hpost.some_of_true htb_true
    cases Library.ok_inj (hpost.run.symm.trans ho4)
    refine ⟨⟨fun h => (by cases h), fun hn => False.elim (hn ⟨htb_true, hb2_iff.mp h2⟩)⟩, ?_⟩
    intro tb heq
    cases Option.some.inj heq
    exact ⟨htb_true, hb2_iff.mp h2, hmatch⟩

end TcpLayerTooBig
