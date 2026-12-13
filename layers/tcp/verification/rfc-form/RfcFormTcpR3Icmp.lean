import RfcFormTcpR3FourTuple

/-! # Witnesses: ICMP demultiplexing (RFC 9293 3.9.2.2 MUST-54) -/

namespace TcpProtoSpec
namespace R3Witnesses

open Lookup
open HostForm

/-! ## RFC 9293 §3.9.2.2 MUST-54 ICMP demultiplexing in `HostForm.EvOk` -/

private def mkIcmpError4 (proto : Nat) (srcIp dstIp : BitVec 32)
    (srcPort dstPort : UInt16) (seq : UInt32) : IcmpError Unit :=
  { ipv6 := false
    messageLength := 8
    type := 3
    code := 1
    rest := [0, 0, 0, 0]
    protocol := proto
    quotedSource := .v4 srcIp
    quotedDestination := .v4 dstIp
    quotedTotalLength := 40
    quotedHeaderLength := 20
    quoted := beBytes 2 srcPort.toNat ++ beBytes 2 dstPort.toNat ++ beBytes 4 seq.toNat
    message := () }

private def icmpForP1 : IcmpError Unit :=
  mkIcmpError4 6 0x0A000001 0x0A000002 12345 80 1000

private def icmpForP2 : IcmpError Unit :=
  mkIcmpError4 6 0x0A000001 0x0A000002 12346 80 1000

private def icmpWrongIp : IcmpError Unit :=
  mkIcmpError4 6 0x0A000002 0x0A000001 12345 80 1000

private def icmpWrongProto : IcmpError Unit :=
  mkIcmpError4 17 0x0A000001 0x0A000002 12345 80 1000

theorem truncated_tcp_icmp_quote_has_no_pair (n : Nat) (h : n < 8) :
    icmpQuotedPair { icmpForP1 with quoted := icmpForP1.quoted.take n } = none := by
  simp [icmpQuotedPair, Nat.not_le_of_lt h]

theorem family_inconsistent_tcp_icmp_quote_has_no_pair :
    icmpQuotedPair
      { icmpForP1 with quotedSource := .v6 1, quotedDestination := .v6 2 } = none := by
  decide +kernel

theorem incomplete_icmp_control_has_no_pair :
    icmpQuotedPair
      { icmpForP1 with messageLength := 1 } = none := by
  decide +kernel

theorem complete_ipv6_tcp_icmp_quote_has_pair :
    let e := { icmpForP1 with
      ipv6 := true
      quotedSource := .v6 1
      quotedDestination := .v6 2 }
    icmpQuotedPair e = some ⟨⟨.v6 1, 12345⟩, ⟨.v6 2, 80⟩⟩ := by
  decide +kernel

/-- `M6` positive witness (MUST-54): an IPv4 ICMP error quoting `p1`'s IP addresses
and TCP ports (`protocol = 6`) delivered to live TCB `p1` (record `1`) satisfies
`HostForm.EvOk`. -/
theorem m6_pos_icmp_demux_evOk {mmsS : TcpProtoSpec.IpVersion → Nat} :
    icmpQuotedPair icmpForP1 = some p1 ∧
    EvOk mmsS r3c9PosCs (r3c9PosLog.take 2)
      (.conn 1 ⟨some p1, none, .entry (.icmp 5 icmpForP1)⟩) := by
  have hq : icmpQuotedPair icmpForP1 = some p1 := by decide +kernel
  refine ⟨hq, p1, rfl, hq, ?_, fun _ h => (Option.some.inj h).symm⟩
  exact r3c9Pos_recordAt_1_after_2

private def hardIcmpForP1 : IcmpError Unit :=
  mkIcmpError4 6 0x0A000001 0x0A000002 12345 80 syn1Tx.seg.header.seq |>
    fun e => { e with code := 3 }

private def hardIcmpTag : Tagged Unit := ⟨some p1, none, .entry (.icmp 5 hardIcmpForP1)⟩

private def hardIcmpActiveClose : HostEv Unit :=
  .conn 1 ⟨some p1, none, .entry (.wire (.closed 5 (.hardIcmp false)))⟩

theorem active_opening_hard_icmp_closes_without_reset {mmsS : TcpProtoSpec.IpVersion → Nat} :
    let c : Inc Unit := ⟨⟨.fresh, exWireAgreed, [],
      [(evOpenActive p1 1).ev, evSyn1.ev, hardIcmpTag.ev]⟩, p1⟩
    EvOk mmsS (fun n => if n = 1 then [c] else []) ((r3c9PosLog.take 2) ++ [.conn 1 hardIcmpTag])
      hardIcmpActiveClose ∧
    nextStart { c.toConn with own := c.own ++ [.entry (.wire (.closed 5 (.hardIcmp false)))] } =
      .fresh := by
  dsimp only
  constructor
  · refine ⟨hardIcmpTag, hardIcmpForP1, _, _, rfl, rfl, rfl, rfl, ?_,
      ?_, Or.inr (by decide), ?_, ?_, ?_⟩
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · change CloseOk exWireAgreed [.sent syn1Tx] 5 (.hardIcmp false)
      exact Or.inl (phase_sent_syn _ _ (by decide +kernel))
  · rfl

theorem opening_hard_icmp_close_rejects_missing_error {mmsS : TcpProtoSpec.IpVersion → Nat} (cs : Nat → List (Inc Unit)) :
    ¬ EvOk mmsS cs (r3c9PosLog.take 2) hardIcmpActiveClose := by
  rintro ⟨tag, e, _, _, previous, event, _⟩
  have syn : (subLog 1 (r3c9PosLog.take 2)).getLast? = some evSyn1 := rfl
  have same := Option.some.inj (syn.symm.trans previous)
  rw [← same] at event
  cases event

theorem hard_icmp_close_rejects_established {a : Agreed} {p : List Event} {t : Nat}
    {passive : Bool} (state : phase a p = .synchronized) :
    ¬ CloseOk a p t (.hardIcmp passive) := by
  simp [CloseOk, state]

/-- `M6` negative witness (1): an ICMP error quoting `p2`'s ports delivered to
record `1` (which holds TCB `p1`) violates `HostForm.EvOk` — BOTH with
`x.pair = some p1` AND with `x.pair = none`. -/
theorem m6_neg_icmp_wrong_ports_violates_evOk {mmsS : TcpProtoSpec.IpVersion → Nat} :
    ¬ EvOk mmsS r3c9PosCs (r3c9PosLog.take 2)
        (.conn 1 ⟨some p1, none, .entry (.icmp 5 icmpForP2)⟩) ∧
    ¬ EvOk mmsS r3c9PosCs (r3c9PosLog.take 2)
        (.conn 1 ⟨none, none, .entry (.icmp 5 icmpForP2)⟩) := by
  have hq : icmpQuotedPair icmpForP2 = some p2 := by decide +kernel
  constructor
  · rintro ⟨p, -, hp, hholds, -⟩
    rw [hq, Option.some.injEq] at hp
    subst hp
    have h1 := r3c9Pos_recordAt_1_after_2
    simp only [Holds, h1, List.cons.injEq, and_true] at hholds
    exact p1_ne_p2 hholds
  · rintro ⟨p, -, hp, hholds, -⟩
    rw [hq, Option.some.injEq] at hp
    subst hp
    have h1 := r3c9Pos_recordAt_1_after_2
    simp only [Holds, h1, List.cons.injEq, and_true] at hholds
    exact p1_ne_p2 hholds

/-- `M6` negative witness (2): an ICMP error quoting mismatched IP addresses
(`addr2 → addr1` instead of `addr1 → addr2`) delivered to record `1` violates
`HostForm.EvOk`. -/
theorem m6_neg_icmp_wrong_ip_violates_evOk {mmsS : TcpProtoSpec.IpVersion → Nat} :
    ¬ EvOk mmsS r3c9PosCs (r3c9PosLog.take 2)
        (.conn 1 ⟨some p1, none, .entry (.icmp 5 icmpWrongIp)⟩) := by
  have hq : icmpQuotedPair icmpWrongIp = some ⟨⟨addr2, 12345⟩, ⟨addr1, 80⟩⟩ := by decide +kernel
  rintro ⟨p, -, hp, hholds, -⟩
  rw [hq, Option.some.injEq] at hp
  subst hp
  have h1 := r3c9Pos_recordAt_1_after_2
  simp only [Holds, h1, List.cons.injEq, and_true] at hholds
  have hne : p1 ≠ ⟨⟨addr2, 12345⟩, ⟨addr1, 80⟩⟩ := by decide
  exact hne hholds

/-- `M6` negative witness (3): an ICMP error quoting non-TCP protocol (`17`, UDP)
delivered to record `1` violates `HostForm.EvOk`. -/
theorem m6_neg_icmp_wrong_proto_violates_evOk {mmsS : TcpProtoSpec.IpVersion → Nat} :
    ¬ EvOk mmsS r3c9PosCs (r3c9PosLog.take 2)
        (.conn 1 ⟨some p1, none, .entry (.icmp 5 icmpWrongProto)⟩) := by
  rintro ⟨_, hproto, -, -, -⟩
  exact absurd hproto (by decide)

/-- `M6` negative witness (4): an ICMP error delivered to a record holding no live
TCB violates `HostForm.EvOk`. -/
theorem m6_neg_icmp_no_live_tcb_violates_evOk {mmsS : TcpProtoSpec.IpVersion → Nat} :
    ¬ EvOk mmsS (fun _ => ([] : List (Inc Unit))) []
        (.conn 1 ⟨some p1, none, .entry (.icmp 5 icmpForP1)⟩) := by
  rintro ⟨_, -, -, hholds, -⟩
  simp [Holds, recordAt, stateOf, current] at hholds

end R3Witnesses
end TcpProtoSpec
