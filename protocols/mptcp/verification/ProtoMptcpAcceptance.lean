import RfcAcceptance
import MptcpProofs.Top.Rfc

/-! # RFC acceptance: the MPTCP option codec

The top theorems of `protocols/mptcp` (`MptcpOptionRfc`), each checked
against the MPTCP wire spec (`rfc/mptcp`, `MptcpProtoSpec`), and the
coverage of the spec's rules. Each mutant gives a wrong answer that the
spec rules out on the MP_CAPABLE SYN of RFC 8684 §3.1, Figure 4
(`[30, 4, 0x01, 0x01]`: version 1, flag H), or, for the emitter, on MP_PRIO
(RFC 8684 §3.3.8) with the backup bit cleared. See
`core/verification/README.md`, "The RFC acceptance test". -/

open Aeneas Aeneas.Std Result fictionet_proto_mptcp

namespace MptcpAcceptance

#rfc_acceptance MptcpOptionRfc.decode_rfc
  (witness := ⟨[], trivial⟩)
  (mutant mptcp.Parser.Insts.Fictionet_codecParseBytewise.byte := fun s _ => ok s)
  (refutes := fun claim => by
    have h := claim [30#u8, 4#u8, 1#u8, 1#u8]
    simp [mptcp.MptcpOption.parser, mptcp.Parser.Insts.Fictionet_codecMachineSourceResultFedMptcpOptionError.next,
      core.option.Option.take] at h
    exact h ⟨true, false, false⟩ 4 (.capable (.synV1 1 ⟨false, false, 1⟩)) (by rfl))
  (pin := 8262529528659804900)

#rfc_acceptance MptcpOptionRfc.valid_rfc
  (witness := ⟨[], trivial⟩)
  (mutant mptcp.Parser.Insts.Fictionet_codecParseBytewise.byte := fun s _ => ok s)
  (refutes := fun claim => by
    have h := claim [30#u8, 4#u8, 1#u8, 1#u8]
    simp [mptcp.MptcpOption.parser, mptcp.Parser.Insts.Fictionet_codecMachineSourceResultFedMptcpOptionError.next,
      core.option.Option.take] at h
    exact h ⟨true, false, false⟩ 4 ⟨.capable (.synV1 1 ⟨false, false, 1⟩), by rfl⟩)
  (pin := 5213478804523708374)

#rfc_acceptance MptcpOptionRfc.encode_rfc
  (witness := ⟨.Prio false, Array.to_slice (Array.repeat 40#usize 0#u8),
    Array.to_slice (Array.repeat 40#usize 0#u8), by simp [Array.to_slice, Slice.length], trivial⟩)
  (mutant mptcp.MptcpOption.emitter := fun _ b => mptcp.MptcpOption.emitter (.Prio true) b)
  (refutes := fun claim => by
    have h := claim (.Prio false) (Array.to_slice (Array.repeat 40#usize 0#u8))
      (Array.to_slice (Array.repeat 40#usize 0#u8)) (by simp [Array.to_slice, Slice.length])
    obtain ⟨l, hrun, hlen, henc⟩ := MptcpOptionWrite.write_prio true (Array.to_slice (Array.repeat 40#usize 0#u8))
    beta_reduce at h
    rw [hrun, WP.spec_ok] at h
    obtain ⟨n, e', out', hemit, -, -, hall⟩ := h
    obtain ⟨n2, e2, out2, hemit2, hn2, htake2⟩ :=
      MptcpOptionEmit.emit_enc l (Array.to_slice (Array.repeat 40#usize 0#u8)) hlen
        (by simp [Array.to_slice, Slice.length])
    rw [hemit2] at hemit
    simp only [ok.injEq, Prod.mk.injEq, and_true] at hemit
    obtain ⟨⟨rfl, -⟩, -, rfl⟩ := hemit
    have h1 := (hall ⟨false, true, false⟩ trivial trivial).1.1
    have h2 := (henc ⟨false, true, false⟩ trivial trivial).1
    rw [hn2, htake2] at h1
    simp only [MptcpOptionBytes.wire] at h1 h2
    rw [h2] at h1
    simp [MptcpOptionDecode.abs] at h1)
  (pin := 1795648923823144870)

#rfc_coverage (spec := Mptcp.Spec.Core)
  MptcpSpec.decode => MptcpOptionRfc.decode_rfc
  MptcpSpec.Valid => MptcpOptionRfc.valid_rfc
  MptcpSpec.Encodes => MptcpOptionRfc.encode_rfc
  MptcpSpec.senderReservedZero => MptcpOptionRfc.encode_rfc
  MptcpSpec.senderValueOk => MptcpOptionRfc.encode_rfc
  MptcpSpec.capableSenderOk => MptcpOptionRfc.encode_rfc
  MptcpSpec.IpAddr.Valid => MptcpOptionRfc.encode_rfc
  MptcpSpec.senderSegmentOk => MptcpOptionRfc.encode_rfc
  MptcpSpec.EncodesOptions => not covered
  MptcpSpec.dssChecksumValid => not covered

end MptcpAcceptance
