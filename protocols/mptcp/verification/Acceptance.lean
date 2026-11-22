import RfcAcceptance
import MptcpOptionRfc

/-! # RFC acceptance: the MPTCP option codec

The top theorems of `protocols/mptcp` (`MptcpOptionRfc`), each checked
against the MPTCP wire spec (`rfc/mptcp`, `MptcpProtoSpec`), and the
coverage of the spec's rules. Each mutant gives a wrong answer that the
spec rules out on the MP_CAPABLE SYN of RFC 8684 §3.1, Figure 4
(`[30, 4, 0x01, 0x01]`: version 1, flag H). See
`core/verification/README.md`, "The RFC acceptance test". -/

open Aeneas Aeneas.Std Result fictionet_proto_mptcp

namespace MptcpAcceptance

#rfc_acceptance MptcpOptionRfc.decode_rfc
  (witness := ⟨[], trivial⟩)
  (mutant mptcp.Parser.Insts.Fictionet_codecParseBytewise.byte := fun s _ => ok s)
  (refutes := fun claim => by
    have h := claim [30#u8, 4#u8, 1#u8, 1#u8]
    simp [mptcp.MptcpOption.parser, mptcp.Parser.Insts.Fictionet_coreSourceResultFedMptcpOptionError.next,
      core.option.Option.take] at h
    exact h ⟨true, false, false⟩ 4 (.capable (.synV1 1 ⟨false, false, 1⟩)) (by rfl))
  (pin := 104316298034812855)

#rfc_coverage (spec := MptcpProtoSpec)
  MptcpSpec.decode => MptcpOptionRfc.decode_rfc

end MptcpAcceptance
