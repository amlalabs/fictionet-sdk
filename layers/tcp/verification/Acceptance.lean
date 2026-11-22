import RfcAcceptance
import TcpLayerAcceptable

/-! # RFC acceptance: the TCP layer

The top theorems of `layers/tcp`, each checked against the TCP spec
(`rfc/tcp`, `TcpProtoSpec`). The mutant answers wrong on a segment Table 6
accepts. See `core/verification/README.md`, "The RFC acceptance test". -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

namespace TcpLayerAcceptance

/-- An empty ACK with sequence number 0: no data, no SYN, no FIN. -/
def emptyAck : TcpProtoSpec.Segment :=
  { header :=
      { srcPort := 1, dstPort := 2, seq := 0, ack := 0, dataOffset := 5, reserved := 0,
        flags := TcpProtoSpec.Flags.ofNat 16, window := 0, checksum := 0, urgent := 0 },
    options := [], data := [] }

#rfc_acceptance TcpLayerAcceptable.acceptable_rfc
  (witness := ⟨4294967296#u64, 0#u64, 0#u32, 0#u64, emptyAck, by decide, by decide, by decide,
    by decide, by decide, by decide, trivial⟩)
  (mutant arrive.acceptable := fun _ _ _ _ => ok false)
  (refutes := fun claim => by
    have h := claim 4294967296#u64 0#u64 0#u32 0#u64 emptyAck (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    rw [Result.ok.injEq] at h
    revert h
    decide +kernel)
  (pin := 9164632786231243399)

end TcpLayerAcceptance
