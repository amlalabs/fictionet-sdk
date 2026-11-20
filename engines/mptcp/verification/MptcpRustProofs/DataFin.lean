module

public import FictionetEngineMptcp.Groups.dss_standalone_fin
public import MptcpRustProofs.Checksum

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_engine_mptcp fictionet_proto_mptcp

namespace MptcpRustProofs.DataFin

/-- The DSS pseudo-header checksum for a standalone FIN. -/
def finChecksum (dsn : U64) : Nat :=
  Checksum.complement (Wire.words16 (Checksum.header dsn.val 0 1)).sum

theorem finChecksum_lt (dsn : U64) : finChecksum dsn < 65536 :=
  Nat.lt_succ_of_le (Nat.sub_le _ _)

def checksumField (mode : dss.ChecksumMode) (dsn : U64) : Option U16 :=
  match mode with
  | .Disabled => none
  | .Negotiated => some ⟨BitVec.ofNat 16 (finChecksum dsn)⟩

/-- The translated builder writes the exact standalone DSS fields for either
checksum mode. Data ACK selection belongs to the connection. -/
theorem standalone_fin_spec (dsn : U64) (ack : Option mptcp.Sequence) (mode : dss.ChecksumMode) :
    dss.standalone_fin dsn ack mode =
      ok ⟨ack, some ⟨.Long dsn, 0#u32, 1#u16, checksumField mode dsn⟩, true⟩ := by
  cases mode with
  | Disabled => rfl
  | Negotiated =>
    unfold dss.standalone_fin
    let empty : Slice U8 := Slice.from [] (by simp)
    have slice : Array.to_slice (Std.Array.empty Std.U8) = empty := rfl
    rw [slice]
    obtain ⟨value, call, spec⟩ := TableProofs.ok_of_spec
      (Checksum.checksum_words dsn 0#u32 1#u16 empty)
    have field : value = ⟨BitVec.ofNat 16 (finChecksum dsn)⟩ := by
      apply UScalar.eq_of_val_eq
      change value.val = finChecksum dsn % 65536
      rw [Nat.mod_eq_of_lt (finChecksum_lt dsn)]
      simpa [empty, finChecksum] using spec
    simp only [lift, bind_ok, call, field, checksumField]

#print axioms standalone_fin_spec

end MptcpRustProofs.DataFin
