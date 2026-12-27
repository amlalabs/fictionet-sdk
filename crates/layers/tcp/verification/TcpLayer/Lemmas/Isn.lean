import FictionetLayerTcp
import TcpProtoSpec
import TcpLayer.Effect.Tcp.Constants
import TcpLayer.Effect.Tcp.Isn

/-! # The ISN the layer seats: M + F

`rfc/tcp`'s `SendOk` asks of the first SYN a connection sends at time `t`
that its sequence number is `UInt32.ofNat (cfg.isnClock t +
cfg.isnOffset net srcPort dstPort)` (RFC 9293 section 3.4.1, RFC 6528
section 3: "ISN = M + F(localip, localport, remoteip, remoteport,
secretkey)"). The layer seats the ISS when it builds that SYN
(`Tcp::offer`), with `isn key ends now`.

`isn_val`: the translated `isn` answers, for the offset `F` that core's
keyed function `isn_hash` gives for the connection's ends under `key`,
exactly `(F + 250 * now) mod 2^32`: the clock part is `isnClock t = 250 t`,
which meets `IsnClockOk` with no tolerance (`TcpProtoSpec.isnClockOk_exact`,
`isn_clock_ok`), and the offset is `F` of the 4-tuple and the key. What is
not proved here: that core's translated `isn_hash` is `EntropySpec.isnHash`
(no such proof exists for the translation yet), and the rest of `SendOk`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerIsn

/-- The ISN of the connection with `ends` at `now`: core's keyed offset for
its addresses and ports plus the 4-microsecond clock, modulo 2^32. -/
theorem isn_val (key : Array U8 32#usize) (ends : conn.Ends) (now : U64)
    (l r : fictionet_core.addresses.Address) (offset : U32)
    (addrs : addresses_of ends.network = ok (l, r))
    (hash : fictionet_core.endpoints.isn_hash key l
      ends.local_port r ends.remote_port = ok offset) :
    ∃ v : U32, isn key ends now = ok v ∧
      v.val = (offset.val + 250 * now.val) % 2 ^ 32 := by
  refine ⟨core.num.U32.wrapping_add offset
    (core.num.U32.wrapping_mul (UScalar.cast .U32 now) ISS_PER_MS), ?_, ?_⟩
  · simp only [TcpEffect.isn_eq]
    simp [addrs, hash, lift]
  · simp only [core.num.U32.wrapping_add_val_eq, core.num.U32.wrapping_mul_val_eq, ISS_PER_MS_eq,
      UScalar.cast_val_eq, UScalar.size_UScalarTyU32, U32.size, U32.numBits, UScalarTy.numBits]
    have h250 : (250#u32 : U32).val = 250 := rfl
    rw [h250, Nat.mod_mul_mod, Nat.add_mod_mod, Nat.mul_comm]

/-- The clock part, `isnClock t = 250 t`, meets MUST-8's rate exactly. -/
theorem isn_clock_ok : TcpProtoSpec.IsnClockOk (fun t => t * 250 + 0) 0 :=
  TcpProtoSpec.isnClockOk_exact 0

end TcpLayerIsn

#print axioms TcpLayerIsn.isn_val
#print axioms TcpLayerIsn.isn_clock_ok
