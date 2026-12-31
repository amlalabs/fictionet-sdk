import TcpLayer.Inv.TopInv.OwedItemMatches
import TcpLayer.Effect.Tcp.OwedWireLen

/-! # The octets of a queued item

A queued item matched to an owed reply (`OwedItemMatches`) is sent as
`wireLen` octets: 20, plus 12 with Timestamps, or else plus 4 with the MSS
option of a cookie `<SYN,ACK>`. A connection-level reset carries no MSS
option.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostCalls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopInv

/-- The encoding of a segment with no text and the options `owedOptions o`
takes `wireLen o` octets. -/
theorem encode_owed_length (net : Network) (o : Owed) (seg : Segment)
    (options : seg.options = owedOptions o) (payload : seg.data = []) :
    (TcpProtoSpec.WireRoundTrip.encode net seg).length = (TcpEffect.wireLen o).val := by
  rw [TcpEffect.wireLen_val]
  unfold owedOptions at options
  cases hts : o.ts_present <;> by_cases hmss : o.syn_mss = 0#u16 <;>
    simp [hts, hmss] at options <;>
    simp [TcpProtoSpec.WireRoundTrip.encode, TcpProtoSpec.WireRoundTrip.frame,
      TcpProtoSpec.WireRoundTrip.headerBytes, TcpProtoSpec.WireRoundTrip.optionAreaOf,
      TcpProtoSpec.WireRoundTrip.optionBytes, TcpProtoSpec.WireRoundTrip.encodeOption,
      TcpProtoSpec.WireRoundTrip.be4, options, payload, hts, hmss]

/-- An owed item is at most 32 octets. -/
theorem wireLen_le (o : Owed) : (TcpEffect.wireLen o).val ≤ 32 := by
  rw [TcpEffect.wireLen_val]; split
  · exact Nat.le_refl _
  · split <;> decide

/-- The octets queued for a reply are `wireLen` long. -/
theorem OwedItemMatches.reply_bytes_length {o : Owed} {a : HostForm.Arriving} {diffserv : Nat}
    {seg : Segment} {bs : Bytes} (h : OwedItemMatches o (.reply a diffserv seg bs)) :
    bs.length = (TcpEffect.wireLen o).val := by
  have hm : OwedReplyMatches o o.ends _ _ _ a.source a.destination diffserv seg bs := h
  rw [hm.bytes]
  exact encode_owed_length _ o seg hm.options hm.payload

/-- The octets queued for a connection-level reset are `wireLen` long. -/
theorem OwedItemMatches.conn_bytes_length {o : Owed} {src dst : AddressesRoutes.Address}
    {tx : Tx} {more : SendMore} (h : OwedItemMatches o (.conn src dst tx more)) :
    tx.bytes.length = (TcpEffect.wireLen o).val := by
  have hm : OwedConnMatches o o.ends _ _ _ src dst tx.seg tx.bytes
      tx.dontFragment tx.ect more.diffserv more.ttl := h
  rw [hm.bytes]
  exact encode_owed_length _ o tx.seg (hm.options.trans (owedOptions_reset hm.reset_item).symm)
    hm.payload

/-- A connection-level reset's options are `owedOptions`. -/
theorem OwedConnMatches.options_owed {o : Owed} {ends : conn.Ends}
    {src dst : AddressesRoutes.Address} {net : Network} {src' dst' : AddressesRoutes.Address}
    {seg : Segment} {bs : Bytes} {df ect : Bool} {ds ttl : Nat}
    (h : OwedConnMatches o ends src dst net src' dst' seg bs df ect ds ttl) :
    seg.options = owedOptions o :=
  h.options.trans (owedOptions_reset h.reset_item).symm

end TcpLayerTopInv
