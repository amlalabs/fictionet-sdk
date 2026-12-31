import TcpLayer.Inv.TopInv.OwedItemMatches
import TcpSegmentRfc

/-! # The reply an owed item is logged as

An owed item with no Diffserv and no TTL of its own (a CLOSED or LISTEN
reset, or a cookie `<SYN,ACK>`) is logged as the segment `owedReplySeg`: its
ports, sequence and acknowledgment numbers and flags, window and urgent
pointer 0, the options `write_reset` writes (`owedOptions`) and no text,
framed over its ends; its octets are `owedReplyBytes`. The item matches
that reply (`owedItemMatches_reply`), for any arrival from the item's remote
address to its local one.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostCalls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopInv

/-- The segment an owed item is written as, before framing. -/
def owedReplyBase (o : Owed) : Segment :=
  { header :=
      { srcPort := UInt16.ofNat o.ends.local_port.val
        dstPort := UInt16.ofNat o.ends.remote_port.val
        seq := UInt32.ofNat o.seq.val
        ack := UInt32.ofNat o.ack.val
        dataOffset := 5
        reserved := 0
        flags := Flags.ofNat o.flags.val
        window := 0
        checksum := 0
        urgent := 0 }
    options := owedOptions o
    data := [] }

/-- The segment an owed item is logged as. -/
def owedReplySeg (o : Owed) : Segment :=
  WireRoundTrip.sent (TcpSegmentRfc.netOf o.ends.network) (owedReplyBase o)

/-- The octets an owed item is logged as. -/
def owedReplyBytes (o : Owed) : Bytes :=
  WireRoundTrip.encode (TcpSegmentRfc.netOf o.ends.network) (owedReplyBase o)

theorem encode_sent (net : Network) (s : Segment) :
    WireRoundTrip.encode net (WireRoundTrip.sent net s) = WireRoundTrip.encode net s := by
  have hframe : ∀ c, WireRoundTrip.frame (WireRoundTrip.sent net s) c = WireRoundTrip.frame s c :=
    fun _ => rfl
  have hraw : WireRoundTrip.raw (WireRoundTrip.sent net s) = WireRoundTrip.raw s := by
    unfold WireRoundTrip.raw
    rw [hframe 0]; rfl
  have hchk : WireRoundTrip.checksumOf net (WireRoundTrip.sent net s) =
      WireRoundTrip.checksumOf net s := by
    unfold WireRoundTrip.checksumOf
    rw [hraw]
  unfold WireRoundTrip.encode
  rw [hchk, hframe]; rfl

/-- The options of an owed item encode, in at most 12 octets. -/
theorem owedOptions_area (o : Owed) :
    WireRoundTrip.OptionsEncodable (owedOptions o) ∧
      (WireRoundTrip.optionAreaOf (owedOptions o)).length ≤ 12 := by
  unfold owedOptions
  split
  · refine ⟨⟨fun x hx => by simp at hx; subst hx; trivial, ?_⟩, ?_⟩ <;>
      simp [WireRoundTrip.optionAreaOf, WireRoundTrip.optionBytes, WireRoundTrip.encodeOption,
        WireRoundTrip.be4]
  · split
    · refine ⟨⟨fun x hx => by simp at hx; subst hx; trivial, ?_⟩, ?_⟩ <;>
        simp [WireRoundTrip.optionAreaOf, WireRoundTrip.optionBytes, WireRoundTrip.encodeOption]
    · refine ⟨⟨fun x hx => by simp at hx, ?_⟩, ?_⟩ <;>
        simp [WireRoundTrip.optionAreaOf, WireRoundTrip.optionBytes]

/-- An owed item's logged octets encode its logged segment. -/
theorem owedReply_encodes (o : Owed) :
    Encodes (TcpSegmentRfc.netOf o.ends.network) (owedReplySeg o) (owedReplyBytes o) := by
  obtain ⟨henc, harea⟩ := owedOptions_area o
  apply WireRoundTrip.encode_encodes _ _ henc
  show 20 + (WireRoundTrip.optionAreaOf (owedOptions o)).length + 0 ≤ _
  cases o.ends.network <;> simp [TcpSegmentRfc.netOf, maxSegmentLen] <;> omega

/-- An owed item with no TTL of its own matches its logged reply, of its Diffserv field, to an arrival from its
remote address to its local one. -/
theorem owedItemMatches_reply (o : Owed) (arr : HostForm.Arriving)
    {diffserv : Nat} (htos : o.tos.val = 4 * diffserv) (hhop : o.hop_limit = none)
    (hdest : arr.destination = match o.ends.network with
      | .V4 l _ => AddressesRoutes.Address.v4 l.bv
      | .V6 l _ => AddressesRoutes.Address.v6 l.bv)
    (hsrc : arr.source = match o.ends.network with
      | .V4 _ r => AddressesRoutes.Address.v4 r.bv
      | .V6 _ r => AddressesRoutes.Address.v6 r.bv) :
    OwedItemMatches o (.reply arr diffserv (owedReplySeg o) (owedReplyBytes o)) := by
  unfold OwedItemMatches
  dsimp only
  refine {
    destination := hdest, source := hsrc, tos := htos, no_hop_limit := hhop, source_port := rfl
    destination_port := rfl, sequence := rfl, acknowledgment := rfl, flags := rfl, window := rfl
    urgent := rfl, payload := rfl, options := rfl, bytes := ?_, encodes := ?_ }
  · have h := (encode_sent (TcpSegmentRfc.netOf o.ends.network) (owedReplyBase o)).symm
    cases hn : o.ends.network <;> simp only [hn, TcpSegmentRfc.netOf] at h ⊢ <;>
      simpa only [owedReplyBytes, owedReplySeg, hn, TcpSegmentRfc.netOf] using h
  · have h := owedReply_encodes o
    cases hn : o.ends.network <;> simp only [hn, TcpSegmentRfc.netOf] at h ⊢ <;> exact h

end TcpLayerTopInv
