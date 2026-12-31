import UdpLayer.Effect.Header
import UdpLayer.Record.Clause.Host
import UdpLayer.Top.HostAddress

/-! # The longest datagram the Length fields can say

RFC 768's Length field counts the header and the data in sixteen bits, and over IPv4 the datagram must fit in an IP
datagram of 65535 octets with its header (RFC 791 3.1). UDP queues no datagram to send that is longer. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace UdpLayerRfc

/-- A datagram of `len` octets of data to `remote` is no longer than the Length fields can say. -/
def LengthAllowed (remote : fictionet_core.addresses.Address) (len : Usize) : Prop :=
  Udp.headerLen + len.val ≤ Udp.Host.lengthLimit (toAddress remote).isV4 0

instance (remote : fictionet_core.addresses.Address) (len : Usize) : Decidable (LengthAllowed remote len) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- One that fits in the smaller of the two families' limits goes to either. -/
theorem LengthAllowed.of_small {remote : fictionet_core.addresses.Address} {len : Usize} (small : len.val ≤ 65507) :
    LengthAllowed remote len := by
  unfold LengthAllowed
  cases remote <;> simp [toAddress, Udp.Host.Address.isV4, Udp.Host.lengthLimit, Udp.headerLen] <;> omega

/-- Then its length is one UDP's own Length field can say. -/
theorem LengthAllowed.small {remote : fictionet_core.addresses.Address} {len : Usize} (allowed : LengthAllowed remote len) :
    len.val + 8 ≤ Udp.maxLength := by
  unfold LengthAllowed at allowed
  cases remote <;> simp [toAddress, Udp.Host.Address.isV4, Udp.Host.lengthLimit, Udp.headerLen, Udp.maxLength] at * <;> omega

/-- With its header too. -/
theorem LengthAllowed.whole {remote : fictionet_core.addresses.Address} {len total : Usize}
    (allowed : LengthAllowed remote len) (sum : fictionet_layer_udp.HEADER + len = ok total) :
    total.val ≤ Udp.maxLength := by
  have small := allowed.small
  have is_ := UScalar.add_equiv fictionet_layer_udp.HEADER len
  rw [sum] at is_
  rw [is_.2.1, UdpLayerSend.header_val]
  omega

/-- `rfc/udp`'s `SendFits` (RFC 768 Fields; RFC 791 3.1; RFC 8200 3) holds of its send, one with no IP options from a host that
does not fragment, whose `MMS_S` is what those fields can say: UDP knows no other limit, and IP judges the rest. -/
theorem LengthAllowed.sendFits {remote : fictionet_core.addresses.Address} {len : Usize} {f : Udp.Host.SendFacts}
    {req : Udp.Host.SendRequest} (allowed : LengthAllowed remote len) (family : req.destination.isV4 = (toAddress remote).isV4)
    (length : req.data.length ≤ len.val) (options : req.options = []) (route : f.route = [])
    (source : req.srcPort < 65536) (destination : req.dstPort < 65536)
    (limit : f.mmsS = Udp.Host.lengthLimit req.destination.isV4 0) : Udp.Host.SendFits f req := by
  have none_ : Udp.Host.effectiveOptionLen f req = 0 := by
    simp [Udp.Host.effectiveOptionLen, Udp.Host.paddedOptionLen, Udp.Host.routingHeaderLen, options, route]
  have most : Udp.headerLen + req.data.length + Udp.Host.effectiveOptionLen f req ≤
      Udp.Host.lengthLimit req.destination.isV4 0 := by
    rw [family, none_]; exact (Nat.add_le_add_left length _).trans allowed
  have small := allowed.small
  exact UdpClause.sendFits_iff.mpr {
    datagram := ⟨source, destination, by simp only [Udp.headerLen]; omega⟩
    options := fun _ => by simp [options]
    length := by rw [none_] at most ⊢; exact most
    mms := fun _ => limit ▸ most }

/-- And only then. -/
theorem lengthAllowed_iff {remote : fictionet_core.addresses.Address} {len : Usize} {f : Udp.Host.SendFacts}
    {req : Udp.Host.SendRequest} (family : req.destination.isV4 = (toAddress remote).isV4)
    (length : req.data.length = len.val) (options : req.options = []) (route : f.route = [])
    (source : req.srcPort < 65536) (destination : req.dstPort < 65536)
    (limit : f.mmsS = Udp.Host.lengthLimit req.destination.isV4 0) :
    LengthAllowed remote len ↔ Udp.Host.SendFits f req := by
  refine ⟨fun allowed => allowed.sendFits family length.le options route source destination limit, fun fits => ?_⟩
  have := (UdpClause.sendFits_iff.mp fits).length
  rwa [family, length, show Udp.Host.effectiveOptionLen f req = 0 by
    simp [Udp.Host.effectiveOptionLen, Udp.Host.paddedOptionLen, Udp.Host.routingHeaderLen, options, route]] at this

#print axioms lengthAllowed_iff

end UdpLayerRfc
