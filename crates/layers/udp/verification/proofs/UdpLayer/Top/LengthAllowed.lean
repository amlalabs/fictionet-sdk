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

/-- `rfc/udp`'s `SendFits` (RFC 768 Fields; RFC 791 3.1; RFC 8200 3) holds of its send, whose IP options and data `len` counts
and whose options an IPv4 header holds, from a host whose `MMS_S` is what those fields can say: UDP knows no other limit, and
IP judges the rest. -/
theorem LengthAllowed.sendFits {remote : fictionet_core.addresses.Address} {len : Usize} {f : Udp.Host.SendFacts}
    {req : Udp.Host.SendRequest} (allowed : LengthAllowed remote len) (family : req.destination.isV4 = (toAddress remote).isV4)
    (length : (Udp.Host.optionOctets req).length + req.data.length ≤ len.val)
    (options : req.destination.isV4 = true → req.options.length ≤ 40) (route : f.route = [])
    (source : req.srcPort < 65536) (destination : req.dstPort < 65536)
    (limit : f.mmsS = Udp.Host.lengthLimit req.destination.isV4 0) : Udp.Host.SendFits f req := by
  have octets : Udp.Host.effectiveOptionLen f req = (Udp.Host.optionOctets req).length := by
    simp [Udp.Host.effectiveOptionLen, Udp.Host.length_optionOctets, Udp.Host.routingHeaderLen, route]
  unfold LengthAllowed at allowed
  rw [← family] at allowed
  exact UdpClause.sendFits_iff.mpr {
    datagram := ⟨source, destination, by
      unfold Udp.Host.lengthLimit at allowed
      simp only [Udp.headerLen, Udp.maxLength] at allowed ⊢
      split at allowed <;> omega⟩
    options
    length := by rw [octets]; unfold Udp.Host.lengthLimit at allowed ⊢; omega
    mms := fun _ => by rw [octets, limit]; omega }

/-- And only then. -/
theorem lengthAllowed_iff {remote : fictionet_core.addresses.Address} {len : Usize} {f : Udp.Host.SendFacts}
    {req : Udp.Host.SendRequest} (family : req.destination.isV4 = (toAddress remote).isV4)
    (length : (Udp.Host.optionOctets req).length + req.data.length = len.val)
    (options : req.destination.isV4 = true → req.options.length ≤ 40) (route : f.route = [])
    (source : req.srcPort < 65536) (destination : req.dstPort < 65536)
    (limit : f.mmsS = Udp.Host.lengthLimit req.destination.isV4 0) :
    LengthAllowed remote len ↔ Udp.Host.SendFits f req := by
  refine ⟨fun allowed => allowed.sendFits family length.le options route source destination limit, fun fits => ?_⟩
  have fits := (UdpClause.sendFits_iff.mp fits).length
  rw [show Udp.Host.effectiveOptionLen f req = (Udp.Host.optionOctets req).length by
    simp [Udp.Host.effectiveOptionLen, Udp.Host.length_optionOctets, Udp.Host.routingHeaderLen, route]] at fits
  unfold LengthAllowed
  rw [← family]
  unfold Udp.Host.lengthLimit at fits ⊢
  simp only [Udp.headerLen] at fits ⊢
  omega

#print axioms lengthAllowed_iff

end UdpLayerRfc
