import IpLayer.Lemmas.Send.Ipv4BuiltOfWrite

/-! # The IPv4 datagram an owed frame carries, by name

`OwedFrameOk` says an owed frame that is not IPv6 carries an atomic IPv4
datagram; `OwedIpv4` names those facts, in the definition's order and with its
text. -/

open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerSend

/-- The facts of the IPv4 datagram `d` an owed frame `f` carries, by name. -/
structure OwedIpv4 (f : StackBoundary.Frame) (d : Ipv4Datagram) : Prop where
  meaning : ipv4Meaning f.bytes false true = some d
  df : d.header.df = true
  mf : d.header.mf = false
  offset_zero : d.header.fragmentOffset.toNat = 0

/-- The datagram of an owed IPv4 frame, read by name. -/
theorem owed_ipv4 {f : StackBoundary.Frame}
    (h : ∃ d, ipv4Meaning f.bytes false true = some d ∧
      d.header.df = true ∧ d.header.mf = false ∧ d.header.fragmentOffset.toNat = 0) :
    ∃ d, OwedIpv4 f d := by
  obtain ⟨d, meaning, df, mf, offset_zero⟩ := h
  exact ⟨d, { meaning := meaning, df := df, mf := mf, offset_zero := offset_zero }⟩

end IpLayerSend
