import DhcpEngineSpec

namespace DhcpEngineSpec.ServerWire

open Dhcp (IPv4)

theorem reads_typed {w : Dhcp.Message} (hr : Interface.ReadsAll w) (c : UInt8)
    (hcodes : c ≠ 52 ∧ c ≠ 53 ∧ c ≠ 55 ∧ c ≠ 60 ∧ c ≠ 61)
    (h : w.has c = true) : (w.value c).isSome := by
  rcases hr c h with h | h | h | h | h | h
  · exact (hcodes.1 h).elim
  · exact (hcodes.2.1 h).elim
  · exact (hcodes.2.2.1 h).elim
  · exact (hcodes.2.2.2.1 h).elim
  · exact (hcodes.2.2.2.2 h).elim
  · exact h

theorem duration_present {w : Dhcp.Message} {c : UInt8} {d : Dhcp.Duration}
    (h : w.durationOpt c = some d) : w.has c = true := by
  cases hc : w.opts c with
  | none => simp [Dhcp.Message.durationOpt, Dhcp.Message.value, hc] at h
  | some bytes => simp [Dhcp.Message.has, hc]

theorem addr_present {w : Dhcp.Message} {c : UInt8} {a : IPv4}
    (h : w.addrOpt c = some a) : w.has c = true := by
  cases hc : w.opts c with
  | none => simp [Dhcp.Message.addrOpt, Dhcp.Message.value, hc] at h
  | some bytes => simp [Dhcp.Message.has, hc]

theorem no_requestedIp {w : Dhcp.Message} (hr : Interface.ReadsAll w)
    (h : w.requestedIp = none) : w.has 50 = false := by
  cases hc : w.opts 50 with
  | none => simp [Dhcp.Message.has, hc]
  | some bytes =>
    have hv := reads_typed hr 50 (by decide) (by simp [Dhcp.Message.has, hc])
    unfold Dhcp.Message.requestedIp Dhcp.Message.addrOpt at h
    unfold Dhcp.Message.value at h hv
    simp only [hc, show Dhcp.kindOf 50 = some .addr from rfl] at h hv
    unfold Dhcp.Kind.decode at h hv
    split at h <;> simp_all

theorem no_maximumSize {w : Dhcp.Message} (hr : Interface.ReadsAll w)
    (h : w.u16Opt 57 = none) : w.has 57 = false := by
  cases hc : w.opts 57 with
  | none => simp [Dhcp.Message.has, hc]
  | some bytes =>
    have hv := reads_typed hr 57 (by decide) (by simp [Dhcp.Message.has, hc])
    unfold Dhcp.Message.u16Opt at h
    unfold Dhcp.Message.value at h hv
    simp only [hc, show Dhcp.kindOf 57 = some (.u16Min 576) from rfl] at h hv
    unfold Dhcp.Kind.decode at h hv
    split at hv
    · simp_all
    · split at hv <;> simp_all

#print axioms reads_typed
#print axioms duration_present
#print axioms addr_present
#print axioms no_requestedIp
#print axioms no_maximumSize

end DhcpEngineSpec.ServerWire
