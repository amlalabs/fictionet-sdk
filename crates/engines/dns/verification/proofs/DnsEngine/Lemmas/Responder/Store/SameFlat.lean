import Dns.Facts.Wire

/-! # The octets of a record's data are read in one way (RFC 1035, section 3.3) -/

namespace DnsResponderStore

/-- Data that is written in the same octets is the same. -/
theorem flat_inj {format : Dns.RDataFormat} {x y : Dns.RData} (fitsX : Dns.Wire.RData.Fits format x) (fitsY : Dns.Wire.RData.Fits format y)
    (same : Dns.flatRData x = Dns.flatRData y) : x = y := by
  obtain ⟨_, readX⟩ := Dns.Wire.decodeRData_enc (Dns.flatRData x) false [] format x fitsX (Dns.Wire.at_whole _)
  obtain ⟨_, readY⟩ := Dns.Wire.decodeRData_enc (Dns.flatRData y) false [] format y fitsY (Dns.Wire.at_whole _)
  rw [← same, readX, Except.ok.injEq, Prod.mk.injEq] at readY
  exact readY.1

end DnsResponderStore
