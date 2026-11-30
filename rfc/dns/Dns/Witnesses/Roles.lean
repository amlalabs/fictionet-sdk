import Dns.Witnesses.Fixtures

section

namespace Dns.ResponderWitnesses
open Dns.Run Dns.Satisfiable Dns.Roles Dns.Encode
set_option maxRecDepth 100000
/-- RFC 6891 6.2.3 and 6.2.4, RFC 1035 4.1.1: a 1300-octet UDP reply from the
capped server fails `ServedOk`, though the query offered 4096 octets. -/
theorem capped_oversized :
    ¬ ServedOk capped { f2 with reply := some (server, fwdOut, List.replicate 1300 0) } := by
  intro h
  have hd : decodeWith capped.opq
      ({ f2 with reply := some (server, fwdOut, List.replicate 1300 0) } : Served).query =
        .ok qf' := decT_qf'
  obtain ⟨-, -, -, -, hdec⟩ := h.2.2.2 server fwdOut (List.replicate 1300 0) rfl
  obtain ⟨full, fb, r, htr, -, -⟩ := hdec qf' hd
  rw [show ({ f2 with reply := some (server, fwdOut, List.replicate 1300 0) } : Served).on = .udp
    from rfl, capped_limit] at htr
  obtain ⟨-, -, -, -, -, hfits, -⟩ := htr
  exact absurd hfits (by decide)

/-- RFC 4034 5: a DS RR at the zone's own origin (the child side of the
delegation above it) fails `ZoneStructure`. -/
theorem ds_at_apex : ¬ ZoneStructure zoneP 1 (configuredP ++ [dsAt exN]) := by
  intro h
  obtain ⟨c, hc, he⟩ := h.2.2.2.2.2.2.2 (dsAt exN) (by simp) rfl rfl
  simp at hc
  subst hc
  exact absurd he (by decide)

/-- RFC 4034 5: a DS RR below the cut `sub.ex.`, at `www.sub.ex.`, where no
delegation of the zone is, fails `ZoneStructure`. -/
theorem ds_below_cut : ¬ ZoneStructure zoneP 1 (configuredP ++ [dsAt wwwSubN]) := by
  intro h
  obtain ⟨c, hc, he⟩ := h.2.2.2.2.2.2.2 (dsAt wwwSubN) (by simp) rfl rfl
  simp at hc
  subst hc
  exact absurd he (by decide)

section BesideCname
open Dns.AuditWitnesses
end BesideCname
end Dns.ResponderWitnesses

end
