import DhcpEngine.Top.Server.Runs
import DhcpEngine.Top.Server.Vendor.Run

/-! # The vendor SHOULDs, as the RFC spec states them

`server_vendor_rfc` is `DhcpServerVendorRun.vendor_trace` over the notations of
`DhcpEngine.Top.Server.Statement`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpEngineRfc

/-- RFC 2132 §8.4 and §9.13 on the server, stated against the RFC spec
alone: every reply of every run of the translated server from
`Builder::build_in`, on every setting it accepts and every lawful memory,
uses only option 43 for the client's vendor-specific information, and with
several items in option 43 encodes it as encapsulated vendor-specific
options. -/
theorem server_vendor_rfc : srvVendorRfc server.Server.receive := by
  intro A M B O D Pl J Po Va Pa Cl Cs Su inst lawful b now arenas s0 run n st ticks time done payload
    iface out outcome out' start calls
  obtain ⟨config, runs⟩ := runs_of lawful run start calls
  have trace :=
    DhcpServerVendorRun.vendor_trace inst runs.laws config _ _ _ runs.start n runs.calls
  unfold DhcpServerVendorRun.VendorShould DhcpServerVendorRun.vendorSpecific at trace
  rw [runs.trace_eq, specCfg_eq runs.rows runs.rules, runs.rules.several] at trace
  exact List.forall_iff_forall_mem.2 trace

end DhcpEngineRfc
