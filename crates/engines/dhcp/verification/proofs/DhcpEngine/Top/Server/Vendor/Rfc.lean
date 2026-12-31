import DhcpEngine.Top.Server.Rfc
import DhcpEngine.Top.Server.Vendor.Run

/-! # The vendor SHOULDs, as the RFC spec states them

`server_vendor_rfc` is `DhcpServerVendorRun.vendor_trace` over the notations of
`DhcpEngine.Top.Server.Statement`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpEngineRfc

/-- `vendor_trace` for every memory is the written-out statement. -/
theorem vendor_rfc_of : srvVendorRfc server.Server.receive := by
  intro M B O D Pl J inst hb ho hd hp hj config arenas now restored s0 hs0 n st ticks ms done payload iface
    out outcome out' h0 hcalls
  have hc : ∀ i < n, DhcpServerView.Called inst (st i)
      (if ticks i then .tick (ms i) else .recv (payload i) (iface i) (out i))
      (if ticks i then .ticked (done i) else .received (outcome i) (out' i)) (st (i + 1)) := by
    intro i hi
    have hi' := hcalls i hi
    cases hk : ticks i <;> simp only [hk] at hi' <;> exact hi'
  have hv := DhcpServerVendorRun.vendor_trace inst ⟨hb, ho, hd, hp, hj⟩ config arenas now restored s0 hs0
    n st _ _ h0 hc
  unfold DhcpServerView.traceOf at hv
  refine List.forall_iff_forall_mem.2 (fun r hr => ?_)
  have hr' : r ∈ (List.range n).filterMap (fun i => DhcpServerView.stepOf inst (st i)
      (if ticks i then .tick (ms i) else .recv (payload i) (iface i) (out i))
      (if ticks i then .ticked (done i) else .received (outcome i) (out' i)) (st (i + 1))) := by
    refine (congrArg (r ∈ ·) ?_).mp hr
    congr 1
    funext i
    dsimp only
    cases ticks i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases outcome i <;> (simp only [DhcpServerView.stepOf, db_eq]; try rfl)
    · simp only [↓reduceIte]
      cases done i <;> rfl
  have := hv r hr'
  unfold DhcpServerVendorRun.VendorShould at this
  exact this

/-- RFC 2132 §8.4 and §9.13 on the server, stated against the RFC spec
alone: every reply of every run of the translated server from
`Builder::build_in`, on every setting it accepts and every lawful memory,
uses only option 43 for the client's vendor-specific information, and with
several items in option 43 encodes it as encapsulated vendor-specific
options. -/
theorem server_vendor_rfc : srvVendorRfc server.Server.receive := vendor_rfc_of

end DhcpEngineRfc
