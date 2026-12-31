import DhcpEngine.Top.Server.Top
import DhcpEngine.Lemmas.Server.Vendor

/-! # The vendor SHOULDs over every run of the server

`vendor_trace`: in every run of the translated server from a state its
invariant holds in, on every lawful memory, every reply the server sends meets
RFC 2132's two vendor SHOULDs:

* `Dhcp.VendorReplyShould` (RFC 2132 §9.13, "Servers that respond SHOULD
  only use option 43 to return the vendor-specific information to the
  client"), with `vendorSpecific c` the reply's option `c` holding
  information specific to the client's vendor class: a code RFC 2132 gives
  no meaning (`Dhcp.kindOf c = none`) for which the configuration has a
  value for the class the request names (`perClass`). Standard parameters
  chosen per class are RFC 2131 §4.3.1's "parameters specific to this
  client's class", not vendor-specific information.
* `Dhcp.VendorEncapsulationShould` (RFC 2132 §8.4), with `multiple` the
  administrator's statement in the configuration that option 43 holds
  several items (`Rules.several_vendor_items`).

The proof reads the per-call contracts (`DhcpServerTop.server_call_contract`) and the
invariant every reachable state keeps (`DhcpServerTop.server_meets_rfc`): a
reply meets `Dhcp.ServerReplyOk`, so its option 43 value is one the RFC
2131 §4.3.1 rules select from the configuration or the client's binding
(`DhcpServerVendor.reply_enc`), and `config::vendor_sound` and the
invariant's `RowOk.vendor` make each of those encapsulated. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerVendor

namespace DhcpServerVendorRun

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- RFC 2132 §9.13's vendor-specific information in a reply to `req`:
option `c` is one RFC 2132 does not define, and the configuration has a
value of `c` for the vendor class the request names. -/
def vendorSpecific (config : server.config.Config) (req : Dhcp.Message) (c : UInt8) : Bool :=
  (Dhcp.kindOf c).isNone && (req.opts 60).any (fun cl => ((specCfg config).perClass cl c).isSome)

/-- The vendor SHOULDs on one step of a run: a reply meets both. -/
def VendorShould (config : server.config.Config) (r : Dhcp.ServerRunStep) : Prop :=
  match r.ev with
  | .recv _ req (some x) =>
    Dhcp.VendorReplyShould (vendorSpecific config req) x.2.1 ∧
      Dhcp.VendorEncapsulationShould config.rules.several_vendor_items x.2.1
  | _ => True

/-- A reply step from a state the invariant holds in meets the vendor
SHOULDs. -/
theorem step_vendor (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (config : server.config.Config) (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
        (hI : Inv inst config s)
    (r : Dhcp.ServerRunStep) (hrun : Dhcp.ServerRunStepOk (selfOf config) (specCfg config) r)
    (hdb : r.db = dbOf inst s config) : VendorShould config r := by
  rcases r with ⟨now', db, ev, db'⟩
  simp only at hdb
  subst hdb
  cases ev with
  | tick => trivial
  | recv rx req reply =>
    cases reply with
    | none => trivial
    | some x =>
      have hrep : Dhcp.ServerReplyOk (selfOf config) (specCfg config) rx (dbOf inst s config) req x
          :=
        hrun.2 x rfl
      refine ⟨fun c hc _ => ?_, fun hmul v hv => ?_⟩
      · exfalso
        simp only [vendorSpecific, Bool.and_eq_true] at hc
        obtain ⟨hk, hcl⟩ := hc
        cases h60 : req.opts 60 with
        | none => rw [h60] at hcl; cases hcl
        | some cl =>
          rw [h60] at hcl
          simp only [Option.any_some] at hcl
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hcl
          have hd := class_defined config hI.sound cl c v hv
          rw [Option.isNone_iff_eq_none.1 hk] at hd
          cases hd
      · exact reply_enc (selfOf config) (specCfg config) rx (dbOf inst s config) req x hrep
          (cfg_enc config hI.sound hmul) (db_enc inst config s hI hmul) v hv

/-- The vendor SHOULDs at every step of the trace of every run from an
invariant state. -/
theorem vendor_trace (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su) (laws : Laws inst)
    (config : server.config.Config) (st : Nat → server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (call : Nat → Call) (ans : Nat → Returned) (h0 : Inv inst config (st 0)) (n : Nat)
    (hcalls : ∀ i < n, Called inst (st i) config (call i) (ans i) (st (i + 1))) :
    ∀ r ∈ traceOf inst config st call ans n, VendorShould config r := by
  intro r hr
  obtain ⟨i, hi, hstep⟩ := List.mem_filterMap.1 hr
  rw [List.mem_range] at hi
  have hI := (DhcpServerTop.server_meets_rfc inst laws config st call ans h0 i
    (fun j hj => hcalls j (by omega))).1
  obtain ⟨-, -, -, hm⟩ := DhcpServerTop.server_call_contract inst laws config _ _ _ _ hI
    (hcalls i hi)
  rw [hstep] at hm
  exact step_vendor inst config (st i) hI r hm.1 hm.2.1

end DhcpServerVendorRun
