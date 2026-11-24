import DhcpEngineServerTop
import DhcpEngineServerVendor

/-! # The vendor SHOULDs over every run of the server

`vendor_at`: in every run of the translated server from `Server::new`, on
every configuration it accepts and every lawful memory, every reply the
server sends meets RFC 2132's two vendor SHOULDs:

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
  several items (`Config.vendor_items`).

`vendor_trace` states the same over the run's trace (`traceOf`). The proof
reads the per-call contracts (`DhcpServerCall.call_contract`) and the
invariant every reachable state keeps (`DhcpServerRun.prefix_ok`): a
reply meets `Dhcp.ServerReplyOk`, so its option 43 value is one the RFC
2131 §4.3.1 rules select from the configuration or the client's binding
(`DhcpServerVendor.reply_enc`), and `config::vendor_sound` and the
invariant's `RowOk.vendor` make each of those encapsulated. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerVendor

namespace DhcpServerVendorRun

/-- RFC 2132 §9.13's vendor-specific information in a reply to `req`:
option `c` is one RFC 2132 does not define, and the configuration has a
value of `c` for the vendor class the request names. -/
def vendorSpecific (config : server.config.Config) (req : Dhcp.Message) (c : UInt8) : Bool :=
  (Dhcp.kindOf c).isNone && (req.opts 60).any (fun cl => ((specCfg config).perClass cl c).isSome)

/-- RFC 2132 §8.4's "more than one item of information in this option", as
the administrator states it. -/
def multipleOf (config : server.config.Config) : Bool :=
  match config.vendor_items with
  | .Several => true
  | .One => false

/-- The vendor SHOULDs on one step of a run: a reply meets both. -/
def VendorShould (config : server.config.Config) (r : Dhcp.ServerRunStep) : Prop :=
  match r.ev with
  | .recv _ req (some x) =>
    Dhcp.VendorReplyShould (vendorSpecific config req) x.2.1 ∧
      Dhcp.VendorEncapsulationShould (multipleOf config) x.2.1
  | _ => True

/-- The call contract the top theorem is built from. -/
theorem call_ok {M B O D : Type} (inst : server.Memory M B O D) : CallContract inst :=
  DhcpServerCall.call_contract DhcpServerRead.read_contract
    (DhcpServerDiscover.discover_contract DhcpServerGrantReply.grant_contract inst)
    (DhcpServerRequest.request_contract inst DhcpServerGrantReply.grant_contract
      (DhcpServerNak.nak_contract inst))
    (DhcpServerNotice.decline_contract inst) (DhcpServerNotice.release_contract inst)
    (DhcpServerInform.inform_contract inst DhcpServerInformNone.inform_reply_contract)
    (DhcpServerTick.tick_contract inst) (DhcpServerTick.tick_false inst)

/-- Every state of a run from `Server::new` keeps the invariant. -/
theorem inv_at {M B O D : Type} (inst : server.Memory M B O D) (laws : Laws inst)
    (config : server.config.Config) (arenas : server.Arenas M B O D) (now : U64)
    (restored : server.Restored) (s0 : server.Server M B O D)
    (hs0 : server.Server.new inst config arenas now restored = ok (some s0))
    (n : Nat) (st : Nat → server.Server M B O D) (call : Nat → Call) (ans : Nat → Returned)
    (h0 : st 0 = s0) (hcalls : ∀ i < n, Called inst (st i) (call i) (ans i) (st (i + 1))) :
    ∀ i ≤ n, Inv inst config (st i) := by
  intro i hi
  have hinit : Inv inst config (st 0) :=
    h0 ▸ DhcpServerRestore.new_contract inst laws config arenas now restored s0 hs0
  exact (prefix_ok inst config (fun s c a s' hI hC => call_ok inst laws config s c a s' hI hC)
    st call ans hinit i (fun j hj => hcalls j (by omega))).1

/-- A reply step from a state the invariant holds in meets the vendor
SHOULDs. -/
theorem step_vendor {M B O D : Type} (inst : server.Memory M B O D)
    (config : server.config.Config) (s : server.Server M B O D) (hI : Inv inst config s)
    (r : Dhcp.ServerRunStep) (hrun : Dhcp.ServerRunStepOk (selfOf config) (specCfg config) r)
    (hdb : r.db = dbOf inst s) : VendorShould config r := by
  rcases r with ⟨now', db, ev, db'⟩
  simp only at hdb
  subst hdb
  cases ev with
  | tick => trivial
  | recv rx req reply =>
    cases reply with
    | none => trivial
    | some x =>
      have hrep : Dhcp.ServerReplyOk (selfOf config) (specCfg config) rx (dbOf inst s) req x :=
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
      · have hsev : config.vendor_items = .Several := by
          unfold multipleOf at hmul
          split at hmul
          · assumption
          · cases hmul
        exact reply_enc (selfOf config) (specCfg config) rx (dbOf inst s) req x hrep
          (cfg_enc config hI.sound hsev) (db_enc inst config s hI hsev) v hv

/-- The vendor SHOULDs at every call of every run of the server from
`Server::new`. -/
theorem vendor_at {M B O D : Type} (inst : server.Memory M B O D) (laws : Laws inst)
    (config : server.config.Config) (arenas : server.Arenas M B O D) (now : U64)
    (restored : server.Restored) (s0 : server.Server M B O D)
    (hs0 : server.Server.new inst config arenas now restored = ok (some s0))
    (n : Nat) (st : Nat → server.Server M B O D) (call : Nat → Call) (ans : Nat → Returned)
    (h0 : st 0 = s0) (hcalls : ∀ i < n, Called inst (st i) (call i) (ans i) (st (i + 1))) :
    ∀ i < n, ∀ r, stepOf inst (st i) (call i) (ans i) (st (i + 1)) = some r →
      VendorShould config r := by
  intro i hi r hr
  have hI := inv_at inst laws config arenas now restored s0 hs0 n st call ans h0 hcalls i
    (by omega)
  obtain ⟨-, -, hm⟩ := call_ok inst laws config _ _ _ _ hI (hcalls i hi)
  rw [hr] at hm
  obtain ⟨hrun, hdb, -, -⟩ := hm
  exact step_vendor inst config (st i) hI r hrun hdb

/-- The vendor SHOULDs at every step of the trace of every run of the
server from `Server::new`. -/
theorem vendor_trace {M B O D : Type} (inst : server.Memory M B O D) (laws : Laws inst)
    (config : server.config.Config) (arenas : server.Arenas M B O D) (now : U64)
    (restored : server.Restored) (s0 : server.Server M B O D)
    (hs0 : server.Server.new inst config arenas now restored = ok (some s0))
    (n : Nat) (st : Nat → server.Server M B O D) (call : Nat → Call) (ans : Nat → Returned)
    (h0 : st 0 = s0) (hcalls : ∀ i < n, Called inst (st i) (call i) (ans i) (st (i + 1))) :
    ∀ r ∈ traceOf inst st call ans n, VendorShould config r := by
  intro r hr
  unfold traceOf at hr
  obtain ⟨i, hi, hstep⟩ := List.mem_filterMap.1 hr
  rw [List.mem_range] at hi
  exact vendor_at inst laws config arenas now restored s0 hs0 n st call ans h0 hcalls i hi r hstep

#print axioms vendor_at

end DhcpServerVendorRun
