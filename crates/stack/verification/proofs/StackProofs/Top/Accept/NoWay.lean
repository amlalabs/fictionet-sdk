import StackProofs.Top.Accept.NearDirect
import StackProofs.Top.Accept.RecordHop
import StackProofs.Top.Accept.SettingsKept
import StackProofs.Top.Glue.PollReaches

/-! # A remote the stack has no way to

Where `Stack::reaches` answers no, IP's record names no first hop for the path, and the remote is on no network of the
source. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerTop
open RfcFormIpReading (ipAddrOf)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {state : p.State} {m : PublicModel p} {r : Records}
  {source remote : addresses.Address}

/-- **No way from `source` to `remote`**, when `reaches` says so of two addresses of one family. -/
theorem no_way_of_reaches (reached : PublicReached p state m) (holds : StackAcceptJoin.HoldsSettings s m) (log : r.ipLog = m.ipLog)
    (family : isV6 source = isV6 remote) (no : Stack.reaches p.link.mem p.ip.mem state.ifaceState.stack source remote = ok false) :
    NoWay s r state.ifaceState.cx.addressing state.ifaceState.stack.last_now.val source remote := by
  suffices none_ : IpNow s r fun st => ∀ (tos : U8) hop, ¬ OrderedFirstHopWithStatic (st.hostConfig s.ip) st.tried4
      st.routes6 st.q.paths state.ifaceState.stack.last_now.val (pathOf (ipAddrOf source) (ipAddrOf remote) tos.val) hop by
    obtain ⟨st, run, none_⟩ := none_
    exact ⟨fun near => none_ 0#u8 _ (.onLink (near_direct reached holds.ip log run family near)), st, run, none_⟩
  obtain ⟨_, _, _, _, _, st, at_⟩ := reached.ipRel.1
  have reads := ip_reads state.ifaceState.stack.ip
  have no := Library.ok_inj ((reached.reaches_eq source remote).symm.trans no)
  refine ⟨st, log ▸ holds.control (at_.control.reasons reached.covered).control, fun tos hop => ?_⟩
  rw [holds.ip]
  simp only [firstHop_set6, at_.hostConfig_eq, at_.routes4Eq, at_.routes6Eq]
  cases source with
  | V4 a => cases remote with
    | V4 b =>
      rw [path_v4]
      exact at_.inv.routed.record_no_hop4 at_.noStale4 reads no tos hop
    | V6 _ => cases family
  | V6 a => cases remote with
    | V4 _ => cases family
    | V6 b =>
      have none_ := at_.inv.routed.record_hop6 at_.clean6 reads state.ifaceState.stack.last_now
        (natBytes 16 (core.num.U128.from_be_bytes a).val) (core.num.U128.from_be_bytes b) (tos := tos.val)
      rw [Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp no)] at none_
      rw [path_v6]
      exact not_exists.mp none_ hop

#print axioms no_way_of_reaches

end StackAccept
