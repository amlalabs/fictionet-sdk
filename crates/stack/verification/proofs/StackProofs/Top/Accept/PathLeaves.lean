import StackProofs.Acceptance.Refused
import StackProofs.Top.Accept.AtRestIp
import StackProofs.Top.Accept.DatagramAtRest
import StackProofs.Top.Accept.RecordHops4
import StackProofs.Top.Glue.StillPutOff

/-! # What the stack sends out stays inside by no run of its records

Which datagrams stay inside the host is the same in every run of IP's record (`StaysHere.in_run`). At rest, one that the stack does
not keep stays inside in none (`Stood.sent_out`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open FictionetSpec.Ip.Host IpLayerTop
open RfcFormIpReading (ipAddrOf)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p}
  {g : Program} {r : Records} {now : Nat} {to_ : List UInt8} {t : U64} {source destination : addresses.Address}

theorem StaysHere.in_run (stays : StaysHere s r now to_) {st : IpEvolvedState} (run : ControlRun s.ip (ipStart s) r.ipLog st) :
    st.Keeps s.ip (s.medium = .Ip) now to_ := by
  obtain ⟨_, run', away, self⟩ := stays
  obtain ⟨loopback, same⟩ := same_inside (ControlRun.runs run') (ControlRun.runs run)
  exact ⟨loopback ▸ away, (same _ _).mp self⟩

/-- A path that has a hop on the link leaves the host. -/
theorem GoesTo.leaves {path : PathKey} {hop : List UInt8} (goes : GoesTo s r now path hop) : ¬ StaysHere s r now path.destination :=
  have ⟨_, run, away, _⟩ := goes
  fun stays => away (stays.in_run run)

/-- At rest, IP reads its routes as at the clock of the stack. -/
theorem Stood.routes_now (stood : Stood o s n state m g r) (rest : AtRest state t.val) (small : t.val < U64.max) :
    IpRoutesNow state.ifaceState.stack :=
  have ⟨reached, table⟩ := And.intro stood.with_.reached stood.with_.table.ready
  ⟨rest.clock.trans_lt small, (rest.lower_waits reached table stood.link small).2.at_ reached.lower.ready.ipClock rest.clock⟩

theorem Stood.sent_out (stood : Stood o s n state m g r) (rest : AtRest state t.val) (small : t.val < U64.max)
    (out : tx.Stack.turns_back p.link.mem p.ip.mem state.ifaceState.stack destination = ok false) : ¬ StaysHere s r t.val
        (ipAddrOf destination) := by
  have reached := stood.with_.reached
  obtain ⟨_, _, _, _, _, st, at_⟩ := reached.ipRel.1
  have run : ControlRun s.ip (ipStart s) r.ipLog st := by
    unfold ipStart
    rw [stood.with_.holds.ip, stood.with_.records.ipLog]
    exact (at_.control.reasons reached.covered).control.any_start
  intro stays
  have keeps := stays.in_run run
  rw [stood.with_.holds.ip, ← stood.medium, ipAddrOf_eq] at keeps
  exact (stood.lower rest).leaves reached at_.routedAt rfl small out keeps

/-- So for a packet that the stack does not keep because of one of its addresses, from an address of the host. -/
theorem Stood.apart_leaves (stood : Stood o s n state m g r) (rest : AtRest state t.val) (small : t.val < U64.max)
    (apart : Apart state.ifaceState.stack source destination) {view : IpHostView}
    (reads : IpReads (StackEffect.Tx.ipMem p.ip) state.ifaceState.stack.ip view) (own : view.takesLocal source = true) :
    ¬ StaysHere s r t.val (ipAddrOf destination) := by
  refine stood.sent_out rest small (apart.resolve_right fun foreign => ?_)
  obtain ⟨_, _, _, _, _, _, at_⟩ := stood.with_.reached.ipRel.1
  exact absurd (own.symm.trans (Library.ok_inj (((at_.inv.routed.admission_reads reads).takes_local_run _).symm.trans foreign)))
      nofun

/-- At rest, the oldest datagram of a slot leaves the host, or names an IPv6 source under test. -/
theorem Stood.datagram_leaves (stood : Stood o s n state m g r) (rest : AtRest state t.val) (small : t.val < U64.max)
    {slot : Usize} {x : Nat × Datagram} {others : List (Nat × Datagram)} (head : waiting r slot = x :: others) :
    ¬ StaysHere s r t.val (ipAddrOf x.2.to_.remote.address) ∨
      (∃ octets, x.2.to_.remote.address = .V6 octets) ∧ ∀ own : U128, x.2.source = .V6 (core.num.U128.to_be_bytes own) →
        own ≠ 0#u128 → UnderTest state.ifaceState.stack own :=
  ((stood.with_.datagram_path_waits stood.datagramPaths rest head).leaves.now stood.with_.reached.ipRel.1
    (stood.routes_now rest small)).imp_left (stood.sent_out rest small)

#print axioms GoesTo.leaves
#print axioms Stood.apart_leaves

end StackAccept
