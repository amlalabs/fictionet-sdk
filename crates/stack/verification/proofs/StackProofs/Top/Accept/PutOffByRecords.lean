import LinkLayer.Top.BareWaits
import LinkLayer.Top.StillAsks
import LinkLayer.Top.WaitsOnRecord
import StackProofs.Top.Accept.AtRestLower
import StackProofs.Top.Accept.CrossedLowerLeftOut
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Glue.HopWaits
import StackProofs.Top.Glue.PollPublicLinkPrepared

/-! # What IP put off waits by the records

IP waits only on Ethernet, and for a hop it names. In a stack at rest Link asks for that IPv4 hop, or may not ask for it
yet (`put_off_waits4`): the hop waits in Link's table (`PutOffWaits`), and the record of Link says why (`still_asked`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop IpLayerWire LinkLayerForm LinkLayerState LinkLayerTop

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p}
  {g : Program} {r : Records} {t : U64}

theorem put_off_named (stood : Stood o s n state m g r) : ¬ PutOffUnnamed state.ifaceState.stack.ip :=
  stood.link.putOff.named

theorem put_off_bare (stood : Stood o s n state m g r) (bare : s.medium = .Ip) :
    ∀ hop, ¬ PutOff state.ifaceState.stack.ip t hop := fun _ put => by
  cases bare.symm.trans (stood.with_.holds.medium.trans (stood.link.putOff.ethernet put))

/-- While a lookup of the stack's Link waits, the log says why. -/
private theorem wait_recorded (reached : PublicReached p state m)
    (ethernet : m.base.medium = .Ethernet) (late : state.ifaceState.stack.last_now.val ≤ t.val) {address : U32}
    (waits : Waits4 state.ifaceState.stack.link address t) :
    ∃ cs, Machines.Rfc.Runs (· = linkConfigInit m.base.linkCfg) (LinkConfigStep m.base.linkCfg) m.linkLog cs ∧
      WaitRecorded state.ifaceState.stack.link.neighbours.val.length cs.state (bytes4 address) t.val := by
  obtain ⟨_, early, stage, record⟩ := reached.arp_stage ethernet
  rw [m.base.linkClock_stage, ethernet] at stage
  by_cases ipv6 : 1280 ≤ m.base.mtu.val
  · rw [configuredLinkStage_ethernet ipv6] at stage
    exact stage.1.wait_recorded m.base.linkHold (early.trans late) record (waits.of_rows rfl)
  · rw [configuredLinkStage_disabledV6 ipv6] at stage
    exact stage.1.wait_recorded m.base.linkHold (early.trans late) record (waits.of_rows rfl)

private theorem rows_due (reached : PublicReached p state m) : RowsDue state.ifaceState.stack.link := by
  cases ethernet : m.base.medium with
  | Ip => exact (reached.lower.bare_link (reached.lower.medium.trans ethernet)).quiet.rows_due
  | Ethernet =>
    obtain ⟨_, _, stage, _⟩ := reached.arp_stage ethernet
    have related : LinkRelated m.base _ := ⟨_, _, m.base.linkClock.at_target stage⟩
    rw [m.base.ethernet_atTarget ethernet] at related
    have due := (related.ethernet ethernet).rows_due
    exact due

/-- A lookup that waits at the time of the rest waits by Link's record. -/
theorem waits_by_record (stood : Stood o s n state m g r) (rest : AtRest state t.val) {address : U32}
    (waits : Waits4 state.ifaceState.stack.link address t) :
    LinkWaits s r (bytes4 address) ∨ NoRequestYet s r t.val (bytes4 address) := by
  have ⟨reached, holds⟩ := And.intro stood.with_.reached stood.with_.holds
  cases medium : m.base.medium with
  | Ip => exact ((reached.lower.bare_link (reached.lower.medium.trans medium)).quiet.not_waits waits).elim
  | Ethernet =>
    obtain ⟨q, runs, asked | ⟨noPair, kept⟩⟩ := reached.linkNow holds stood.starts stood.with_.records
      (P := (WaitRecorded _ · _ t.val)) (wait_recorded reached medium rest.clock waits) fun _ _ => id
    · exact .inl ⟨q, runs, .inl asked⟩
    · exact .inr (.inl ⟨by rw [← four_octets]; rfl, q, runs, fun entry there same => (noPair entry there same).elim,
        kept.imp_right stood.sizes.neighbours.ge.trans⟩)

/-- A hop Link still asks for has a lookup that waits at rest. -/
theorem still_asked_waits (stood : Stood o s n state m g r) (rest : AtRest state t.val) {address : U32}
    (asks : StillAsks state.ifaceState.stack.link address t) :
    Waits4 state.ifaceState.stack.link address t := by
  have reached := stood.with_.reached
  rcases asks with none_ | owed
  · exact none_.waits (reached.lower.ready.linkClock.trans rest.clock)
  · obtain ⟨_, _, wakes, past, -⟩ := rest.lower_layers reached stood.with_.table.ready
    have due := rows_due reached
    have free : state.ifaceState.stack.link.deferred ≠ .At state.ifaceState.stack.link.now := by
      rw [stood.link.called.never_deferred]; exact nofun
    exact owed.waits due free wakes (past.resolve_left (owed.wakes due free wakes).ne)

/-- So does one that Link still asks for. -/
theorem still_asked (stood : Stood o s n state m g r) (rest : AtRest state t.val) {address : U32}
    (asks : StillAsks state.ifaceState.stack.link address t) :
    LinkWaits s r (bytes4 address) ∨ NoRequestYet s r t.val (bytes4 address) :=
  waits_by_record stood rest (still_asked_waits stood rest asks)

theorem put_off_waits4 (stood : Stood o s n state m g r) (rest : AtRest state t.val)
    {hop : Std.Array U8 4#usize} (put : PutOff state.ifaceState.stack.ip t (addrOf (.V4 hop))) :
    LinkWaits s r (addrOf (.V4 hop)) ∨ NoRequestYet s r t.val (addrOf (.V4 hop)) := by
  rw [show addrOf (.V4 hop) = bytes4 (core.num.U32.from_be_bytes hop) from
    (u32_from_be_bytes_wire hop).symm.trans (four_octets _)]
  rcases stood.link.putOff.waits not_false hop t put with waits | ⟨owed, -⟩
  · exact waits_by_record stood rest (waits.waits (stood.with_.reached.lower.ready.linkClock.trans rest.clock))
  · exact still_asked stood rest (.inr owed)

#print axioms put_off_named
#print axioms put_off_bare
#print axioms still_asked
#print axioms put_off_waits4

end StackAccept
