import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingQuietPull

/-! # A finite run of `Udp.pull` while cold wildcards wait for a lookup: the trace

`ColdWildcardPullReadMove` is one native pull: its answer, the send the answer
reports, the failed wildcard that takes the report slot next, and the whole
history at the state it left. A pull with nothing owed is
`ColdWildcardResolvingPullMove`. `ColdWildcardPullAllTrace` puts the
pulls in order. With no lookup it is the ordinary or owing stage. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

/-- The native UDP state with everything the resolving stage says about it. -/
structure ColdWildcardPullAt (UM U P Rows Addr : Type) where
  table : ColdWildcardManyAt UM U P Rows Addr
  lookups : ColdWildcardLookups
  log : List ColdWildcardLookupEvent

/-- The history at that state. -/
def ColdWildcardPullAt.history {UM U P Rows Addr : Type} (a : ColdWildcardPullAt UM U P Rows Addr) :
    ColdWildcardResolvingHistory :=
  ⟨⟨⟨a.table.l, a.table.h, a.table.wcLog⟩, a.table.tracked, a.table.refusal⟩, a.lookups, a.log⟩

/-- The native state `u` with `history`. -/
def ColdWildcardResolvingHistory.pullAt {UM U P Rows Addr : Type} (history : ColdWildcardResolvingHistory)
    (u : Udp UM U P Rows Addr) (q : RunWithConfig) (tagged : List (Usize × Udp.Host.PendingSend)) :
    ColdWildcardPullAt UM U P Rows Addr :=
  ⟨⟨u, history.base.events.ordinary, history.base.events.pulls, q, tagged, history.base.tracked,
    history.base.refusal, history.base.events.wildcards⟩, history.lookups, history.log⟩

/-- One native pull: the answer, the send it reports, the wildcard whose failed
lookup `hop` takes the report slot in the same call, and the state it left. -/
structure ColdWildcardPullRead (UM U P Rows Addr : Type) where
  answer : layer.Pulled Ab
  source : ColdWildcardPullSource
  refilled : Option (ColdWildcardOccurrence × U64)
  after : Udp UM U P Rows Addr

/-- What the wildcard log gains. -/
def ColdWildcardPullRead.logItems {UM U P Rows Addr : Type}
    (r : ColdWildcardPullRead UM U P Rows Addr) : List ColdWildcardEvent :=
  r.source.logItems ++ r.refilled.toList.map fun w => .unsentRefusal w.1 .AddressUnreachable6

/-- What the lookup log gains. -/
def ColdWildcardPullRead.lookupItems {UM U P Rows Addr : Type}
    (r : ColdWildcardPullRead UM U P Rows Addr) : List ColdWildcardLookupEvent :=
  r.refilled.toList.map fun w => .refused w.1 w.2

/-- The wildcards that leave their queues. -/
def ColdWildcardPullRead.leaves {UM U P Rows Addr : Type}
    (r : ColdWildcardPullRead UM U P Rows Addr) : List ColdWildcardOccurrence :=
  r.source.leaves.toList ++ r.refilled.toList.map (·.1)

section ResolvingPullTrace

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "At'" => ColdWildcardPullAt UM U P Rows Addr
local notation "Read'" => ColdWildcardPullRead UM U P Rows Addr
private abbrev uRowsTa (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- `a` is a state of the resolving table. -/
structure ColdWildcardPullAt.Table (mem : memory.Memory UM U P Rows Addr) (c₀ : Cfg)
    (facts₀ : Udp.Host.Facts) (n : Usize) (a : At') : Prop where
  logged : ColdWildcardLookupsLogged a.table.tracked a.lookups a.log
  state : a.table.Resolving mem c₀ facts₀ n a.lookups

/-- One pull takes `a` to the next state. -/
inductive ColdWildcardPullReadMove (mem : memory.Memory UM U P Rows Addr) (c₀ : Cfg)
    (facts₀ : Udp.Host.Facts) (n : Usize) (a : At') : Read' → At' → Prop where
  /-- No SEND error was owed: nothing left, or one head that can never go. -/
  | free {p : layer.Pulled Ab} {b : ColdWildcardManyAt UM U P Rows Addr} {lookups : ColdWildcardLookups}
      {source : ColdWildcardPullSource} (free : a.table.u.send_error = none) (noRefusal : a.table.refusal = none)
      (move : ColdWildcardResolvingPullMove mem c₀ n a.table a.lookups p b lookups source)
      (after : b.refusal = none) :
      ColdWildcardPullReadMove mem c₀ facts₀ n a ⟨p, source, none, b.u⟩ ⟨b, lookups, a.log⟩
  /-- The owed report is handed up, and no lookup had failed. -/
  | reported (u' : UdpState) (why : Nr) (l₁ : List RetainedUdpEvent) (h₁ : List UdpPullHistoryItem)
      (q₁ : RunWithConfig) (wcLog₁ : List ColdWildcardEvent) (owed : a.table.u.send_error = some why)
      (taken : ColdWildcardOwedTaken c₀ facts₀ n a.table.u a.table.l a.table.h a.table.q a.table.wcLog why
        (.Up (.IpResult (some a.table.u.send_error_at) (.Refused why))) a.table.refusal l₁ h₁ q₁ wcLog₁)
      (noneFailed : NoFailedLookupBelow mem a.table.u.rows n.val)
      (frame : u' = { a.table.u with send_error := none }) :
      ColdWildcardPullReadMove mem c₀ facts₀ n a
        ⟨.Up (.IpResult (some a.table.u.send_error_at) (.Refused why)), .ofOwed a.table.refusal, none, u'⟩
        { a with table := { a.table with u := u', l := l₁, h := h₁, q := q₁, refusal := none, wcLog := wcLog₁ } }
  /-- The report is handed up, and the wildcard `occ`, first on the first row
  whose lookup had failed, leaves its queue and fills the slot again. -/
  | reportedWildcard (u' : UdpState) (why : Nr) (l₁ : List RetainedUdpEvent) (h₁ : List UdpPullHistoryItem)
      (q₁ : RunWithConfig) (wcLog₁ : List ColdWildcardEvent) (before after : List ColdWildcardTracked)
      (occ : ColdWildcardOccurrence) (phase : ColdWildcardPhase) (hop : U64)
      (owed : a.table.u.send_error = some why)
      (taken : ColdWildcardOwedTaken c₀ facts₀ n a.table.u a.table.l a.table.h a.table.q a.table.wcLog why
        (.Up (.IpResult (some a.table.u.send_error_at) (.Refused why))) a.table.refusal l₁ h₁ q₁ wcLog₁)
      (split : a.table.tracked = before ++ ⟨occ, 0, phase⟩ :: after) (was : a.lookups occ.slot = .failed hop)
      (first : NoFailedLookupBelow mem a.table.u.rows occ.slot.val)
      (left : ColdWildcardHeadLeft mem a.table.u.rows u'.rows occ)
      (frame : u' = { a.table.u with
        rows := u'.rows, send_error := some .AddressUnreachable6, send_error_at := occ.slot }) :
      ColdWildcardPullReadMove mem c₀ facts₀ n a
        ⟨.Up (.IpResult (some a.table.u.send_error_at) (.Refused why)), .ofOwed a.table.refusal, some (occ, hop), u'⟩
        { table := { a.table with
            u := u', l := l₁, h := h₁, q := q₁, tracked := (before ++ after).map (·.behindHead occ.slot)
            refusal := some (occ, .AddressUnreachable6)
            wcLog := wcLog₁ ++ [.unsentRefusal occ .AddressUnreachable6] }
          lookups := a.lookups.set occ.slot .none, log := a.log ++ [.refused occ hop] }
  /-- The report is handed up, and row `i`, the first whose lookup had failed,
  loses its first entry, the ordinary `packet`, and fills the slot again. -/
  | reportedOrdinary (u' : UdpState) (why : Nr) (l₁ : List RetainedUdpEvent) (h₁ : List UdpPullHistoryItem)
      (q₁ : RunWithConfig) (wcLog₁ : List ColdWildcardEvent) (i : Usize) (packet : Udp.Host.PendingSend)
      (token : Nat) (earlier later : List (Usize × Udp.Host.PendingSend))
      (owed : a.table.u.send_error = some why)
      (taken : ColdWildcardOwedTaken c₀ facts₀ n a.table.u a.table.l a.table.h a.table.q a.table.wcLog why
        (.Up (.IpResult (some a.table.u.send_error_at) (.Refused why))) a.table.refusal l₁ h₁ q₁ wcLog₁)
      (inside : i.val < n.val) (first : NoFailedLookupBelow mem a.table.u.rows i.val)
      (untracked : coldWildcardAt a.table.tracked i 0 = false)
      (split : a.table.tagged = earlier ++ (i, packet) :: later) (head : pendingAtRow i earlier = [])
      (failed : packet.resolution = .failed token)
      (other : ∀ j, j ≠ i → (uRowsTa mem).row u'.rows j = (uRowsTa mem).row a.table.u.rows j)
      (frame : u' = { a.table.u with
        rows := u'.rows, send_error := some .AddressUnreachable6, send_error_at := i }) :
      ColdWildcardPullReadMove mem c₀ facts₀ n a
        ⟨.Up (.IpResult (some a.table.u.send_error_at) (.Refused why)), .ofOwed a.table.refusal, none, u'⟩
        { a with table := {
            u := u', l := l₁ ++ [coldWildcardRefillEvent], h := h₁
            q := coldWildcardLookupRefused q₁ (earlier ++ later), tagged := earlier ++ later
            tracked := a.table.tracked.map (·.behindHead i), refusal := none, wcLog := wcLog₁ } }

/-- The pulls of a run in order. Every state after a pull is a state of the
resolving table. -/
inductive ColdWildcardPullAllTrace (mem : memory.Memory UM U P Rows Addr) (c₀ : Cfg)
    (facts₀ : Udp.Host.Facts) (n : Usize) (now : U64) : At' → List Read' → At' → Prop where
  | done (a : At') : ColdWildcardPullAllTrace mem c₀ facts₀ n now a [] a
  | step {a mid b : At'} {read : Read'} {rest : List Read'}
      (run : (udpLayerTakes mem).pull a.table.u now = ok (read.answer, read.after))
      (reached : mid.table.u = read.after) (move : ColdWildcardPullReadMove mem c₀ facts₀ n a read mid) (state : mid.Table mem c₀ facts₀ n)
      (tail : ColdWildcardPullAllTrace mem c₀ facts₀ n now mid rest b) :
      ColdWildcardPullAllTrace mem c₀ facts₀ n now a (read :: rest) b

end ResolvingPullTrace

end StackGlue.Poll
