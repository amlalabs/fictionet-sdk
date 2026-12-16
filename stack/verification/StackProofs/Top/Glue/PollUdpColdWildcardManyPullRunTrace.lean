import StackProofs.Top.Glue.PollUdpColdWildcardManyPullQuietOutcome
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullOwedOutcome
import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenanceFailedOutcome

/-! # A finite run of `Udp.pull` with any number of queued cold wildcards: the trace

`ColdWildcardManyPullTrace` lists the native answers of a run in order, each with
the send it reports, next to the state of the many-wildcard table between two
pulls. `ColdWildcardManyPullMove` is one pull: which entry left which row, how the
tracked wildcards move up, and what the ordinary run, its history and the wildcard
log gain. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

/-- Which send one answer of `Udp.pull` reports. -/
inductive ColdWildcardPullSource where
  /-- None: the answer is `Nothing`. -/
  | silent
  /-- A send of the ordinary run. -/
  | ordinary
  /-- `occ` was still queued and does not fit. -/
  | queued (occ : ColdWildcardOccurrence)
  /-- `occ` had left its queue, and IP refused it with `why`. -/
  | unsent (occ : ColdWildcardOccurrence) (why : fictionet_interface_datagrams.SendRefusal)

/-- The send whose report the `send_error` slot holds. -/
def ColdWildcardPullSource.ofOwed :
    Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal) → ColdWildcardPullSource
  | none => .ordinary
  | some (occ, why) => .unsent occ why

/-- What the ordinary pull history gains from the answer `p`. -/
def ColdWildcardPullSource.ordinaryItems (p : layer.Pulled Ab) :
    ColdWildcardPullSource → List UdpPullHistoryItem
  | .ordinary => pulled p
  | _ => []

/-- What the wildcard log gains. -/
def ColdWildcardPullSource.logItems : ColdWildcardPullSource → List ColdWildcardEvent
  | .unsent occ why => [.drainUnsentRefusal occ why (.IpResult (some occ.slot) (.Refused why))]
  | _ => []

/-- The wildcard that leaves its queue. -/
def ColdWildcardPullSource.leaves : ColdWildcardPullSource → Option ColdWildcardOccurrence
  | .queued occ => some occ
  | _ => none

/-- The answer a source allows. -/
def ColdWildcardPullSource.Answers (p : layer.Pulled Ab) : ColdWildcardPullSource → Prop
  | .silent => p = .Nothing
  | .ordinary => ∃ report, p = .Up report
  | .queued _ => p = .Up (.Sent (.Refused .DoesNotFit))
  | .unsent occ why => p = .Up (.IpResult (some occ.slot) (.Refused why))

/-- The native UDP state with everything the many-wildcard table says about it. -/
structure ColdWildcardManyAt (UM U P Rows Addr : Type) where
  u : Udp UM U P Rows Addr
  l : List RetainedUdpEvent
  h : List UdpPullHistoryItem
  q : RunWithConfig
  tagged : List (Usize × Udp.Host.PendingSend)
  tracked : List ColdWildcardTracked
  refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)
  wcLog : List ColdWildcardEvent

section ColdWildcardManyPullTrace

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem
private abbrev uRowsTr (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- `a` is a state of the many-wildcard table. -/
abbrev ColdWildcardManyAt.Table (mem : memory.Memory UM U P Rows Addr) (c₀ : Cfg)
    (facts₀ : Udp.Host.Facts) (n : Usize) (a : ColdWildcardManyAt UM U P Rows Addr) : Prop :=
  ColdWildcardManyTableState mem c₀ facts₀ n a.u a.l a.h a.q a.tagged a.tracked a.refusal a.wcLog

/-- One pull takes `a` to `b` with the answer `p`, the report of a send of `source`. -/
inductive ColdWildcardManyPullMove (mem : memory.Memory UM U P Rows Addr) (c₀ : Cfg)
    (facts₀ : Udp.Host.Facts) (n : Usize) (now : U64) (a : ColdWildcardManyAt UM U P Rows Addr)
    (p : layer.Pulled Ab) : ColdWildcardManyAt UM U P Rows Addr → ColdWildcardPullSource → Prop where
  /-- Every entry stays queued. -/
  | quiet (u' : UdpState) (free : a.u.send_error = none) (noRefusal : a.refusal = none)
      (answer : p = .Nothing) (frame : UdpPullFrame a.u u')
      (rows : ∀ i, i.val < n.val → UdpRowKept mem a.u.rows u'.rows i) :
      ColdWildcardManyPullMove mem c₀ facts₀ n now a p
        { a with u := u', tracked := a.tracked.map (·.settled) } .silent
  /-- The ordinary `packet`, first on row `i`, can never go. -/
  | ordinaryRefused (u' s1 : UdpState) (i : Usize)
      (earlier later : List (Usize × Udp.Host.PendingSend)) (packet : Udp.Host.PendingSend)
      (why : Udp.Host.SendRefusal) (q' : RunWithConfig)
      (free : a.u.send_error = none) (noRefusal : a.refusal = none)
      (answer : (p = .Up (.Sent (.Refused .DoesNotFit)) ∧ why = .doesNotFit) ∨
        (p = .Up (.Sent (.Refused .SourceNotLocal)) ∧ why = .sourceNotLocal))
      (select : UdpSelectRun mem n a.u now s1 (some i))
      (split : a.tagged = earlier ++ (i, packet) :: later) (first : pendingAtRow i earlier = [])
      (behind : ∀ t ∈ a.tracked, t.occ.slot = i → 0 < t.pos)
      (dropped : ColdWildcardHeadDropped mem (cfgWithLive c₀ a.q.live) a.u u' n i fun pay m =>
        RetainedSendOf (cfgWithLive c₀ a.q.live) a.q.res.udp.host.ports a.q.res.udp.host.bootstrap
          pay m packet)
      (live : q'.live = a.q.live) (host : q'.res.udp.host = a.q.res.udp.host) :
      ColdWildcardManyPullMove mem c₀ facts₀ n now a p
        { a with
          u := u', q := q', tagged := earlier ++ later
          l := a.l ++ [coldWildcardOrdinaryRefusal c₀ a.q packet why], h := a.h ++ pulled p
          tracked := a.tracked.map fun t => t.settled.afterHead (cfgWithLive c₀ a.q.live) i } .ordinary
  /-- The tracked wildcard `t`, first on its row, does not fit. -/
  | wildcardRefused (u' s1 : UdpState) (t : ColdWildcardTracked) (before after : List ColdWildcardTracked)
      (free : a.u.send_error = none) (noRefusal : a.refusal = none)
      (answer : p = .Up (.Sent (.Refused .DoesNotFit)))
      (select : UdpSelectRun mem n a.u now s1 (some t.occ.slot))
      (split : a.tracked = before ++ t :: after) (head : t.pos = 0)
      (others : ∀ w ∈ before, w.occ.slot ≠ t.occ.slot)
      (behind : ∀ w ∈ after, w.occ.slot = t.occ.slot → 0 < w.pos)
      (unfit : ∀ len : Usize, len.val = t.occ.payload.length →
        fits_family t.occ.remote len a.u.size4_max a.u.size6_max = ok false)
      (dropped : ColdWildcardHeadDropped mem (cfgWithLive c₀ a.q.live) a.u u' n t.occ.slot
        fun pay m => ∃ check, t.settled.phase.queuedCheck = some check ∧
          ColdWildcardEntryMatch t.occ check pay m) :
      ColdWildcardManyPullMove mem c₀ facts₀ n now a p
        { a with
          u := u'
          tracked := (before ++ after).map fun w =>
            w.settled.afterHead (cfgWithLive c₀ a.q.live) t.occ.slot } (.queued t.occ)
  /-- The report in the `send_error` slot is handed up, and no lookup had failed. -/
  | reported (u' : UdpState) (why : Nr) (l₁ : List RetainedUdpEvent) (h₁ : List UdpPullHistoryItem)
      (q₁ : RunWithConfig) (wcLog₁ : List ColdWildcardEvent)
      (owed : a.u.send_error = some why)
      (answer : p = .Up (.IpResult (some a.u.send_error_at) (.Refused why)))
      (taken : ColdWildcardOwedTaken c₀ facts₀ n a.u a.l a.h a.q a.wcLog why p a.refusal l₁ h₁ q₁ wcLog₁)
      (noneFailed : NoFailedLookupBelow mem a.u.rows n.val)
      (frame : u' = { a.u with send_error := none }) :
      ColdWildcardManyPullMove mem c₀ facts₀ n now a p
        { a with u := u', l := l₁, h := h₁, q := q₁, refusal := none, wcLog := wcLog₁ }
        (.ofOwed a.refusal)
  /-- The report is handed up, and row `d.slot`, the first whose lookup had failed,
  loses its first entry, the ordinary `packet`, and fills the slot again. -/
  | reportedRefilled (u' : UdpState) (why : Nr) (l₁ : List RetainedUdpEvent)
      (h₁ : List UdpPullHistoryItem) (q₁ : RunWithConfig) (wcLog₁ : List ColdWildcardEvent)
      (d : ColdWildcardManyDrop) (packet : Udp.Host.PendingSend) (token : Nat)
      (earlier later : List (Usize × Udp.Host.PendingSend))
      (owed : a.u.send_error = some why)
      (answer : p = .Up (.IpResult (some a.u.send_error_at) (.Refused why)))
      (taken : ColdWildcardOwedTaken c₀ facts₀ n a.u a.l a.h a.q a.wcLog why p a.refusal l₁ h₁ q₁ wcLog₁)
      (inside : d.slot.val < n.val) (first : NoFailedLookupBelow mem a.u.rows d.slot.val)
      (gone : ColdWildcardDropAt mem a.u.size4_max a.u.size6_max a.u.rows a.tracked d u'.rows
        (a.tracked.map fun t => if t.occ.slot = d.slot then { t with pos := t.pos - 1 } else t))
      (ordinary : d.occ = none)
      (behind : ∀ t ∈ a.tracked, t.occ.slot = d.slot → 0 < t.pos)
      (split : a.tagged = earlier ++ (d.slot, packet) :: later) (head : pendingAtRow d.slot earlier = [])
      (failed : packet.resolution = .failed token)
      (frame : u' = { a.u with
        rows := u'.rows, send_error := some .AddressUnreachable6, send_error_at := d.slot }) :
      ColdWildcardManyPullMove mem c₀ facts₀ n now a p
        { u := u', l := l₁ ++ [coldWildcardRefillEvent], h := h₁
          q := coldWildcardLookupRefused q₁ (earlier ++ later), tagged := earlier ++ later
          tracked := a.tracked.map fun t =>
            if t.occ.slot = d.slot then { t with pos := t.pos - 1 } else t
          refusal := none, wcLog := wcLog₁ }
        (.ofOwed a.refusal)

/-- The pulls of a run in order, from the first state to the last. Every state
after a pull is a state of the many-wildcard table. -/
inductive ColdWildcardManyPullTrace (mem : memory.Memory UM U P Rows Addr) (c₀ : Cfg)
    (facts₀ : Udp.Host.Facts) (n : Usize) (now : U64) :
    ColdWildcardManyAt UM U P Rows Addr → ColdWildcardManyAt UM U P Rows Addr →
    List (layer.Pulled Ab × ColdWildcardPullSource) → Prop where
  | done (a : ColdWildcardManyAt UM U P Rows Addr) : ColdWildcardManyPullTrace mem c₀ facts₀ n now a a []
  | step {a mid b : ColdWildcardManyAt UM U P Rows Addr} {p : layer.Pulled Ab}
      {source : ColdWildcardPullSource} {rest : List (layer.Pulled Ab × ColdWildcardPullSource)}
      (run : (UdpTakes mem).pull a.u now = ok (p, mid.u))
      (move : ColdWildcardManyPullMove mem c₀ facts₀ n now a p mid source)
      (state : mid.Table mem c₀ facts₀ n)
      (tail : ColdWildcardManyPullTrace mem c₀ facts₀ n now mid b rest) :
      ColdWildcardManyPullTrace mem c₀ facts₀ n now a b ((p, source) :: rest)

end ColdWildcardManyPullTrace

end StackGlue.Poll
