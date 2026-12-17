import StackProofs.Top.Glue.PollUdpColdWildcardManySizeFailed

/-! # `Udp.pull` with a SEND error owed and cold wildcards queued: the outcome

The pull hands up what the `send_error` slot holds, then native code looks once
for the next report to put there.

- `ColdWildcardOwedTaken` is the report handed up. A wildcard's is recorded in
  the wildcard log, and the ordinary run and history stay. An ordinary packet's
  is one delivery event and one history item.
- `ColdWildcardOwedRefill` is the slot after it: empty, or filled by the first
  row whose IPv6 lookup failed, which loses its first entry. That entry is always
  an ordinary packet. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

/-- The ordinary run hands `reason` up to the application. -/
def coldWildcardDeliverEvent (reason : StackBoundary.SendRefusal) : RetainedUdpEvent :=
  .configured (.pull (.base (.ordinary (.deliverError reason))))

/-- The ordinary run puts a failed lookup's report in the report slot. -/
def coldWildcardRefillEvent : RetainedUdpEvent :=
  .configured (.pull (.base .refill))

/-- The run after its one owed report is handed up. -/
def coldWildcardDelivered (q : RunWithConfig) : RunWithConfig :=
  { q with res := { q.res with udp := { q.res.udp with
      host := { q.res.udp.host with sent := q.res.udp.host.sent - 1 }, errors := [] } } }

/-- The run after a packet whose lookup failed leaves its queue. `tagged'` are
the packets still queued. -/
def coldWildcardLookupRefused (q : RunWithConfig) (tagged' : List (Usize × Udp.Host.PendingSend)) :
    RunWithConfig :=
  { q with res := coldWildcardRunWith q.res tagged' (q.res.udp.host.sent + 1) [.addressUnreachable6] }

/-- The event of the ordinary run that made it owe `reason`: IP refused a send,
or the lookup of the queued `packet` had failed. -/
inductive ColdWildcardErrorRaised (q q' : RunWithConfig) (reason : StackBoundary.SendRefusal) :
    RetainedUdpEvent → Prop where
  | refusedByIp (errors : q'.res.udp.errors = q.res.udp.errors ++ [reason]) :
      ColdWildcardErrorRaised q q' reason (.configured (.pull (.base (.ordinary (.takeError reason)))))
  | lookupFailed (earlier later : List Udp.Host.PendingSend) (packet : Udp.Host.PendingSend) (token : Nat)
      (queued : q.res.pending = earlier ++ packet :: later) (failed : packet.resolution = .failed token)
      (left : q'.res.pending = earlier ++ later) (status : reason = .addressUnreachable6)
      (free : q.res.udp.errors = []) (errors : q'.res.udp.errors = [reason]) :
      ColdWildcardErrorRaised q q' reason coldWildcardRefillEvent

/-- Where in the run `l` the owed `reason` comes from: `ev` raised it, and it was
owed after every event since. -/
def ColdWildcardOwedOrigin (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (l : List RetainedUdpEvent)
    (q : RunWithConfig) (reason : StackBoundary.SendRefusal) : Prop :=
  ∃ before ev after q₁ q₂, l = before ++ ev :: after ∧
    Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) before q₁ ∧
    RetainedUdpEvent.step facts₀ c₀ q₁ ev q₂ ∧
    ColdWildcardErrorRaised q₁ q₂ reason ev ∧
    Rfc.Runs (· = q₂) (fun a e b => RetainedUdpEvent.step facts₀ c₀ a e b ∧ reason ∈ b.res.udp.errors)
      after q

section ColdWildcardManyPullOwed

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsOwed (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- The report `why` the slot of `u` held, handed up as `p`. The last four
indices are the run, history, run state, and wildcard log after it. -/
inductive ColdWildcardOwedTaken (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (u : UdpState)
    (l : List RetainedUdpEvent) (h : List UdpPullHistoryItem) (q : RunWithConfig)
    (wcLog : List ColdWildcardEvent) (why : Nr) (p : layer.Pulled Ab) :
    Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal) →
    List RetainedUdpEvent → List UdpPullHistoryItem → RunWithConfig → List ColdWildcardEvent → Prop where
  /-- `occ` left its queue unsent earlier. The ordinary run never held it. -/
  | wildcard (occ : ColdWildcardOccurrence) (slot : u.send_error_at = occ.slot)
      (inside : occ.slot.val < n.val) (noErrors : q.res.udp.errors = []) :
      ColdWildcardOwedTaken c₀ facts₀ n u l h q wcLog why p (some (occ, why)) l h q
        (wcLog ++ [.drainUnsentRefusal occ why (.IpResult (some occ.slot) (.Refused why))])
  | ordinary (errors : q.res.udp.errors = [ipSendRefusalOf why])
      (origin : ColdWildcardOwedOrigin c₀ facts₀ l q (ipSendRefusalOf why)) :
      ColdWildcardOwedTaken c₀ facts₀ n u l h q wcLog why p none
        (l ++ [coldWildcardDeliverEvent (ipSendRefusalOf why)]) (h ++ pulled p)
        (coldWildcardDelivered q) wcLog

/-- No row of index below `k` has a failed IPv6 lookup for its first entry. -/
def NoFailedLookupBelow (mem : memory.Memory UM U P Rows Addr) (rows : Rows) (k : Nat) : Prop :=
  ∀ (i : Usize) sock, i.val < k → (uRowsOwed mem).row rows i = ok (some sock) →
    sock.tx.len ≠ 0#usize → sock.wait_v6 ≠ .Failed

/-- The `send_error` slot of `u'`, the state the pull returns on `u`, once the
report `u` owed is handed up. -/
inductive ColdWildcardOwedRefill (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (u u' : UdpState)
    (l : List RetainedUdpEvent) (h : List UdpPullHistoryItem) (q : RunWithConfig)
    (tagged : List (Usize × Udp.Host.PendingSend)) (tracked : List ColdWildcardTracked)
    (wcLog : List ColdWildcardEvent) : Prop where
  | empty (noneFailed : NoFailedLookupBelow mem u.rows n.val)
      (frame : u' = { u with send_error := none })
      (state : ColdWildcardManyTableState mem c₀ facts₀ n u' l h q tagged tracked none wcLog) :
      ColdWildcardOwedRefill mem c₀ facts₀ n u u' l h q tagged tracked wcLog
  /-- Row `d.slot` loses its first entry, the ordinary `packet`. Every tracked
  wildcard stays, and those on that row move down by one. -/
  | lookupFailed (d : ColdWildcardManyDrop) (packet : Udp.Host.PendingSend) (token : Nat)
      (earlier later : List (Usize × Udp.Host.PendingSend))
      (inside : d.slot.val < n.val) (first : NoFailedLookupBelow mem u.rows d.slot.val)
      (gone : ColdWildcardDropAt mem u.size4_max u.size6_max u.rows tracked d u'.rows
        (tracked.map fun t => if t.occ.slot = d.slot then { t with pos := t.pos - 1 } else t))
      (ordinary : d.occ = none)
      (report : d.report = .IpResult (some d.slot) (.Refused .AddressUnreachable6))
      (behind : ∀ t ∈ tracked, t.occ.slot = d.slot → 0 < t.pos)
      (split : tagged = earlier ++ (d.slot, packet) :: later) (head : pendingAtRow d.slot earlier = [])
      (failed : packet.resolution = .failed token)
      (entry : ∃ sock es met pay, (uRowsOwed mem).row u.rows d.slot = ok (some sock) ∧
        View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
          sock.tx (d.entry :: es) met pay ∧
        RetainedSendOf (cfgWithLive c₀ q.live) q.res.udp.host.ports q.res.udp.host.bootstrap pay.val
          d.entry packet)
      (frame : u' = { u with
        rows := u'.rows, send_error := some .AddressUnreachable6, send_error_at := d.slot })
      (state : ColdWildcardManyTableState mem c₀ facts₀ n u' (l ++ [coldWildcardRefillEvent]) h
        (coldWildcardLookupRefused q (earlier ++ later)) (earlier ++ later)
        (tracked.map fun t => if t.occ.slot = d.slot then { t with pos := t.pos - 1 } else t) none wcLog) :
      ColdWildcardOwedRefill mem c₀ facts₀ n u u' l h q tagged tracked wcLog

end ColdWildcardManyPullOwed

end StackGlue.Poll
