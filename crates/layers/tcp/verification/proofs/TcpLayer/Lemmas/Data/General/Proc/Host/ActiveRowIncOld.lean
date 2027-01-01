import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Close.Reports
import TcpLayer.Lemmas.Data.General.UrgentReport
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerTopDataGeneralGo

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- The fields set and preserved when the row reports urgent data. -/
structure UrgentSet (before after : conn.Reports) (n : Nat) : Prop where
  pending : after.pending = true
  close_kept : after.close = before.close
  icmp_kept : after.icmp = before.icmp
  r1_kept : after.r1 = before.r1
  abandoned_kept : after.abandoned = before.abandoned
  urgent : after.urgent = true
  remaining : after.urgent_remaining.val = n

theorem UrgentSet.of_reports {before after : conn.Reports} {n : Nat}
    (h : after = { before with
      pending := true, urgent := true, urgent_remaining := after.urgent_remaining })
    (remaining : after.urgent_remaining.val = n) : UrgentSet before after n where
  pending := (congrArg conn.Reports.pending h).trans rfl
  close_kept := (congrArg conn.Reports.close h).trans rfl
  icmp_kept := (congrArg conn.Reports.icmp h).trans rfl
  r1_kept := (congrArg conn.Reports.r1 h).trans rfl
  abandoned_kept := (congrArg conn.Reports.abandoned h).trans rfl
  urgent := (congrArg conn.Reports.urgent h).trans rfl
  remaining := remaining

end TcpLayerTopDataGeneralGo

namespace TcpLayerTopDataGeneralProcHost

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerArrive (ok_inj)

/-! # The `.process` step, host side (`TcpLayerTopDataGeneralProcHost`)

`arrive_process_step_rel`: a `.process` arrival on the row in slot `at_`
(any state with a four-tuple but TIME-WAIT) logs `procEv nm inc.pair x m` and
then internal events of `nm` at the call's clock, and leaves the row `row'`
(not CLOSED, not LISTEN). Given the new logs' `HostReads` (`hR'`, with the
record's last log `inc'`) and every per-slot clause at slot `at_` for `row'`
(`ProcRowOk`), `TcpTopRel` holds after the events, every event is at the
call's clock, and no deadline is missed (`OnTime`), provided the record's own
ACK deadlines hold after it (`hack'`).

The step moves every other slot, the host queue, the clock and `Kept`
itself; it reads nothing of the row's state, so the handshake, data and close
phases all use it. An urgent report updates the actual row's urgent slot
and the corresponding entry in the pending-report log.
-/

/-- Two logs that follow the same earlier logs start the same way when one is
reopened: only `nextStart` can make a log reopened. -/
theorem linked_last_reopened {M : Type} :
    ∀ (before : Option (Conn M)) (xs : List (Conn M)) (a b : Conn M),
      Linked before (xs ++ [a]) → Linked before (xs ++ [b]) → xs ≠ [] →
      b.start = .reopened → a.start = .reopened
  | _, [], _, _, _, _, hne, _ => absurd rfl hne
  | bf, [c], a, b, ha, hb, _, hs => by
    have ha' : Follows bf c a := ha.1
    have hb' : Follows bf c b := hb.1
    rcases ha'.2.1 with h | ⟨hl, hf⟩
    · rcases hb'.2.1 with h' | ⟨_, hf'⟩
      · rw [h, ← h', hs]
      · rw [hs] at hf'; cases hf'
    · rcases hb'.2.1 with h' | ⟨_, hf'⟩
      · rw [← h', hs] at hl; cases hl
      · rw [hs] at hf'; cases hf'
  | bf, c :: d :: t, a, b, ha, hb, _, hs =>
    linked_last_reopened (some c) (d :: t) a b ha.2 hb.2 (by simp) hs

variable {M Bf Rn Rw Ow : Type}

/-- A live row's last log matches it (`RowsInv.slot_wf`). -/
theorem activeRowInc_old
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    {i : Usize} {r0 : conn.Conn Bf Rn} {inc0 : Inc Msg}
    (hs : SlotSome mem s i r0) (hne : r0.state ≠ .Closed)
    (hgl : (cs (slotRecordId i r0)).getLast? = some inc0) :
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i r0) r0 inc0 := by
  have hwf := hRows.slot_wf i r0 hs
  cases hst : r0.state with
  | Closed => exact absurd hst hne
  | Listen =>
    obtain ⟨_, inc1, hgl1, hm1, _⟩ := hwf.listener hst
    rw [hgl1] at hgl; obtain rfl := Option.some.inj hgl; exact hm1
  | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck
  | TimeWait =>
    have hft_i : HasFourTuple r0.state := by rw [hst]; trivial
    obtain ⟨inc1, hgl1, hm1, _⟩ := (hwf.connected hft_i).matched
    rw [hgl1] at hgl
    obtain rfl := Option.some.inj hgl
    exact hm1

theorem row_pending_urgent_membership {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    {n : Nat} (hclose : row'.reports.close = row.reports.close)
    (hicmp : row'.reports.icmp = row.reports.icmp) (hr1 : row'.reports.r1 = row.reports.r1)
    (habandoned : row'.reports.abandoned = row.reports.abandoned)
    (hu : row'.reports.urgent = true) (hn : row'.reports.urgent_remaining.val = n) (r : Report) :
    r ∈ rowPendingReports row' ↔
      r = .urgent n ∨ (r ∈ rowPendingReports row ∧ ∀ k, r ≠ .urgent k) := by
  unfold rowPendingReports
  rw [hclose, hicmp, hr1, habandoned, hu, hn]
  by_cases hur : ∃ k, r = .urgent k
  · obtain ⟨k, rfl⟩ := hur
    cases hcl : row.reports.close <;> cases hi : row.reports.icmp.active <;>
      cases hr : row.reports.r1 <;> simp [hcl, hi, hr, List.mem_append]
  · have hne (k : Nat) : r ≠ .urgent k := fun he => hur ⟨k, he⟩
    cases close : row.reports.close <;> cases icmp : row.reports.icmp.active <;>
      cases r1 : row.reports.r1 <;> cases urgent : row.reports.urgent <;>
      simp [close, icmp, r1, urgent, List.mem_append, hne]

open TcpLayerTopDataGeneralUrgentReport in
/-- A record's urgent report takes the place of its earlier one in the queue. -/
theorem reports_after_urgent {row row' : conn.Conn Bf Rn} {nm n : Nat} {prs : List (Nat × Report)} (once : prs.Nodup)
    (held : ∀ r, (nm, r) ∈ prs ↔ r ∈ rowPendingReports row)
    (after : ∀ r, r ∈ rowPendingReports row' ↔
      r = .urgent n ∨ (r ∈ rowPendingReports row ∧ ∀ k, r ≠ .urgent k)) :
    (upsertReport prs nm (.urgent n)).Nodup ∧
      ∀ a r, (a, r) ∈ upsertReport prs nm (.urgent n) ↔
        ((a, r) ∈ prs ∧ a ≠ nm) ∨ (a = nm ∧ r ∈ rowPendingReports row') := by
  obtain ⟨once', mem⟩ := upsertReport_urgent_spec nm n prs once fun k k' first second =>
    Report.urgent.inj (TcpLayerTopCloseReports.rowPendingReports_sameSlot_eq row ((held _).mp first) ((held _).mp second) rfl)
  refine ⟨once', fun a r => ?_⟩
  rw [mem, after, ← held]
  by_cases same : a = nm
  · subst same; simp [IsUrgentOf]
  · simp [IsUrgentOf, same]

theorem matched_reports_after_urgent
    {mem : memory.Memory M Bf Rn Rw Ow} {s s' : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {row row' : conn.Conn Bf Rn} {nm n : Nat} {prs : List (Nat × Report)}
    (hslot : SlotSome mem s at_ row) (hslot' : SlotSome mem s' at_ row')
    (hnm : slotRecordId at_ row = nm) (hnm' : slotRecordId at_ row' = nm)
    (hother : ∀ i (r : conn.Conn Bf Rn), i ≠ at_ → slotRecordId i r ≠ nm)
    (hforward : ∀ i r, SlotSome mem s i r → (i = at_ ∧ r = row) ∨ (i ≠ at_ ∧ SlotSome mem s' i r))
    (hback : ∀ i r, SlotSome mem s' i r → (i = at_ ∧ r = row') ∨ (i ≠ at_ ∧ SlotSome mem s i r))
    (hnd : prs.Nodup)
    (hold : ∀ a r, (a, r) ∈ prs ↔
      ∃ i b, SlotSome mem s i b ∧ slotRecordId i b = a ∧ r ∈ rowPendingReports b)
    (hrow : ∀ r, r ∈ rowPendingReports row' ↔
      r = .urgent n ∨ (r ∈ rowPendingReports row ∧ ∀ k, r ≠ .urgent k)) :
    (upsertReport prs nm (.urgent n)).Nodup ∧
    ∀ a r, (a, r) ∈ upsertReport prs nm (.urgent n) ↔
      ∃ i b, SlotSome mem s' i b ∧ slotRecordId i b = a ∧ r ∈ rowPendingReports b := by
  obtain ⟨once, mem⟩ := reports_after_urgent hnd (fun r => (hold nm r).trans
    ⟨fun ⟨i, b, found, id_, there⟩ => by
      rcases hforward i b found with ⟨rfl, rfl⟩ | ⟨other, -⟩
      · exact there
      · exact (hother i b other id_).elim,
    fun there => ⟨at_, row, hslot, hnm, there⟩⟩) hrow
  refine ⟨once, fun a r => (mem a r).trans ⟨?_, ?_⟩⟩
  · rintro (⟨old, other⟩ | ⟨rfl, there⟩)
    · obtain ⟨i, b, found, id_, there⟩ := (hold a r).mp old
      rcases hforward i b found with ⟨rfl, rfl⟩ | ⟨-, found⟩
      · exact (other (id_.symm.trans hnm)).elim
      · exact ⟨i, b, found, id_, there⟩
    · exact ⟨at_, row', hslot', hnm', there⟩
  · rintro ⟨i, b, found, id_, there⟩
    rcases hback i b found with ⟨rfl, rfl⟩ | ⟨other, found⟩
    · exact .inr ⟨id_.symm.trans hnm', there⟩
    · exact .inl ⟨(hold a r).mpr ⟨i, b, found, id_, there⟩, fun same => hother i b other (id_.trans same)⟩

end TcpLayerTopDataGeneralProcHost
