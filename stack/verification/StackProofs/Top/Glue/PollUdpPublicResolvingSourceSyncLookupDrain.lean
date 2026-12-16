import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupRows
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupScan

/-! # The state over a whole native drain -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section Drain

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsDn (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Pulls until the slot is empty. What they answered is the report the slot held,
then one for each entry taken, in order. -/
theorem PublicSourceDraining.drain {mem : memory.Memory UM U P Rows Addr} (laws : RowsOk (uRowsDn mem))
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {n : Usize} {s4 : U32} {s6 : U128} {ad : Addr} {u last : UdpState} {now : U64}
    (native : UdpSendErrorDrain mem now u last) {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    (st : PublicSourceDraining mem c₀ facts₀ n s4 s6 ad u l h q tagged entries lookups) {live : UdpLiveCfg}
    (z4 : live.z4 = u.size4_max) (z6 : live.z6 = u.size6_max) (gone : Usize → Nat) :
    ∃ drops entries' lookups' es q' tagged',
      PublicSourceDrain mem now n u gone entries lookups drops last entries' lookups' ∧
      UdpSendErrorDrainReports mem now u last (udpSlotReports u ++ drops.map (·.report)) ∧
      PublicSourceDraining mem c₀ facts₀ n s4 s6 ad last (l ++ es)
        (h ++ PublicUdpLog.model (drops.flatMap (·.log))) q' tagged' entries' lookups' ∧
      q'.live = q.live ∧ ((∀ d ∈ drops, d.occ.isSome) → es = []) ∧
      ∀ d ∈ drops, (∃ token, d.cause = .lookup token) ∨
        d.cause = .size live (udpSlotLimit (live.z4, live.z6) d.entry.remote) := by
  induction native generalizing l h q tagged entries lookups gone with
  | @done u free =>
    refine ⟨[], entries, lookups, [], q, tagged, .done free, ?_, by simpa [PublicUdpLog.model] using st, rfl,
      fun _ => rfl, fun _ no => nomatch no⟩
    unfold udpSlotReports
    rw [free]; exact .done free
  | @step u mid last why had owed once _ ih =>
    obtain ⟨p, run⟩ := pull_once_to_pull mem once
    obtain ⟨rfl, first, entries₁, lookups₁, scan, causes⟩ := st.pull_owed laws owed run (live := live)
      (fun _ => ⟨z4, z6⟩) gone
    obtain ⟨es₁, q₁, tagged₁, st₁, live₁, quiet₁⟩ := (st.slot none).scanned sendFacts scan
    have frame := scan.frame
    obtain ⟨later, entries', lookups', es₂, q₂, tagged₂, rest, reports, st₂, live₂, quiet₂, causes₂⟩ :=
      ih st₁ (z4.trans (by rw [frame])) (z6.trans (by rw [frame])) fun i => gone i + publicSourceGone first i
    refine ⟨first ++ later, entries', lookups', es₁ ++ es₂, q₂, tagged₂, .pull owed run scan rest, ?_, ?_,
      live₂.trans live₁, fun all => ?_, fun d hd => (List.mem_append.mp hd).elim (causes d) (causes₂ d)⟩
    · rw [scan.reports rfl] at reports
      rw [List.map_append, show udpSlotReports u = [udpSlotReport u why] by unfold udpSlotReports; rw [owed]]
      by_cases unfit : u.send_error_at = UNFIT
      · rw [show udpSlotReport u why = .Sent (.Refused .DoesNotFit) by rw [udpSlotReport, ite_eq_left unfit]] at run ⊢
        exact .unfit owed unfit once run reports
      · rw [show udpSlotReport u why = .IpResult (some u.send_error_at) (.Refused why) by
          rw [udpSlotReport, ite_eq_right unfit]] at run ⊢
        exact .ipRefusal owed unfit once run reports
    · rw [List.flatMap_append, PublicUdpLog.model_append, ← List.append_assoc, ← List.append_assoc]
      exact st₂
    · rw [quiet₁ fun d hd => all d (List.mem_append_left _ hd), quiet₂ fun d hd => all d (List.mem_append_right _ hd)]
      rfl

/-- With no failed lookup left, neither the run nor the history owes one. -/
theorem PublicSourceDraining.sound {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
    {n : Usize} {s4 : U32} {s6 : U128} {ad : Addr} {u : UdpState} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    (st : PublicSourceDraining mem c₀ facts₀ n s4 s6 ad u l h q tagged entries lookups)
    (clean : NoFailedLookupBelow mem u.rows n.val) :
    q.res.ReportSlotSound ∧ ∀ i hop, lookups i ≠ .failed hop := by
  have b := st.body
  -- A row one of `tagged` or `entries` names is not empty.
  constructor
  · intro _ packet queued
    rw [← b.queueMap] at queued
    obtain ⟨⟨i, p⟩, he, rfl⟩ := List.mem_map.mp queued
    obtain ⟨inside, sock, read⟩ := b.tagPresent _ he
    have member : p ∈ pendingAtRow i tagged := List.mem_filterMap.mpr ⟨(i, p), he, by simp⟩
    have tails := b.tailsReady i p
    cases front : publicSourceAt entries i 0 with
    | true => rw [tails (by rw [front]; exact member)]; rfl
    | false =>
      rw [front] at tails
      have live : sock.tx.len ≠ 0#usize := fun empty => by
        obtain ⟨es, met, pay, queue⟩ := (b.fifo i sock inside read).tx
        have none_ : es = [] := List.eq_nil_of_length_eq_zero (by rw [← queue.view.len, empty]; rfl)
        subst none_
        have := queue.ordinary
        rw [List.forall₂_nil_left_iff.mp this] at member
        cases member
      have head := b.heads i sock inside read live
      rw [ite_eq_right (by simp [front])] at head
      obtain ⟨p₀, first, status⟩ := head
      cases pend : pendingAtRow i tagged with
      | nil => rw [pend] at member; cases member
      | cons p₁ ps =>
        rw [pend] at first member tails
        obtain rfl := Option.some.inj first
        rcases List.mem_cons.mp member with rfl | tail
        · have wait := clean i sock inside read live
          dsimp only
          generalize sock.wait_v6 = w at status wait
          generalize p.resolution = r at status
          cases status with
          | failed _ => exact (wait rfl).elim
          | _ => rfl
        · rw [tails (by simpa using tail)]; rfl
  · intro i hop failed
    obtain ⟨e, he, slot, pos, _⟩ := b.lookupHead i (by rw [failed]; exact fun no => nomatch no)
    subst slot
    obtain ⟨inside, sock, read⟩ := b.present e he
    obtain ⟨es, met, pay, queue⟩ := (b.fifo _ sock inside read).tx
    obtain ⟨m, get, _⟩ := queue.tracked e he rfl
    have live : sock.tx.len ≠ 0#usize := fun empty => by
      have none_ : es = [] := List.eq_nil_of_length_eq_zero (by rw [← queue.view.len, empty]; rfl)
      rw [none_] at get; cases get
    have head := b.heads _ sock inside read live
    rw [publicSourceAt_iff.mpr ⟨e, he, rfl, pos⟩, failed] at head
    exact clean _ sock inside read live head

end Drain

end StackGlue.Poll
