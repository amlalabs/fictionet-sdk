import StackProofs.Top.Glue.PollUdpPublicResolvingSourceIngressNotice
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupFailed
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupIndex
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupRows
import StackProofs.Top.Glue.PollUdpColdWildcardManyOrdinaryWaitResolutionNative
import StackProofs.Top.Glue.PollUdpColdWildcardResolvingSyncReportReceiptFirst

/-! # The socket layer's `failed_v6` on the public history

The native call tells UDP that the lookup `token` failed, then pulls until UDP
owes no report. UDP's own call marks every row that waits for `token`, and takes
the first entry of the first marked row if no report was owed. Each pull hands up
the report owed and takes the next such entry. So every entry that waited leaves
once, and its report is handed up once, after the one owed before, if any. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec StackEffect

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr

/-- The history after a pull handed up the report `why` owed at `u`. `first` is the
entry the same call took, if any. -/
def PublicSourceHistory.handedUp (history : PublicSourceHistory) (u : UdpState)
    (why : fictionet_interface_datagrams.SendRefusal) (first : List PublicSourceDrop)
    (entries' : List PublicSourceEntry) (lookups' : ColdWildcardLookups) : PublicSourceHistory :=
  history.next (publicSourceDeliverEvents history.refusal why ++ publicSourceRefillEvents first)
    (publicSourceHandedLog (history.refusal.map Prod.fst) why (.IpResult (some u.send_error_at) (.Refused why)) ++
      first.flatMap (·.leftLog))
    entries' (publicSourceRefusalAfter none first) lookups'

/-- The pulls until UDP owes nothing, from the sockets `set`: each native pull, what
it took, and the history after it. `drops` are the entries taken, and `reports` the
answers, both in native order. -/
inductive PublicSourceOwedPulls (udp : sockets.UdpMemory UM UE U P Rows Addr) (c₀ : Cfg) (facts₀ : Udp.Host.Facts)
    (n : Usize) (now : U64) : PublicSourceHistory → Socks → List PublicSourceDrop → List Ab → PublicSourceHistory →
    UdpState → Prop
  | done {history : PublicSourceHistory} {set : Socks} (free : set.udp.udp.send_error = none) :
      PublicSourceOwedPulls udp c₀ facts₀ n now history set [] [] history set.udp.udp
  | pull {history final : PublicSourceHistory} {set : Socks} {mid last : UdpState}
      {why : fictionet_interface_datagrams.SendRefusal} {first later : List PublicSourceDrop} {reports : List Ab}
      {entries' : List PublicSourceEntry} {lookups' : ColdWildcardLookups}
      (owed : set.udp.udp.send_error = some why)
      (run : udpPull udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp now =
        ok (.Up (.IpResult (some set.udp.udp.send_error_at) (.Refused why)), mid))
      (one : PublicSourceOwedPulled udp c₀ facts₀ n history set mid why
        (.Up (.IpResult (some set.udp.udp.send_error_at) (.Refused why))) first entries' lookups')
      (rest : PublicSourceOwedPulls udp c₀ facts₀ n now (history.handedUp set.udp.udp why first entries' lookups')
        { set with udp := { set.udp with udp := mid } } later reports final last) :
      PublicSourceOwedPulls udp c₀ facts₀ n now history set (first ++ later)
        (.IpResult (some set.udp.udp.send_error_at) (.Refused why) :: reports) final last

/-- The history after UDP was told that `token` failed and took `first`. -/
def PublicSourceHistory.lookupLost (history : PublicSourceHistory) (token : U64) (first : List PublicSourceDrop)
    (entries' : List PublicSourceEntry) (lookups' : ColdWildcardLookups) : PublicSourceHistory :=
  history.next (retainedFailedV6 token :: publicSourceRefillEvents first)
    (publicLayerLog [.failed token.val] ++ publicSourceLookupFailures history.entries history.lookups token ++
      first.flatMap (·.leftLog))
    (entries'.map (·.settled)) (publicSourceRefusalAfter history.refusal first) lookups'

/-- What one native `failed_v6` of the socket layer for the lookup `token` did from
`before` to `after`. `failed` are the rows that lost their first entry, in order. -/
structure PublicSourceLookupRefused (udp : sockets.UdpMemory UM UE U P Rows Addr) (c₀ : Cfg) (facts₀ : Udp.Host.Facts)
    (n : Usize) (now token : U64) (history : PublicSourceHistory) (before : Socks) (final : PublicSourceHistory)
    (after : Socks) : Prop where
  /-- The calls, each from the state the one before returned. -/
  calls : ∃ marked rows first entries' lookups' later reports,
    Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6
      udp.fictionet_layer_udpmemoryMemoryInst before.udp.udp now token = ok marked ∧
    PublicSourceFailed udp c₀ facts₀ n history before marked token rows first entries' lookups' ∧
    PublicSourceOwedPulls udp c₀ facts₀ n now (history.lookupLost token first entries' lookups')
      { before with udp := { before.udp with udp := marked } } later reports final after.udp.udp ∧
    /- The report owed before comes first, then one for each entry taken. -/
    reports = udpSlotReports before.udp.udp ++ (first ++ later).map (·.report) ∧
    UdpEntriesNoted udp before.udp after.udp (udpFailureNotes reports) ∧
    after.arrived_changed = (before.arrived_changed || !(udpFailureNotes reports).isEmpty) ∧
    ∃ failed, failed = (first ++ later).map (·.slot) ∧
      /- A row lost its first entry exactly when it held one that waited for `token`, or whose lookup had
      failed while another report was owed. -/
      UdpRowsWhere udp.fictionet_layer_udpmemoryMemoryInst before.udp.udp.rows n (udpLookupLost token) failed ∧
      UdpFailedHeadsGone udp.fictionet_layer_udpmemoryMemoryInst token before.udp.udp after.udp.udp failed
  /-- Nothing is owed at the end, and no row waits for a lookup that failed. -/
  free : after.udp.udp.send_error = none ∧ final.refusal = none ∧ ∀ i hop, final.lookups i ≠ .failed hop
  /-- Every other lookup stays, token included. -/
  lookups : ∀ i, final.lookups i = ((history.lookups i).fail token).drained

variable (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- What a scan for failed lookups does to the lookups, and what it took. -/
private theorem scan_lookups {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
    {n : Usize} {history : PublicSourceHistory} {u u' : UdpState} {set : Socks}
    (at_ : history.OnRows udp c₀ facts₀ n set) {lookups : ColdWildcardLookups}
    (same_ : ∀ i, lookups i = .none ↔ history.lookups i = .none)
    {first : List PublicSourceDrop} {entries' : List PublicSourceEntry} {lookups' : ColdWildcardLookups}
    (scan : PublicSourceScan udp.fictionet_layer_udpmemoryMemoryInst n False u u' (fun _ => 0) history.entries lookups
      first entries' lookups') :
    (∀ i, lookups' i = lookups i ∨ lookups' i = .none ∧ ∃ hop, lookups i = .failed hop) ∧
      ∀ d ∈ first, d.report = udpRefusalReport d.slot .AddressUnreachable6 := by
  cases scan with
  | occupied | nothing => exact ⟨fun _ => .inl rfl, fun _ no => nomatch no⟩
  | took d _ drop limits =>
    obtain ⟨_, _, _, _, _, _, _, _, _, holds, _⟩ := drop.head
    cases cause : d.cause with
    | size => exact (limits _ _ cause).1.elim
    | lookup token =>
      refine ⟨fun i => ?_, fun e he => by
        rw [List.mem_singleton.mp he]; unfold PublicSourceDrop.report; rw [cause]⟩
      by_cases here : i = d.slot
      · subst here
        rw [show lookups.set d.slot .none d.slot = .none from Function.update_self ..]
        rw [cause] at holds
        obtain ⟨_, _, owner⟩ := holds
        cases occ : d.occ with
        | some _ =>
          rw [occ] at owner
          obtain ⟨hop, _, failed⟩ := owner
          exact .inr ⟨rfl, hop, failed⟩
        | none =>
          refine .inl (((same_ d.slot).mpr ?_).symm)
          by_contra some_
          obtain ⟨_, _, _, st⟩ := at_
          obtain ⟨e, he, slot, pos, _⟩ := st.body.lookupHead d.slot some_
          have top := publicSourceAt_iff.mpr ⟨e, he, slot, pos⟩
          rw [← publicSourceOccAt_isSome, ← drop.occ, occ] at top
          cases top
      · exact .inl (Function.update_of_ne here ..)

/-- The pulls until nothing is owed, from any history. -/
private theorem owed_pulls {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
    {n : Usize} {now : U64} (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst) {u last : UdpState}
    (native : UdpSendErrorDrain udp.fictionet_layer_udpmemoryMemoryInst now u last) :
    ∀ {history : PublicSourceHistory} {set : Socks}, set.udp.udp = u → history.OnRows udp c₀ facts₀ n set →
    ∃ drops reports final, PublicSourceOwedPulls udp c₀ facts₀ n now history set drops reports final last ∧
      final.OnRows udp c₀ facts₀ n { set with udp := { set.udp with udp := last } } ∧ history.Grows final ∧
      reports = udpSlotReports u ++ drops.map (·.report) ∧
      UdpSendErrorDrainReports udp.fictionet_layer_udpmemoryMemoryInst now u last reports ∧
      (∀ d ∈ drops, d.report = udpRefusalReport d.slot .AddressUnreachable6) ∧ last.send_error = none ∧
      ∀ i, final.lookups i = history.lookups i ∨ final.lookups i = .none ∧ ∃ hop, history.lookups i = .failed hop := by
  induction native with
  | @done u free =>
    rintro history set rfl at_
    refine ⟨[], [], history, .done free, at_, .refl _, ?_, .done free, (fun _ no => nomatch no), free,
      fun _ => .inl rfl⟩
    unfold udpSlotReports; rw [free]; rfl
  | @step u mid last why had owed once _ ih =>
    rintro history set rfl at_
    obtain ⟨p, run⟩ := pull_once_to_pull _ once
    obtain ⟨first, entries', lookups', one⟩ := publicSource_pull_owed_on_rows storage at_ owed run
    obtain rfl := one.answer
    have row : set.udp.udp.send_error_at ≠ UNFIT := by
      obtain ⟨_, _, _, st⟩ := at_
      exact st.notUnfit.resolve_left (by rw [owed]; simp)
    obtain ⟨lost, named⟩ := scan_lookups at_ (fun _ => Iff.rfl) one.scan
    obtain ⟨later, reports, final, rest, final_, grows, list, native, named', free, kept⟩ :=
      ih (history := history.handedUp set.udp.udp why first entries' lookups')
        (set := { set with udp := { set.udp with udp := mid } }) rfl one.at_
    refine ⟨first ++ later, _, final, .pull owed run one rest, final_,
      PublicSourceHistory.Grows.trans ⟨_, _, rfl, rfl⟩ grows, ?_, .ipRefusal owed row once run native,
      fun d hd => (List.mem_append.mp hd).elim (named d) (named' d), free, fun i => ?_⟩
    · rw [list, one.scan.reports rfl, List.map_append]
      unfold udpSlotReports
      rw [owed]
      dsimp only
      rw [udpSlotReport, ite_eq_right row]; rfl
    · rcases kept i with same_ | ⟨none_, hop, was⟩ <;> rcases lost i with same' | ⟨none', hop', was'⟩
      · exact .inl (same_.trans same')
      · exact .inr ⟨same_.trans none', hop', was'⟩
      · exact .inr ⟨none_, hop, same'.symm.trans was⟩
      · exact .inr ⟨none_, hop', was'⟩

/-- The law the notice loop asks for, from the native call alone. -/
theorem publicSource_socket_failed_v6
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) :
    PublicSourceFailedLaw tcp udp c₀ facts₀ n
      fun now token history before final after =>
        PublicSourceLookupRefused udp c₀ facts₀ n now token history before final after := by
  intro now token history before after initial run
  have rows := udpRowsOkOfLawful storage.rows
  obtain ⟨_, _, _, st⟩ := id initial
  obtain ⟨marked, native, drain, noted⟩ := socket_failed_v6_entries tcp udp entries run
  obtain ⟨failed, list, answers, gone⟩ :=
    udp_failed_v6_reports_of_run rows st.body.count st.notUnfit native drain
  obtain ⟨marks, first, entries', lookups', told⟩ := publicSource_failed_v6_on_rows storage initial native
  obtain ⟨lost, named⟩ := scan_lookups initial (lookups := fun i => (history.lookups i).fail token)
    (fun i => by cases history.lookups i <;> simp [ColdWildcardLookup.fail]; split <;> simp) told.scan
  obtain ⟨later, reports, final, pulls, at_, grows, list', reads, named', free, kept⟩ :=
    owed_pulls storage drain (history := history.lookupLost token first entries' lookups')
      (set := { before with udp := { before.udp with udp := marked } }) rfl told.at_
  obtain ⟨entriesNoted, arrived⟩ := noted _ reads
  have slot : udpSlotReports marked = udpSlotReports before.udp.udp ++ first.map (·.report) := by
    cases told.scan with
    | occupied _ same_ | nothing _ _ _ same_ => rw [same_, List.map_nil, List.append_nil]; rfl
    | took d free drop limits frame =>
      rw [PublicSourceScan.reports (u := { before.udp.udp with rows := marks }) free
        (.took d free drop limits frame)]
      unfold udpSlotReports; rw [show before.udp.udp.send_error = none from free]; rfl
  have total : reports = udpSlotReports before.udp.udp ++ (first ++ later).map (·.report) := by
    rw [list', slot, List.map_append, List.append_assoc]
  have slots : failed = (first ++ later).map (·.slot) := by
    have same_ := (answers.unique reads).trans total
    have front : before.udp.udp.send_error.toList.map (udpRefusalReport before.udp.udp.send_error_at) =
        udpSlotReports before.udp.udp := by
      unfold udpSlotReports
      cases owed : before.udp.udp.send_error with
      | none => rfl
      | some why =>
        have row := st.notUnfit.resolve_left (by rw [owed]; simp)
        simp only [Option.toList, List.map_cons, List.map_nil, udpSlotReport, row, ↓reduceIte]
    rw [front] at same_
    have tail := List.append_cancel_left same_
    rw [List.map_congr_left (g := fun d => udpRefusalReport d.slot .AddressUnreachable6) fun d hd =>
      (List.mem_append.mp hd).elim (named d) (named' d),
      show (fun d : PublicSourceDrop => udpRefusalReport d.slot .AddressUnreachable6) =
        (fun i => udpRefusalReport i .AddressUnreachable6) ∘ (·.slot) from rfl, ← List.map_map] at tail
    exact List.map_injective_iff.mpr (fun a b eq => by
      unfold udpRefusalReport at eq; injection eq with eq; injection eq) tail
  have reached : final.OnRows udp c₀ facts₀ n after := by
    unfold PublicSourceHistory.OnRows at at_ ⊢; exact at_
  obtain ⟨_, _, _, last⟩ := id reached
  have sound := last.lookupSound free
  refine ⟨final, {
    calls := ⟨marked, marks, first, entries', lookups', later, reports, native, told, pulls, total, entriesNoted,
      arrived, failed, slots, list, gone⟩
    free := ⟨free, ?_, sound⟩
    lookups := fun i => ?_ }, reached, PublicSourceHistory.Grows.trans ⟨_, _, rfl, rfl⟩ grows⟩
  · cases owner : final.refusal with
    | none => rfl
    | some r =>
      have owes := last.body.report
      rw [owner] at owes
      have := owes.1
      rw [free] at this; cases this
  · have one : final.lookups i = (history.lookups i).fail token ∨
        final.lookups i = .none ∧ ∃ hop, (history.lookups i).fail token = .failed hop := by
      rcases kept i with same_ | ⟨none_, hop, was⟩ <;> rcases lost i with same' | ⟨none', hop', was'⟩
      · exact .inl (same_.trans same')
      · exact .inr ⟨same_.trans none', hop', was'⟩
      · exact .inr ⟨none_, hop, same'.symm.trans was⟩
      · exact .inr ⟨none_, hop', was'⟩
    rcases one with same_ | ⟨none_, hop, was⟩
    · rw [same_]
      cases l : (history.lookups i).fail token with
      | none | resolving => rfl
      | failed hop => exact (sound i hop (same_.trans l)).elim
    · rw [none_, was]; rfl

#print axioms publicSource_socket_failed_v6

end StackGlue.Poll
