import StackProofs.Top.Glue.PollPublicPollJoinSocketsSyncDrain
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupOwing

/-! # The report owed when the slow sync begins

The first pull of the sync hands it up. So its number, of a wildcard, of a named source
or of an ordinary datagram, ends there. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}

/-- What the slot's report logs when it is handed up. -/
def publicSourceOwedLog (u : Udp UM U P Rows Addr)
    (refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)) : PublicUdpLog :=
  match u.send_error with
  | none => []
  | some why => publicSourceHandedLog (refusal.map Prod.fst) why (udpSlotReport u why)

/-- One number that is not queued ends as reported, and no other moves. -/
private theorem reported_numbers {accepted : List PublicUdpOrdinalEntry} {ended : List (Nat × UdpOutcome)}
    {owing : Option Nat} (ledger : UdpLedger accepted ended owing) {id : Nat} {entry : PublicUdpOrdinalEntry}
    (read : accepted[id]? = some entry) (empty : entry.queued = none) (fresh : id ∉ ended.map Prod.fst)
    (here : owing = none ∨ owing = some id) (why : fictionet_interface_datagrams.SendRefusal)
    (single : ∀ j other, accepted[j]? = some other → other.reportOwed ≠ none → j = id) :
    let next := accepted.set id { entry with queued := none, reportOwed := none }
    next.filterMap PublicUdpOrdinalEntry.sourceEntry = accepted.filterMap PublicUdpOrdinalEntry.sourceEntry ∧
    next.filterMap PublicUdpOrdinalEntry.ordinaryEntry = accepted.filterMap PublicUdpOrdinalEntry.ordinaryEntry ∧
    next.filterMap (·.reportOwed) = [] ∧ next.map (·.accepted) = accepted.map (·.accepted) ∧
    UdpLedger next (ended ++ [(id, .reported why)]) none := by
  intro next
  have same_ {β : Type} (f : PublicUdpOrdinalEntry → Option β) (eq : f { entry with queued := none, reportOwed := none } = f entry) :
      next.filterMap f = accepted.filterMap f := by
    obtain ⟨inside, at_⟩ := List.getElem?_eq_some_iff.mp read
    have split := List.take_append_drop id accepted
    rw [List.drop_eq_getElem_cons inside, at_] at split
    have list : next = accepted.take id ++ { entry with queued := none, reportOwed := none } :: accepted.drop (id + 1) :=
      List.set_eq_take_append_cons_drop .. |>.trans (by rw [ite_eq_left inside])
    rw [list]
    conv_rhs => rw [← split]
    rw [List.filterMap_append, List.filterMap_append, List.filterMap_cons, List.filterMap_cons, eq]
  refine ⟨same_ _ ?_, same_ _ ?_, ?_, ?_, ledger.move read fresh (.ended owing here (.reported why) trivial)⟩
  · unfold PublicUdpOrdinalEntry.sourceEntry; rw [empty]
  · unfold PublicUdpOrdinalEntry.ordinaryEntry; rw [empty]
  · rw [List.filterMap_eq_nil_iff]
    intro x member
    obtain ⟨j, at_⟩ := List.mem_iff_getElem?.mp member
    by_cases eq : id = j
    · subst eq
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1] at at_
      obtain rfl := Option.some.inj at_; rfl
    · rw [List.getElem?_set_ne eq] at at_
      by_contra some_
      exact eq (single j x at_ some_).symm
  · have all := same_ (fun x => some x.accepted) rfl
    simpa [List.filterMap_eq_map'] using all

variable {p : PublicProfile} {m : PublicModel p}

/-- The point the sync starts its pulls from: the new sources and addresses, `told`, are written
and logged, and then the slot's report is handed up. -/
theorem PublicUdpAt.sync_start {u : Udp p.UM p.U p.P p.Rows p.Addr} {h : List PublicUdpHistoryItem}
    {next : PublicSourceHistory} {log : PublicUdpLog} {accepted : List PublicUdpOrdinalEntry}
    {ends : List (Nat × UdpOutcome)} {owing : Option Nat} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} (at_ : PublicUdpAt m u h next log accepted ends owing q tagged)
    (s4 : U32) (s6 : U128) (ad : p.Addr) (told : UdpLiveCfg) (z4 : told.z4 = u.size4_max)
    (z6 : told.z6 = u.size6_max) :
    ∃ es q₀ accepted₀ ends₀ items,
      UdpSyncPoint p.udp.fictionet_layer_udpmemoryMemoryInst m.base.udpCfg (cfgWithLive m.base.udpCfg q.live) m.base.udpFacts m.base.udpRows u.source4
        u.source6 u.addresses (accepted.map (·.accepted)) { u with source4 := s4, source6 := s6, addresses := ad }
        (next.ordinary ++ [.refresh told] ++ es) (next.log.model ++ (publicSourceOwedLog u next.refusal).model) q₀ tagged next.entries
        next.lookups accepted₀ (m.ended ++ ends ++ ends₀) ∧ q₀.live = some told ∧
      UdpSyncShown (accepted.map (·.accepted)) (publicSourceOwedLog u next.refusal) ends₀ items ∧ ∀ e ∈ es, UdpReportEvent e := by
  cases slot : u.send_error with
  | none =>
    obtain ⟨clear, out⟩ := (at_.state.draining_told told z4 z6).1 slot
    have none_ : owing = none := by
      have := at_.owing.slot; rw [slot] at this; simpa using this
    refine ⟨[], { q with live := some told }, accepted, [], [], ?_, rfl, ?_, fun _ no => nomatch no⟩
    · rw [show publicSourceOwedLog u next.refusal = [] by unfold publicSourceOwedLog; rw [slot],
        show PublicUdpLog.model [] = [] from rfl, List.append_nil, List.append_nil, List.append_nil]
      refine ⟨⟨out.base, out.near, out.body, out.checks⟩, at_.aligned.sources, at_.aligned.ordinary, ?_, rfl, none_ ▸ at_.ledger⟩
      have := at_.aligned.owed; rw [clear] at this; exact this
    · rw [show publicSourceOwedLog u next.refusal = [] by unfold publicSourceOwedLog; rw [slot]]; exact .nil
  | some why =>
    obtain ⟨row, owner, q₀, out, live⟩ := (at_.state.draining_told told z4 z6).2 why slot
    have logged : publicSourceOwedLog u next.refusal = publicSourceHandedLog (next.refusal.map Prod.fst) why
        (.IpResult (some u.send_error_at) (.Refused why)) := by
      unfold publicSourceOwedLog udpSlotReport; rw [slot]; dsimp only; rw [ite_eq_right row]
    rw [logged]
    cases refusal : next.refusal with
    | none =>
      rw [refusal] at out
      obtain ⟨id, owes⟩ : ∃ id, owing = some id := by
        have := at_.owing.slot; rw [slot, refusal] at this; exact Option.isSome_iff_exists.mp (by simpa using this)
      obtain ⟨fresh, entry, read, queued, _⟩ := at_.ledger.owed id owes
      have nobody : accepted.filterMap (·.reportOwed) = [] := by
        have := at_.aligned.owed; rw [refusal] at this; exact this
      obtain ⟨sources, ordinary, owed, sent, ledger⟩ := reported_numbers at_.ledger read queued fresh (.inr owes) why
        fun j other there some_ => absurd (List.filterMap_eq_nil_iff.mp nobody other (List.mem_of_getElem? there)) some_
      refine ⟨_, q₀, _, [(id, .reported why)], _, ⟨⟨out.base, out.near, out.body, out.checks⟩, sources.trans at_.aligned.sources,
        ordinary.trans at_.aligned.ordinary, owed, sent, ledger⟩, live,
        ⟨.layer .nil (pullHistoryOfReports [.IpResult (some u.send_error_at) (.Refused why)])
          (by simp [pullHistoryOfReports]), fun e here => ?_,
          publicLayerLog_sends _, UdpSyncShown.one read (finish := .result u.send_error_at why) ?_ rfl⟩,
        List.forall_mem_cons.mpr ⟨.pull, List.forall_mem_singleton.mpr (.handUp _)⟩⟩
      · rcases List.mem_cons.mp here with rfl | here
        · trivial
        · rcases List.mem_singleton.mp here with rfl; trivial
      · obtain ⟨_, read', row'⟩ := at_.owing.row id owes
        obtain rfl := Option.some.inj (read.symm.trans read')
        rw [row']; exact .reported why
    | some r =>
      rw [refusal] at out
      obtain ⟨occ, reason⟩ := r
      obtain ⟨rfl, place⟩ := owner _ refusal
      have owed := at_.aligned.owed
      rw [refusal] at owed
      obtain ⟨first, entry, last, split, none₁, has, none₂⟩ := filterMap_split _ (a := []) (b := []) owed
      have read : accepted[first.length]? = some entry := by rw [split]; simp
      have queued : entry.queued = none := by
        rcases at_.ledger.stays _ entry read with ⟨_, no⟩ | ⟨none_, _⟩ | ⟨none_, _⟩
        · rw [has] at no; cases no
        · exact none_
        · exact none_
      have noOwing : owing = none := by
        have := at_.owing.slot; rw [slot, refusal] at this; simpa using this
      obtain ⟨sources, ordinary, owedNone, sent, ledger⟩ := reported_numbers at_.ledger read queued
        (at_.ledger.fresh read (.inr (by rw [has]; simp))) (.inl noOwing) reason fun j other there some_ => by
          have inside : other ∈ first → False := fun here => some_ (List.filterMap_eq_nil_iff.mp none₁ other here)
          have after : other ∈ last → False := fun here => some_ (List.filterMap_eq_nil_iff.mp none₂ other here)
          rw [split] at there
          rcases Nat.lt_trichotomy j first.length with lt | eq | gt
          · rw [List.getElem?_append_left lt] at there; exact (inside (List.mem_of_getElem? there)).elim
          · exact eq
          · obtain ⟨k, more⟩ : ∃ k, j - first.length = k + 1 := ⟨j - first.length - 1, by omega⟩
            rw [List.getElem?_append_right (Nat.le_of_lt gt), more, List.getElem?_cons_succ] at there
            exact (after (List.mem_of_getElem? there)).elim
      refine ⟨_, q₀, _, [(first.length, .reported reason)], [.up (.record (.IpResult (some u.send_error_at) (.Refused reason)))],
        ⟨⟨out.base, out.near, out.body, out.checks⟩, sources.trans at_.aligned.sources, ordinary.trans at_.aligned.ordinary, owedNone,
          sent, ledger⟩, live, ⟨?_, fun e here => ?_, by cases occ <;> rfl,
          UdpSyncShown.one read (finish := .result u.send_error_at reason) ?_ rfl⟩, fun _ no => nomatch no⟩
      · cases occ with
        | wildcard occ =>
          exact .passedUp (log := []) (event := .wildcard (.drainUnsentRefusal occ reason _)) rfl .nil
        | named occ =>
          rw [place]
          exact .passedUp (log := []) (event := .named (.report occ reason)) rfl .nil
        | bootstrap occ =>
          rw [place]
          exact .passedUp (log := []) (event := .bootstrap (.report occ reason)) rfl .nil
      · rcases List.mem_singleton.mp here with rfl; trivial
      · have sends := at_.ledger.reports entry (List.mem_of_getElem? read) _ has
        have row' : occ.slot = entry.accepted.slot := PublicSourceOccurrence.Sends.slot sends
        rw [place, row']; exact .reported reason

#print axioms PublicUdpAt.sync_start

end StackGlue.Poll
