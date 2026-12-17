import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupIndex
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullOwedOutcome

/-! # A whole native drain, read off the rows

What `PublicSourceDrain` says of the rows, the report slot and the order, with no
state: which causes occur, that no failed lookup and no entry too large is left,
each row's drops in FIFO order, and the same drops as `ColdWildcardDrops`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- The same drop without its name. -/
def PublicSourceDrop.plain (d : PublicSourceDrop) : ColdWildcardManyDrop := ⟨d.slot, d.entry, none, d.report⟩

theorem publicSourceDropsAt_plain (drops : List PublicSourceDrop) (i : Usize) :
    coldWildcardDropsAt (drops.map (·.plain)) i = (publicSourceDropsAt drops i).map (·.plain) := by
  unfold coldWildcardDropsAt publicSourceDropsAt
  rw [List.filter_map]; rfl

theorem publicSourceGone_plain (drops : List PublicSourceDrop) (i : Usize) :
    coldWildcardGone (drops.map (·.plain)) i = publicSourceGone drops i := by
  unfold coldWildcardGone publicSourceGone; rw [publicSourceDropsAt_plain, List.length_map]

section Rows

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsRw (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

theorem PublicSourceHeadDrop.slot_ne {mem : memory.Memory UM U P Rows Addr} {n : Usize} {rows rows' : Rows}
    {gone : Usize → Nat} {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups} {d : PublicSourceDrop}
    (drop : PublicSourceHeadDrop mem n rows rows' gone entries lookups d) : d.slot ≠ UNFIT := by
  intro eq
  have inside := drop.inside
  have top : UNFIT.val = Usize.max := by unfold UNFIT; rfl
  rw [eq, top] at inside
  scalar_tac

theorem PublicSourceHeadDrop.noneFailed {mem : memory.Memory UM U P Rows Addr} {n : Usize} {rows rows' : Rows}
    {gone : Usize → Nat} {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups} {d : PublicSourceDrop}
    {k : Nat} (drop : PublicSourceHeadDrop mem n rows rows' gone entries lookups d)
    (clean : NoFailedLookupBelow mem rows k) : NoFailedLookupBelow mem rows' k := by
  intro i sock below read live failed
  by_cases here : i = d.slot
  · subst here
    obtain ⟨_, _, _, _, _, _, after, _⟩ := drop.head
    obtain rfl := Option.some.inj (Library.ok_inj (after.symm.trans read))
    cases failed
  · exact clean i sock below ((drop.other i here).symm.trans read) live failed

theorem PublicSourceScan.noneFailed {mem : memory.Memory UM U P Rows Addr} {n : Usize} {sized : Prop}
    {u u' : UdpState} {gone : Usize → Nat} {entries entries' : List PublicSourceEntry}
    {lookups lookups' : ColdWildcardLookups} {first : List PublicSourceDrop} {k : Nat}
    (scan : PublicSourceScan mem n sized u u' gone entries lookups first entries' lookups')
    (clean : NoFailedLookupBelow mem u.rows k) : NoFailedLookupBelow mem u'.rows k := by
  cases scan with
  | occupied _ same_ | nothing _ _ _ same_ => subst same_; exact clean
  | took _ _ drop => exact drop.noneFailed clean

theorem PublicSourceScan.frame {mem : memory.Memory UM U P Rows Addr} {n : Usize} {sized : Prop}
    {u u' : UdpState} {gone : Usize → Nat} {entries entries' : List PublicSourceEntry}
    {lookups lookups' : ColdWildcardLookups} {first : List PublicSourceDrop}
    (scan : PublicSourceScan mem n sized u u' gone entries lookups first entries' lookups') :
    u' = { u with rows := u'.rows, send_error := u'.send_error, send_error_at := u'.send_error_at } := by
  cases scan with
  | occupied _ same_ | nothing _ _ _ same_ => subst same_; rfl
  | took d _ _ _ frame => rw [frame]

/-- The report owed after a scan that began with the slot empty. -/
theorem PublicSourceScan.reports {mem : memory.Memory UM U P Rows Addr} {n : Usize} {sized : Prop}
    {u u' : UdpState} {gone : Usize → Nat} {entries entries' : List PublicSourceEntry}
    {lookups lookups' : ColdWildcardLookups} {first : List PublicSourceDrop} (free : u.send_error = none)
    (scan : PublicSourceScan mem n sized u u' gone entries lookups first entries' lookups') :
    udpSlotReports u' = first.map (·.report) := by
  cases scan with
  | occupied owed _ => exact (owed free).elim
  | nothing _ _ _ same_ => subst same_; unfold udpSlotReports; rw [free]; rfl
  | took d _ drop _ frame =>
    have ne := drop.slot_ne
    rw [frame]
    unfold udpSlotReports udpSlotReport PublicSourceDrop.why PublicSourceDrop.owedAt PublicSourceDrop.report
    cases eq : d.cause <;> simp [ne, eq]

/-- The state after a drain: rows and the slot's note alone. -/
theorem PublicSourceDrain.frame {mem : memory.Memory UM U P Rows Addr} {n : Usize} {now : U64} {u last : UdpState}
    {gone : Usize → Nat} {entries entries' : List PublicSourceEntry} {lookups lookups' : ColdWildcardLookups}
    {drops : List PublicSourceDrop}
    (drain : PublicSourceDrain mem now n u gone entries lookups drops last entries' lookups') :
    last = { u with rows := last.rows, send_error := none, send_error_at := last.send_error_at } := by
  induction drain with
  | done free => rw [← free]
  | pull _ _ scan _ ih => have one := scan.frame; rw [one] at ih; exact ih

/-- A drain that began with an IP refusal, or with nothing, took only entries whose
lookup had failed. -/
theorem PublicSourceDrain.all_lookup {mem : memory.Memory UM U P Rows Addr} {n : Usize} {now : U64}
    {u last : UdpState} {gone : Usize → Nat} {entries entries' : List PublicSourceEntry}
    {lookups lookups' : ColdWildcardLookups} {drops : List PublicSourceDrop}
    (drain : PublicSourceDrain mem now n u gone entries lookups drops last entries' lookups')
    (atRow : u.send_error = none ∨ u.send_error_at ≠ UNFIT) : ∀ d ∈ drops, ∃ token, d.cause = .lookup token := by
  induction drain with
  | done _ => intro d hd; cases hd
  | @pull u mid last gone _ _ _ _ _ _ first later why owed _ scan _ ih =>
    have atRow : u.send_error_at ≠ UNFIT := atRow.resolve_left (by rw [owed]; simp)
    intro d hd
    cases scan with
    | occupied no _ => exact (no rfl).elim
    | nothing _ _ _ same_ =>
      refine ih (.inl (by rw [same_])) d ?_
      simpa using hd
    | took e _ drop limits frame =>
      have cause : ∃ token, e.cause = .lookup token := by
        cases eq : e.cause with
        | lookup token => exact ⟨token, rfl⟩
        | size live limit => exact (atRow (limits live limit eq).1).elim
      rcases List.mem_append.mp hd with hd | hd
      · rw [List.mem_singleton.mp hd]; exact cause
      · obtain ⟨token, eq⟩ := cause
        refine ih (.inr ?_) d hd
        rw [frame]
        change e.owedAt ≠ UNFIT
        unfold PublicSourceDrop.owedAt
        rw [eq]; exact drop.slot_ne

/-- After a drain no first entry has a failed lookup, if none had when nothing was
owed at the start. -/
theorem PublicSourceDrain.noneFailed {mem : memory.Memory UM U P Rows Addr} {n : Usize} {now : U64}
    {u last : UdpState} {gone : Usize → Nat} {entries entries' : List PublicSourceEntry}
    {lookups lookups' : ColdWildcardLookups} {drops : List PublicSourceDrop}
    (drain : PublicSourceDrain mem now n u gone entries lookups drops last entries' lookups')
    (clean : u.send_error = none → NoFailedLookupBelow mem u.rows n.val) :
    NoFailedLookupBelow mem last.rows n.val := by
  induction drain with
  | done free => exact clean free
  | pull _ _ scan _ ih =>
    refine ih fun free => ?_
    cases scan with
    | occupied no _ => exact (no rfl).elim
    | nothing _ none_ _ same_ => rw [same_]; exact none_
    | took _ _ _ _ frame => rw [frame] at free; cases free

/-- With no failed lookup, every entry taken was too large. -/
theorem PublicSourceDrain.all_size {mem : memory.Memory UM U P Rows Addr} {n : Usize} {now : U64}
    {u last : UdpState} {gone : Usize → Nat} {entries entries' : List PublicSourceEntry}
    {lookups lookups' : ColdWildcardLookups} {drops : List PublicSourceDrop}
    (drain : PublicSourceDrain mem now n u gone entries lookups drops last entries' lookups')
    (clean : NoFailedLookupBelow mem u.rows n.val) : ∀ d ∈ drops, ∀ token, d.cause ≠ .lookup token := by
  induction drain with
  | done _ => intro d hd; cases hd
  | pull _ _ scan _ ih =>
    intro d hd token eq
    rcases List.mem_append.mp hd with hd | hd
    · cases scan with
      | occupied | nothing => cases hd
      | took e _ drop =>
        obtain rfl := List.mem_singleton.mp hd
        obtain ⟨sock, _, es, _, _, read, _, view, _, cause, _⟩ := drop.head
        rw [eq] at cause
        refine clean d.slot sock drop.inside read (fun empty => ?_) cause.1
        have := view.len; rw [empty] at this; simp at this
    · exact ih (scan.noneFailed clean) d hd token eq

/-- After the drain of size refusals every first entry fits. -/
theorem PublicSourceDrain.all_fit {mem : memory.Memory UM U P Rows Addr} {n : Usize} {now : U64}
    {u last : UdpState} {gone : Usize → Nat} {entries entries' : List PublicSourceEntry}
    {lookups lookups' : ColdWildcardLookups} {drops : List PublicSourceDrop}
    (drain : PublicSourceDrain mem now n u gone entries lookups drops last entries' lookups')
    (clean : NoFailedLookupBelow mem u.rows n.val) (unfit : u.send_error ≠ none → u.send_error_at = UNFIT)
    (fit : u.send_error = none → AllFrontsFitBelow mem u.rows u.size4_max u.size6_max n) :
    AllFrontsFitBelow mem last.rows u.size4_max u.size6_max n := by
  induction drain with
  | done free => exact fit free
  | @pull u mid _ _ _ _ _ _ _ _ _ _ why owed _ scan rest ih =>
    have sized := unfit (by rw [owed]; simp)
    have z4 : mid.size4_max = u.size4_max := by rw [scan.frame]
    have z6 : mid.size6_max = u.size6_max := by rw [scan.frame]
    rw [z4, z6] at ih
    refine ih (scan.noneFailed clean) (fun full => ?_) fun free => ?_
    · cases scan with
      | occupied no _ => exact (no rfl).elim
      | nothing _ _ _ same_ => rw [same_] at full; exact (full rfl).elim
      | took d _ drop _ frame =>
        rw [frame]
        change d.owedAt = UNFIT
        unfold PublicSourceDrop.owedAt
        cases eq : d.cause with
        | size _ _ => rfl
        | lookup token =>
          obtain ⟨sock, _, es, _, _, read, _, view, _, cause, _⟩ := drop.head
          rw [eq] at cause
          refine (clean d.slot sock drop.inside read (fun empty => ?_) cause.1).elim
          have := view.len; rw [empty] at this; simp at this
    · cases scan with
      | occupied no _ => exact (no rfl).elim
      | nothing _ _ allFit same_ => rw [same_]; exact allFit sized
      | took _ _ _ _ frame => rw [frame] at free; cases free

theorem PublicSourceScan.occs {mem : memory.Memory UM U P Rows Addr} {n : Usize} {sized : Prop}
    {u u' : UdpState} {gone : Usize → Nat} {entries entries' : List PublicSourceEntry}
    {lookups lookups' : ColdWildcardLookups} {first : List PublicSourceDrop}
    (scan : PublicSourceScan mem n sized u u' gone entries lookups first entries' lookups') {i : Usize} {k : Nat}
    {d : PublicSourceDrop} (at_ : (publicSourceDropsAt first i)[k]? = some d) :
    d.pos = gone i + k ∧ d.occ = publicSourceOccAt entries i k := by
  cases scan with
  | occupied | nothing => cases at_
  | took e _ drop =>
    rw [publicSourceDropsAt_cons] at at_
    split at at_
    · rename_i here
      cases k with
      | zero => obtain rfl := Option.some.inj at_; subst here; exact ⟨drop.pos, drop.occ⟩
      | succ k => cases at_
    · cases at_

/-- The `k`-th entry a row lost was the one at index `k` of that row before the
first went. -/
theorem PublicSourceDrain.occs {mem : memory.Memory UM U P Rows Addr} {n : Usize} {now : U64} {u last : UdpState}
    {gone : Usize → Nat} {entries entries' : List PublicSourceEntry} {lookups lookups' : ColdWildcardLookups}
    {drops : List PublicSourceDrop}
    (drain : PublicSourceDrain mem now n u gone entries lookups drops last entries' lookups') {i : Usize} {k : Nat}
    {d : PublicSourceDrop} (at_ : (publicSourceDropsAt drops i)[k]? = some d) :
    d.pos = gone i + k ∧ d.occ = publicSourceOccAt entries i k := by
  induction drain generalizing k with
  | done _ => cases at_
  | @pull _ _ _ gone _ _ _ _ _ _ first _ _ _ _ scan _ ih =>
    rw [publicSourceDropsAt_append] at at_
    by_cases early : k < (publicSourceDropsAt first i).length
    · rw [List.getElem?_append_left early] at at_; exact scan.occs at_
    · have le := Nat.le_of_not_lt early
      rw [List.getElem?_append_right le] at at_
      obtain ⟨pos, occ⟩ := ih at_
      rw [scan.left.1, publicSourceOccAt_afterDrops] at occ
      have eq : publicSourceGone first i + (k - (publicSourceDropsAt first i).length) = k := by
        unfold publicSourceGone; omega
      rw [eq] at occ
      exact ⟨by rw [pos, Nat.add_assoc, eq], occ⟩

theorem PublicSourceHeadDrop.native {mem : memory.Memory UM U P Rows Addr} {n z4 z6 : Usize} {rows rows' : Rows}
    {gone : Usize → Nat} {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups} {d : PublicSourceDrop}
    (drop : PublicSourceHeadDrop mem n rows rows' gone entries lookups d)
    (limits : ∀ live limit, d.cause = .size live limit → live.z4 = z4 ∧ live.z6 = z6) :
    ColdWildcardDropAt mem z4 z6 rows [] d.plain rows' [] := by
  obtain ⟨sock, tx', es, met, pay, read, after, view, view', cause, _⟩ := drop.head
  refine ⟨⟨sock, tx', es, met, pay, read, after, ?_, view, view', fun _ no => nomatch no⟩, drop.other, drop.count,
    rfl, rfl⟩
  cases eq : d.cause with
  | lookup token =>
    rw [eq] at cause
    exact .unresolved cause.1 rfl (by unfold PublicSourceDrop.plain PublicSourceDrop.report; rw [eq])
  | size live limit =>
    rw [eq] at cause
    obtain ⟨rfl, rfl⟩ := limits live limit eq
    exact .unfit cause.1 cause.2.2.1 (by unfold PublicSourceDrop.plain PublicSourceDrop.report; rw [eq])

theorem PublicSourceScan.native {mem : memory.Memory UM U P Rows Addr} {n : Usize} {sized : Prop}
    {u u' : UdpState} {gone : Usize → Nat} {entries entries' : List PublicSourceEntry}
    {lookups lookups' : ColdWildcardLookups} {first : List PublicSourceDrop}
    (scan : PublicSourceScan mem n sized u u' gone entries lookups first entries' lookups') :
    ColdWildcardDrops mem u.size4_max u.size6_max u.rows [] (first.map (·.plain)) u'.rows [] := by
  cases scan with
  | occupied _ same_ | nothing _ _ _ same_ => subst same_; exact .nil _ _
  | took _ _ drop limits => exact .cons (drop.native fun a b eq => (limits a b eq).2) (.nil _ _)

theorem PublicSourceDrain.native {mem : memory.Memory UM U P Rows Addr} {n : Usize} {now : U64} {u last : UdpState}
    {gone : Usize → Nat} {entries entries' : List PublicSourceEntry} {lookups lookups' : ColdWildcardLookups}
    {drops : List PublicSourceDrop}
    (drain : PublicSourceDrain mem now n u gone entries lookups drops last entries' lookups') :
    ColdWildcardDrops mem u.size4_max u.size6_max u.rows [] (drops.map (·.plain)) last.rows [] := by
  induction drain with
  | done _ => exact .nil _ _
  | pull _ _ scan _ ih =>
    have one := scan.native
    have frame := scan.frame
    rw [frame] at ih
    rw [List.map_append]
    exact one.append ih

end Rows

end StackGlue.Poll
