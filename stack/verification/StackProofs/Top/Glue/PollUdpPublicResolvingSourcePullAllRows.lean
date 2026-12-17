import StackProofs.Top.Glue.PollUdpPublicResolvingSourcePullAllTotals
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupRows
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryMove
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressPull

/-! # What one native pull did to every native queue -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

theorem QueueRechecked.same {s4 : U32} {s6 : U128} {a : UdpEffect.AddressLists} {m m' : Meta}
    (checked : QueueRechecked s4 s6 a m m') : UdpSameDatagram m m' := by
  unfold QueueRechecked at checked
  refine ⟨checked.1, ?_⟩
  have rest := checked.2
  cases eq : m.entry with
  | Datagram _ _ _ => rw [eq] at rest; rw [rest]
  | Outbound sp sc tos hop df =>
    rw [eq] at rest
    cases sc <;> first
      | rw [show m'.entry = _ from rest]
      | (obtain ⟨_, same_, _⟩ := rest; rw [same_]; rfl)

section Rows

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsPr (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Only deferral marks changed. -/
theorem UdpQueuesLeft.of_marks {mem : memory.Memory UM U P Rows Addr} (laws : RowsOk (uRowsPr mem)) {n : Usize}
    {rows rows' : Rows} (count : (uRowsPr mem).count rows = ok n)
    (kept : ∀ i, i.val < n.val → UdpRowKept mem rows rows' i) : UdpQueuesLeft mem rows rows' fun _ => 0 := by
  intro i sock es met pay read view
  have inside : i.val < n.val := by
    by_contra past
    cases Library.ok_inj (read.symm.trans (laws.past _ _ i count (Nat.le_of_not_lt past)))
  obtain ⟨d, now⟩ := (kept i inside).2 sock read
  exact ⟨_, es, met, now, view, Nat.zero_le _, UdpSameDatagram.all_refl es, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- One row was written. -/
theorem UdpQueuesLeft.of_written {mem : memory.Memory UM U P Rows Addr} {s s' : UdpState} {slot : Usize}
    {row row' : Socket U P} {gone : Usize → Nat} (w : UdpSendRowWritten mem s s' slot row row')
    {es es' : List Meta} {met met' : Slice Meta} {pay : Slice U8}
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      row.tx es met pay)
    (view' : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      row'.tx es' met' pay)
    (others : ∀ i, i ≠ slot → gone i = 0) (le : gone slot ≤ es.length)
    (same_ : List.Forall₂ UdpSameDatagram (es.drop (gone slot)) es')
    (wait : row'.wait_v6 = if gone slot = 0 then row.wait_v6 else .None) :
    UdpQueuesLeft mem s.rows s'.rows gone := by
  intro i sock es₀ met₀ pay₀ read view₀
  by_cases here : i = slot
  · subst here
    obtain rfl := Option.some.inj (Library.ok_inj (w.read.symm.trans read))
    obtain ⟨rfl, rfl, rfl⟩ := view_det view₀ view
    exact ⟨row', es', met', w.written, view', le, same_, wait, w.port, w.address, w.remote, w.bootstrap, w.rx⟩
  · rw [others i here]
    exact ⟨sock, es₀, met₀, (w.other i here).trans read, view₀, Nat.zero_le _,
      UdpSameDatagram.all_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The scan after an owed report. -/
theorem PublicSourceScan.queues {mem : memory.Memory UM U P Rows Addr} {n : Usize} {sized : Prop} {u u' : UdpState}
    {gone : Usize → Nat} {entries entries' : List PublicSourceEntry} {lookups lookups' : ColdWildcardLookups}
    {first : List PublicSourceDrop}
    (scan : PublicSourceScan mem n sized u u' gone entries lookups first entries' lookups') :
    UdpQueuesLeft mem u.rows u'.rows (publicSourceGone first) := by
  cases scan with
  | occupied _ same_ | nothing _ _ _ same_ => subst same_; exact .refl mem _
  | took d _ drop =>
    obtain ⟨sock, tx', es, met, pay, read, after, view, view', _⟩ := drop.head
    rw [publicSourceGone_one]
    have w : UdpSendRowWritten mem u { u with rows := u'.rows } d.slot sock { sock with tx := tx', wait_v6 := .None } :=
      ⟨rfl, drop.count, read, after, drop.other, rfl, rfl, rfl, rfl, rfl⟩
    exact UdpQueuesLeft.of_written (s' := { u with rows := u'.rows }) w view view'
      (fun i other => by simp [coldWildcardOneGone, other]) (by simp [coldWildcardOneGone])
      (by simpa [coldWildcardOneGone] using UdpSameDatagram.all_refl es) (by simp [coldWildcardOneGone])

/-- One pull with no report owed, on the rows alone: it reported nothing and took
nothing, or it refused the first entry of the row native code chose. -/
theorem udp_idle_pull_queues {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem) {c : Cfg}
    {n : Usize} {u chose u' : UdpState} {row : Option Usize} {now : U64} {p : layer.Pulled Ab}
    (config : SimConfig mem c u.source4 u.source6 u.size4_max u.size6_max u.addresses u.send_error u.send_error_at)
    (views : ∀ i sock, i.val < n.val → (uRowsPr mem).row u.rows i = ok (some sock) → ∃ es met pay,
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay)
    (count : (uRowsPr mem).count u.rows = ok n) (free : u.send_error = none)
    (choice : UdpSelectRun mem n u now chose row) (run : udpPull mem u now = ok (p, u')) :
    (u' = { u with rows := u'.rows, deferred_at := u'.deferred_at, turn := u'.turn, chosen := u'.chosen }) ∧
    ((p = .Nothing ∧ UdpQueuesLeft mem u.rows u'.rows fun _ => 0) ∨
      ∃ i why, row = some i ∧ p = .Up (.Sent (.Refused why)) ∧
        UdpQueuesLeft mem u.rows u'.rows (coldWildcardOneGone i)) := by
  have laws := udpRowsOkOfLawful storage.rows
  have hM := Lawful.of_chain storage.metas
  have marks : UdpQueuesLeft mem u.rows chose.rows fun _ => 0 := .of_marks laws count choice.rows
  have frame := choice.frame
  unfold UdpPullFrame at frame
  obtain ⟨s1, o, chose', which⟩ := udpPull_idle_cases free run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (choice.run.symm.trans chose')
  rcases which with ⟨rfl, rfl, _⟩ | ⟨i, m, rfl, _, _, ran⟩
  · exact ⟨frame, .inl ⟨rfl, marks⟩⟩
  obtain ⟨inside, sock, read, live⟩ := choice.chosen i rfl
  -- The chosen row reads back: choosing wrote only its mark.
  obtain ⟨es, met, pay, view⟩ : ∃ es met pay, View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay := by
    obtain ⟨o, _, access⟩ := laws.law.agree u.rows i
    cases o with
    | none => cases Library.ok_inj (((choice.rows i inside).1 access.row).symm.trans read)
    | some old =>
      obtain ⟨d, now_⟩ := (choice.rows i inside).2 old access.row
      obtain rfl := Option.some.inj (Library.ok_inj (now_.symm.trans read))
      exact views i old inside access.row
  have config' : chose.source4 = c.s4 ∧ chose.source6 = c.s6 ∧ UdpEffect.ReadsAs mem.AddressListInst
      chose.addresses c.addrs := by
    rw [frame]; exact ⟨config.source4, config.source6, config.addresses⟩
  cases ran with
  | deferred _ put =>
    obtain ⟨_, again, frame', _, rows, _⟩ := udp_deferred_chosen_run laws choice.count inside read now
    obtain rfl := Library.ok_inj (again.symm.trans put)
    refine ⟨?_, .inl ⟨rfl, marks.trans (.of_marks laws choice.count rows)⟩⟩
    unfold UdpPullFrame at frame'
    rw [frame] at frame'; exact frame'
  | @checked held notLocal mid rows' _ drop recheck =>
    cases drop with
    | kept =>
      obtain ⟨sock', es', met', w, wait, _, view', checked⟩ := udp_row_rechecked hM laws config'.1 config'.2.1
        config'.2.2 read view recheck
      refine ⟨?_, .inl ⟨rfl, marks.trans (.of_written w view view' (fun _ _ => rfl) (Nat.zero_le _)
        (checked.imp fun _ _ => QueueRechecked.same) wait)⟩⟩
      rw [frame]
    | dropped refuse =>
      cases es with
      | nil => exact (live (UScalar.eq_of_val_eq (by simpa using view.len))).elim
      | cons m rest =>
        obtain ⟨tx', taken⟩ := refuse_takes_head laws read view refuse
        have w : UdpSendRowWritten mem chose mid i sock { sock with tx := tx', wait_v6 := .None } :=
          ⟨taken.frame, taken.count, read, taken.rowAt, taken.rowOther, rfl, rfl, rfl, rfl, rfl⟩
        have one := UdpQueuesLeft.of_written (gone := coldWildcardOneGone i) w view taken.view
          (fun j other => by simp [coldWildcardOneGone, other]) (by simp [coldWildcardOneGone])
          (by simpa [coldWildcardOneGone] using UdpSameDatagram.all_refl rest) (by simp [coldWildcardOneGone])
        obtain ⟨sock', es', met', w', wait, _, view', checked⟩ := udp_row_rechecked hM laws
          (by rw [taken.frame]; exact config'.1) (by rw [taken.frame]; exact config'.2.1)
          (by rw [taken.frame]; exact config'.2.2) taken.rowAt taken.view recheck
        have two := UdpQueuesLeft.of_written (gone := fun _ => 0) w' taken.view view' (fun _ _ => rfl) (Nat.zero_le _)
          (checked.imp fun _ _ => QueueRechecked.same) wait
        have whole := (marks.trans one).trans two
        simp only [Nat.zero_add, Nat.add_zero] at whole
        refine ⟨?_, .inr ⟨i, if notLocal then .SourceNotLocal else .DoesNotFit, rfl, ?_, whole⟩⟩
        · rw [taken.frame, frame]
        · cases notLocal <;> rfl

end Rows

end StackGlue.Poll
