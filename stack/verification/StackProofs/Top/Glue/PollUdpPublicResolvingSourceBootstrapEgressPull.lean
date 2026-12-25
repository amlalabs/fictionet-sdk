import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapEgressCheck
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapRefusal

/-! # `pull` with no report owed, on a table that holds datagrams queued from 0.0.0.0 -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec UdpEffect

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "Answer" => layer.Pulled (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
  fictionet_interface_datagrams.IcmpMessage)

/-- What one `pull` did when native code selected the row `r`. -/
inductive BootstrapUdpPulled (mem : memory.Memory UM U P Rows Addr) (entries : List BootstrapUdpTracked)
    (u : UdpState) : Option Usize → Answer → List BootstrapUdpTracked → Prop
  /-- No row may send. -/
  | idle : BootstrapUdpPulled mem entries u none .Nothing entries
  /-- The record `t` is first on the row and may go: it stays for `prepare`. -/
  | goes {t : BootstrapUdpTracked} (queued : t ∈ entries) (head : t.pos = 0) (may : t.MayGo mem u)
      (size : ∀ len : Usize, len.val = t.occ.payload.length →
        fits_family (.V4 t.occ.remote) len u.size4_max u.size6_max = ok true) :
      BootstrapUdpPulled mem entries u (some t.occ.slot) .Nothing entries
  /-- The record `t` is first on the row and may not go: it left with its report. Ended,
  revoked, and a remote other than 255.255.255.255 answer the same. -/
  | refused {t : BootstrapUdpTracked} {fits : Bool} (queued : t ∈ entries) (head : t.pos = 0)
      (not_ : ¬ (t.MayGo mem u ∧ fits = true))
      (size : ∀ len : Usize, len.val = t.occ.payload.length →
        fits_family (.V4 t.occ.remote) len u.size4_max u.size6_max = ok fits) :
      BootstrapUdpPulled mem entries u (some t.occ.slot)
        (.Up (.Unsent t.occ.slot (if fits then .SourceNotLocal else .DoesNotFit) (.V4 t.occ.remote)))
        (bootstrapUdpPopped t.occ.slot entries)
  /-- The row's first datagram is no record, and stays. -/
  | otherStays {i : Usize} (other : ∀ t ∈ entries, t.occ.slot = i → t.pos ≠ 0) :
      BootstrapUdpPulled mem entries u (some i) .Nothing entries
  /-- The row's first datagram is no record, and left with its report. -/
  | otherLeft {i : Usize} {why : fictionet_interface_datagrams_with_ports.SendRefusal}
      {destination : addresses.Address}
      (other : ∀ t ∈ entries, t.occ.slot = i → t.pos ≠ 0) :
      BootstrapUdpPulled mem entries u (some i) (.Up (.Unsent i why destination)) (bootstrapUdpPopped i entries)

theorem bootstrapUdp_pull {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem) {n : Usize}
    {u u' : UdpState} {entries : List BootstrapUdpTracked} {now : U64} {p : Answer}
    (table : BootstrapUdpTable mem n u entries) (plain : UdpTxPlain mem u) {a : AddressLists}
    (reads : ReadsAs mem.AddressListInst u.addresses a) (free : u.send_error = none)
    (run : udpPull mem u now = ok (p, u')) :
    ∃ s1 r after, UdpSelectRun mem n u now s1 r ∧ BootstrapUdpPulled mem entries u r p after ∧
      BootstrapUdpTable mem n u' after ∧ UdpTxPlain mem u' ∧ UdpPullFrame u u' := by
  have laws := storage.rows
  obtain ⟨s1, r, select⟩ := udp_select_run (udpRowsOkOfLawful laws) table.count now
  have frame := select.frame
  obtain ⟨table₁, plain₁, phases⟩ := bootstrapUdp_selected laws table plain frame select.count select.rows
  have fields := frame
  unfold UdpPullFrame at fields
  have sizes : s1.size4_max = u.size4_max ∧ s1.size6_max = u.size6_max := by rw [fields]; exact ⟨rfl, rfl⟩
  cases r with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ((udp_pull_of_no_sender free select).symm.trans run)
    exact ⟨_, none, entries, select, .idle, table₁, plain₁, frame⟩
  | some i =>
  obtain ⟨inside, row, read, live⟩ := select.chosen i rfl
  obtain ⟨es, met, pay, view⟩ := table₁.views i row read
  cases es with
  | nil => exact (live (UScalar.eq_of_val_eq (by simpa using view.len))).elim
  | cons m rest =>
  have first : Udp.first mem s1 i = ok (some m) :=
    (first_effect mem _ _ _).mpr (.socket read (front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst view))
  have reads₁ : ReadsAs mem.AddressListInst s1.addresses a := by rw [fields]; exact reads
  have whole : ∀ {u'}, UdpPullFrame s1 u' → UdpPullFrame u u' := by
    intro u' next
    unfold UdpPullFrame at next ⊢
    rw [next, fields]
  by_cases record : ∃ t ∈ entries, t.occ.slot = i ∧ t.pos = 0
  · obtain ⟨t, here, rfl, head⟩ := record
    obtain ⟨m', at_, entry⟩ := table₁.tracked t here row _ met pay read view
    rw [head] at at_
    obtain rfl := Option.some.inj at_
    obtain ⟨unspecified, fits, boots, size, _, iff_, sendable⟩ := bootstrapUdp_sendable laws table₁ here entry
    have may : boots = true ↔ t.MayGo mem u := iff_.trans (and_congr_left fun _ => phases t .permitted)
    have size' : ∀ len : Usize, len.val = t.occ.payload.length →
        fits_family (.V4 t.occ.remote) len u.size4_max u.size6_max = ok fits := by
      intro len is_
      rw [← entry.remoteEq, ← sizes.1, ← sizes.2,
        show len = m.len from UScalar.eq_of_val_eq (is_.trans (entry.length view List.mem_cons_self).symm)]
      exact size
    have check : udpHeadSendable mem s1 m = ok (boots && fits) := by
      unfold udpHeadSendable; rw [unspecified]; simpa using sendable
    have did := (udp_pull_of_head free select first check).symm.trans run
    cases both : boots && fits with
    | true =>
      rw [both] at did
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj did
      obtain ⟨b, f⟩ := (Bool.and_eq_true _ _).mp both
      exact ⟨_, _, _, select, .goes here head (may.mp b) (by rw [← f]; exact size'), table₁, plain₁, frame⟩
    | false =>
      rw [both] at did
      obtain ⟨answer, _⟩ := bootstrapUdp_refused storage table₁ here head (fits := fits)
        (fun row' es' met' pay' x read' view' at' => by
          obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans read'))
          obtain ⟨rfl, _⟩ := udpTxView_unique view view'
          obtain rfl := Option.some.inj at'
          exact size) reads₁ did
      obtain ⟨next, plain', ⟨nothing, _⟩ | ⟨_, _, table'⟩⟩ :=
        bootstrapUdp_unsendable storage table₁ plain₁ reads₁ inside read view did
      · rw [answer] at nothing; cases nothing
      · rw [answer]
        refine ⟨_, _, _, select, .refused here head (fun h => ?_) size', table', plain', whole next⟩
        rw [may.mpr h.1, h.2] at both; cases both
  · have other : ∀ t ∈ entries, t.occ.slot = i → t.pos ≠ 0 := fun t here slot pos => record ⟨t, here, slot, pos⟩
    have none_ : ¬ IsBootstrapMeta m := fun is_ => by
      obtain ⟨t, here, slot, pos⟩ := table₁.complete i row _ met pay 0 m read view rfl is_
      exact other t here slot pos
    obtain ⟨port, check, tos, hop, df, entry⟩ := plain₁.outbound i row _ met pay read view m List.mem_cons_self
    have unspecified : unspecified_source mem m s1.bootstrap = ok false := by
      unfold unspecified_source
      rw [entry]
      cases check with
      | Unspecified => exact (none_ ⟨_, _, _, _, _, entry, .inl rfl⟩).elim
      | Revoked => exact (none_ ⟨_, _, _, _, _, entry, .inr rfl⟩).elim
      | Unchecked | Held | Withdrawn => simp
    obtain ⟨b, sendable, _⟩ := sendable_spec mem s1 m
    have did := (udp_pull_of_head free select first (b := b)
      (by unfold udpHeadSendable; rw [unspecified]; simpa using sendable)).symm.trans run
    cases b with
    | true =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj did
      exact ⟨_, _, _, select, .otherStays other, table₁, plain₁, frame⟩
    | false =>
      obtain ⟨next, plain', ⟨rfl, table'⟩ | ⟨why, rfl, table'⟩⟩ :=
        bootstrapUdp_unsendable storage table₁ plain₁ reads₁ inside read view did
      · exact ⟨_, _, _, select, .otherStays other, table', plain', whole next⟩
      · exact ⟨_, _, _, select, .otherLeft other, table', plain', whole next⟩

end StackGlue.Poll
