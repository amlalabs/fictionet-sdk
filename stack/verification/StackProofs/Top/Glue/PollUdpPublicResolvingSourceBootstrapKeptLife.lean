import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapKeptCalls
import StackProofs.Top.Glue.PollNetTraceUdpRooms
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapAdd
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapClose
import FictionetLayerUdp.Groups.Udp_new_loop

/-! # A fresh table, close and add

The table part of close and add is `UdpCloseOutcome.bootstrap_table` and
`UdpAddScan.bootstrap_table`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerRfc UdpQueue Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr} {n : Usize} {entries : List BootstrapUdpTracked}
variable {before after : sockets.udp.UdpSockets UM UE U P Rows Addr} {handle : sockets.UdpHandle}
private abbrev uRowsKl (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- What `new` leaves of one row. -/
private structure RowCleared (mem : memory.Memory UM U P Rows Addr) (old new : Socket U P) : Prop where
  port : new.port = 0#u16
  off : new.bootstrap = .Off
  checks : new.checked4 = .Unchecked ∧ new.checked6 = .Unchecked
  wait : new.wait_v6 = .None
  tx : new.tx = { old.tx with start := 0#usize, len := 0#usize, tail := 0#usize }

private theorem new_rows {mem : memory.Memory UM U P Rows Addr} (laws : RowsLawful (uRowsKl mem)) {count : Usize} :
    ∀ (k : Nat) (at_ : Usize) (t t' : Rows), count.val - at_.val = k →
      Udp.new_loop mem count t at_ = ok t' → (uRowsKl mem).count t' = (uRowsKl mem).count t ∧
        (∀ j, j.val < at_.val ∨ count.val ≤ j.val → (uRowsKl mem).row t' j = (uRowsKl mem).row t j) ∧
        ∀ j new, at_.val ≤ j.val → j.val < count.val → (uRowsKl mem).row t' j = ok (some new) →
          ∃ old, (uRowsKl mem).row t j = ok (some old) ∧ RowCleared mem old new := by
  intro k
  induction k with
  | zero =>
    intro at_ t t' hk ran
    rw [Udp.new_loop] at ran
    have past : ¬ at_ < count := by scalar_tac
    simp only [past, ↓reduceIte] at ran
    obtain rfl := Library.ok_inj ran
    exact ⟨rfl, fun _ _ => rfl, fun j _ h h' _ => by omega⟩
  | succ k ih =>
    intro at_ t t' hk ran
    rw [Udp.new_loop] at ran
    have before_ : at_ < count := by scalar_tac
    simp only [before_, ↓reduceIte] at ran
    obtain ⟨next, add, value⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
    have value' : next.val = at_.val + 1 := by rw [value]; rfl
    obtain ⟨o, back, read, access⟩ := laws.1 t at_
    rw [access, Std.bind_ok] at ran
    simp only [uncurry_apply_pair] at ran
    obtain ⟨t₁, step, ran⟩ := Library.bind_ok_inv ran
    rw [add, Std.bind_ok] at ran
    obtain ⟨count₁, outside, inside⟩ := ih next t₁ t' (by omega) ran
    have first : (uRowsKl mem).count t₁ = (uRowsKl mem).count t ∧
        (∀ j, j ≠ at_ → (uRowsKl mem).row t₁ j = (uRowsKl mem).row t j) ∧
        ∀ new, (uRowsKl mem).row t₁ at_ = ok (some new) →
          ∃ old, (uRowsKl mem).row t at_ = ok (some old) ∧ RowCleared mem old new := by
      cases o with
      | none =>
        obtain rfl := Library.ok_inj step
        rw [laws.2.2.2 _ _ _ access]
        exact ⟨rfl, fun _ _ => rfl, fun new h => by cases Library.ok_inj (h.symm.trans read)⟩
      | some row =>
        unfold Socket.close Queue.clear at step
        simp only [Std.bind_ok] at step
        obtain rfl := Library.ok_inj step
        obtain ⟨c, each⟩ := laws.2.1 _ _ row back access _
        refine ⟨c, fun j h => (each j).trans (ite_eq_right h), fun new h => ?_⟩
        obtain rfl := Option.some.inj (Library.ok_inj (((each at_).trans (ite_eq_left rfl)).symm.trans h))
        exact ⟨row, read, rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩
    obtain ⟨count₂, others, mine⟩ := first
    refine ⟨count₁.trans count₂, fun j h => ?_, fun j new h h' now => ?_⟩
    · exact (outside j (by omega)).trans (others j fun e => by subst e; omega)
    · by_cases here : j = at_
      · subst here
        exact mine new ((outside j (by omega)).symm.trans now)
      · have apart : at_.val ≠ j.val := fun e => here (UScalar.eq_of_val_eq e.symm)
        obtain ⟨old, was, cleared⟩ := inside j new (by omega) h' now
        exact ⟨old, (others j here).symm.trans was, cleared⟩

/-- The layer native `new` makes has no record, whatever the arenas held. `sized` is what
each send queue's storage must be: some room for entries, and within half the address
space. -/
theorem bootstrapUdp_new {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {config : memory.Config} {host : memory.HostConfig} {arenas : memory.Arenas UM U P Rows Addr}
    {u : Udp UM U P Rows Addr} (count : (uRowsKl mem).count arenas.rows = ok n)
    (sized : ∀ i row, (uRowsKl mem).row arenas.rows i = ok (some row) → ∃ met pay,
      mem.coreconvertAsRefSelf_MetaSliceMetaInst.as_ref row.tx.meta = ok met ∧
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst.as_ref row.tx.payload = ok pay ∧ 0 < met.length ∧
      met.length + met.length ≤ Usize.max ∧ pay.length + pay.length ≤ Usize.max)
    (run : Udp.new mem config host arenas = ok (some u)) :
    BootstrapUdpTable mem n u [] ∧ UdpTxPlain mem u := by
  have laws := storage.rows
  unfold Udp.new at run
  split at run
  · cases Library.ok_inj run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · cases Library.ok_inj run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · cases Library.ok_inj run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · cases Library.ok_inj run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  rw [count, Std.bind_ok] at run
  split at run
  · cases Library.ok_inj run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  swap
  · cases Library.ok_inj run
  obtain ⟨rows, loop, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨mode, configured, run⟩ := Library.bind_ok_inv run
  obtain rfl := Option.some.inj (Library.ok_inj run)
  obtain ⟨count', outside, cleared⟩ := new_rows laws _ _ _ _ rfl loop
  have each : ∀ {i new}, (uRowsKl mem).row rows i = ok (some new) →
      ∃ old, (uRowsKl mem).row arenas.rows i = ok (some old) ∧ RowCleared mem old new := by
    intro i new h
    by_cases lt : i.val < n.val
    · exact cleared i new (Nat.zero_le _) lt h
    · cases Library.ok_inj (h.symm.trans (laws.2.2.1 _ _ _ (count'.trans count) (Nat.le_of_not_lt lt)))
  have view : ∀ {i new}, (uRowsKl mem).row rows i = ok (some new) → ∃ met pay, UdpTxView mem new.tx [] met pay := by
    intro i new h
    obtain ⟨old, was, c⟩ := each h
    obtain ⟨met, pay, readMeta, readPay, some_, halfMeta, halfPay⟩ := sized i old was
    refine ⟨met, pay, ?_⟩
    rw [c.tx]
    exact { hmeta := readMeta, hpay := readPay, entries := some_, len := rfl, room := Nat.zero_le _, start := some_
            slots := fun k hk => by simp at hk
            layout := rfl, fitsP := halfPay, fitsM := halfMeta }
  have empty : ∀ {i new es met pay}, (uRowsKl mem).row rows i = ok (some new) → UdpTxView mem new.tx es met pay →
      es = [] := by
    intro i new es met pay h v
    obtain ⟨_, _, v₀⟩ := view h
    exact (udpTxView_unique v₀ v).1
  have none_ : ∀ {i new}, (uRowsKl mem).row rows i = ok (some new) → new.bootstrap ≠ .Acquiring := by
    intro i new h held
    obtain ⟨_, _, c⟩ := each h
    rw [c.off] at held; cases held
  refine ⟨⟨count'.trans count, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, List.Pairwise.nil⟩, ⟨?_, ?_, ?_⟩⟩
  · intro i new h
    obtain ⟨met, pay, v⟩ := view h
    exact ⟨[], met, pay, v⟩
  · intro i new h
    obtain ⟨_, _, c⟩ := each h
    exact ⟨.inl c.checks.1, .inl c.checks.2⟩
  · intro i new es met pay h v m there
    rw [empty h v] at there; cases there
  · exact fun i new h held => (none_ h held).elim
  · exact fun i _ new _ h held _ _ => (none_ h held).elim
  · rintro (no | ⟨i, new, h, held⟩)
    · exact (no rfl).elim
    · exact (none_ h held).elim
  · exact fun _ no => nomatch no
  · exact fun _ no => nomatch no
  · intro i new es met pay k m h v at_
    rw [empty h v] at at_; simp at at_
  · intro i new es met pay h v m there
    rw [empty h v] at there; cases there
  · intro i new es met pay h _ some_
    obtain ⟨_, _, c⟩ := each h
    exact (some_ c.wait).elim
  · unfold BootstrapMode.configured at configured
    obtain ⟨b, is_, configured⟩ := Library.bind_ok_inv configured
    obtain rfl := Library.ok_inj configured
    exact is_

theorem UdpCloseOutcome.bootstrap_kept {slot : Usize} {es : Slice sockets.UdpEntry} {entry : sockets.UdpEntry}
    {row : Option (Socket U P)} (closed : UdpCloseOutcome udp before after handle slot es entry row)
    (kept : UdpBootstrapKept udp n entries before) : UdpBootstrapKept udp n entries after := by
  refine ⟨closed.bootstrap_table kept.records, ⟨?_, ?_, ?_⟩, closed.rooms_made kept.rooms⟩
  · intro i row es met pay read v
    obtain ⟨old, was, tx, _⟩ := closed.transmit_before read
    rw [tx] at v; exact kept.plain.outbound i old es met pay was v
  · intro i row es met pay read v some_
    obtain ⟨old, was, tx, wait⟩ := closed.transmit_before read
    rw [tx] at v; rw [wait] at some_; exact kept.plain.waits i old es met pay was v some_
  · have boot : after.udp.bootstrap = before.udp.bootstrap := by rw [closed.fields]
    rw [boot]; exact kept.plain.mode

/-- Freeing a settled row writes its deferral mark and its entry's state. -/
private theorem reclaim_kept (rows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) {slot : Usize}
    (run : sockets.udp.UdpSockets.free_if_settled udp before slot = ok after)
    (kept : BootstrapUdpTable (udpMemOf udp) n before.udp entries ∧ UdpTxPlain (udpMemOf udp) before.udp) :
    BootstrapUdpTable (udpMemOf udp) n after.udp entries ∧ UdpTxPlain (udpMemOf udp) after.udp := by
  obtain ⟨es, _, readEs, _, _⟩ := entriesLaw before.entries
  cases picked : es[slot]? with
  | none =>
    have noLeaving : sockets.udp.UdpSockets.leaving udp before slot = ok false := by
      unfold sockets.udp.UdpSockets.leaving
      rw [slice_getElem?_eq_val] at picked
      simp [readEs, core.slice.Slice.get, picked]
    unfold sockets.udp.UdpSockets.free_if_settled at run
    simp only [noLeaving, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at run
    obtain rfl := Library.ok_inj run
    exact kept
  | some entry =>
    obtain ⟨old, read, branch⟩ := udpSockets_reclaim_exact rows entriesLaw readEs picked run
    cases branch with
    | kept _ same_ => rw [same_]; exact kept
    | freed _ _ fields _ rowCount rowsAfter =>
      have boot : after.udp.bootstrap = before.udp.bootstrap := by rw [fields]
      have settled : UdpRowsSettled (udpMemOf udp) before.udp.rows after.udp.rows := by
        refine ⟨rowCount, fun i h => ?_, fun i row h => ?_⟩
        · rw [show (uRowsKl (udpMemOf udp)).row after.udp.rows i = _ from rowsAfter i]
          split
          · rename_i here; subst here
            obtain rfl := Library.ok_inj (read.symm.trans h); rfl
          · exact h
        · rw [show (uRowsKl (udpMemOf udp)).row after.udp.rows i = _ from rowsAfter i]
          split
          · rename_i here; subst here
            obtain rfl := Library.ok_inj (read.symm.trans h)
            exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl⟩, id, fun es met _ v => ⟨es, met, v, udpMetas_settled_refl es⟩⟩
          · exact ⟨row, h, ⟨rfl, rfl, rfl, rfl⟩, id, fun es met _ v => ⟨es, met, v, udpMetas_settled_refl es⟩⟩
      have waits : ∀ i row new, (uRowsKl (udpMemOf udp)).row before.udp.rows i = ok (some row) →
          (uRowsKl (udpMemOf udp)).row after.udp.rows i = ok (some new) →
          new.wait_v6 = row.wait_v6 := by
        intro i row new was now
        rw [show (uRowsKl (udpMemOf udp)).row after.udp.rows i = _ from rowsAfter i] at now
        split at now
        · rename_i here; subst here
          obtain rfl := Library.ok_inj (read.symm.trans was)
          obtain rfl := Option.some.inj (Library.ok_inj now)
          rfl
        · obtain rfl := Option.some.inj (Library.ok_inj (was.symm.trans now))
          rfl
      refine ⟨kept.1.settled rows settled boot, kept.2.settled rows kept.1.views settled boot
        fun i row new was now some_ => .inl (by rw [← waits i row new was now]; exact some_)⟩

/-- `add`, full or not. -/
theorem UdpAddScan.bootstrap_kept (rows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) {at_ : Usize}
    {answer : core.result.Result sockets.UdpHandle sockets.Full} (scan : UdpAddScan udp n before at_ answer after)
    (kept : UdpBootstrapKept udp n entries before) : UdpBootstrapKept udp n entries after := by
  have both : BootstrapUdpTable (udpMemOf udp) n after.udp entries ∧ UdpTxPlain (udpMemOf udp) after.udp := by
    have was := And.intro kept.records kept.plain
    clear kept
    induction scan with
    | end_ => exact was
    | passed _ _ reclaim _ fields _ ih =>
      have mid := reclaim_kept rows entriesLaw reclaim was
      exact ih (by rw [fields]; exact mid)
    | unrepresentable _ _ reclaim _ mint _ ih =>
      have mid := reclaim_kept rows entriesLaw reclaim was
      exact ih (by rw [mint.fields]; exact mid)
    | returned _ reclaim _ mint =>
      have mid := reclaim_kept rows entriesLaw reclaim was
      rw [mint.fields]; exact mid
  exact ⟨both.1, both.2, kept.rooms.added entriesLaw (scan.added rows entriesLaw)⟩

end StackGlue.Poll
