import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapEntry
import StackProofs.Top.Glue.PollUdpRetainedBundleEntry

/-! # The table of queued datagrams across one native write

`BootstrapUdpTable.recheck`: every entry stays and at most its check is rewritten.
`BootstrapUdpTable.push`: one row gains an entry behind the ones it holds.
`BootstrapUdpTable.pop`: one row lost its oldest entry, and the others were checked
against the host's addresses again. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpQueue Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
private abbrev uRowsBf (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst
variable {mem : memory.Memory UM U P Rows Addr}

/-- A queue is read one way. -/
theorem udpTxView_unique {q : Queue U P} {es es' : List Meta} {met met' : Slice Meta} {pay pay' : Slice U8}
    (a : UdpTxView mem q es met pay) (b : UdpTxView mem q es' met' pay') : es' = es ∧ pay' = pay := by
  obtain rfl := Library.ok_inj (a.hmeta.symm.trans b.hmeta)
  obtain rfl := Library.ok_inj (a.hpay.symm.trans b.hpay)
  have len : es'.length = es.length := b.len.symm.trans a.len
  refine ⟨List.ext_getElem len fun k h h' => ?_, rfl⟩
  exact Option.some.inj ((b.slots k h).symm.trans (a.slots k h'))

/-- Rows that read the same are rows with every entry kept. -/
theorem UdpRowsRechecked.of_same {before after : Rows}
    (count : (uRowsBf mem).count after = (uRowsBf mem).count before)
    (rows : ∀ i, (uRowsBf mem).row after i = (uRowsBf mem).row before i) :
    UdpRowsRechecked mem id before after :=
  ⟨count, fun i h => (rows i).trans h, fun i old h => ⟨old, (rows i).trans h, rfl, fun es met pay v =>
    ⟨met, by rw [List.map_id]; exact v⟩⟩⟩

/-- The rows before, read back from the rows after. -/
theorem UdpRowsRechecked.back (laws : RowsLawful (uRowsBf mem)) {f : Meta → Meta} {before after : Rows}
    (kept : UdpRowsRechecked mem f before after) {i : Usize} {new : Socket U P}
    (read : (uRowsBf mem).row after i = ok (some new)) :
    ∃ old, (uRowsBf mem).row before i = ok (some old) ∧
      new = { old with bootstrap := new.bootstrap, tx := new.tx } ∧
      ∀ es met pay, UdpTxView mem old.tx es met pay → ∃ met', UdpTxView mem new.tx (es.map f) met' pay := by
  obtain ⟨o, _, was, _⟩ := laws.1 before i
  cases o with
  | none => cases Library.ok_inj ((kept.none_ i was).symm.trans read)
  | some old =>
    obtain ⟨new', read', rest⟩ := kept.row i old was
    obtain rfl := Option.some.inj (Library.ok_inj (read'.symm.trans read))
    exact ⟨old, was, rest⟩

/-- The records after the oldest entry of row `i` left. -/
def bootstrapUdpPopped (i : Usize) (entries : List BootstrapUdpTracked) : List BootstrapUdpTracked :=
  entries.filterMap fun t =>
    if t.occ.slot = i then if t.pos = 0 then none else some { t with pos := t.pos - 1 } else some t

theorem mem_bootstrapUdpPopped {i : Usize} {entries : List BootstrapUdpTracked} {t' : BootstrapUdpTracked} :
    t' ∈ bootstrapUdpPopped i entries ↔ ∃ t ∈ entries, (t.occ.slot = i ∧ t.pos ≠ 0 ∧ t' = { t with pos := t.pos - 1 }) ∨
      (t.occ.slot ≠ i ∧ t' = t) := by
  simp only [bootstrapUdpPopped, List.mem_filterMap]
  refine exists_congr fun t => and_congr_right fun _ => ?_
  by_cases slot : t.occ.slot = i <;> by_cases pos : t.pos = 0 <;> simp [slot, pos, eq_comm]

/-- Row `slot` lost its oldest entry `e`. Each other entry of the row is the same when
it was queued under a permission, and is still none when it was not. -/
theorem BootstrapUdpTable.pop {n slot : Usize} {u u' : Udp UM U P Rows Addr}
    {entries : List BootstrapUdpTracked} (table : BootstrapUdpTable mem n u entries) {row new : Socket U P}
    {e : Meta} {es es' : List Meta} {met met' : Slice Meta} {pay : Slice U8}
    (count : (uRowsBf mem).count u'.rows = (uRowsBf mem).count u.rows)
    (read : (uRowsBf mem).row u.rows slot = ok (some row))
    (wrote : (uRowsBf mem).row u'.rows slot = ok (some new))
    (other : ∀ j, j ≠ slot → (uRowsBf mem).row u'.rows j = (uRowsBf mem).row u.rows j)
    (boot : u'.bootstrap = u.bootstrap)
    (kept : new.port = row.port ∧ new.address = row.address ∧ new.remote = row.remote ∧
      new.bootstrap = row.bootstrap)
    (plain : (new.checked4 = .Unchecked ∨ new.checked4 = .Held) ∧ (new.checked6 = .Unchecked ∨ new.checked6 = .Held))
    (was : UdpTxView mem row.tx (e :: es) met pay) (now : UdpTxView mem new.tx es' met' pay)
    (families : ∀ m ∈ es', same_family m.local m.remote = ok true)
    (same_ : List.Forall₂ (fun m m' => (IsBootstrapMeta m → m' = m) ∧ (IsBootstrapMeta m' → IsBootstrapMeta m)) es es') :
    BootstrapUdpTable mem n u' (bootstrapUdpPopped slot entries) := by
  have rebuilt : ∀ {i r}, (uRowsBf mem).row u'.rows i = ok (some r) → ∃ old,
      (uRowsBf mem).row u.rows i = ok (some old) ∧ r.port = old.port ∧ r.address = old.address ∧
        r.remote = old.remote ∧ r.bootstrap = old.bootstrap := by
    intro i r h
    by_cases here : i = slot
    · subst here
      obtain rfl := Option.some.inj (Library.ok_inj (wrote.symm.trans h))
      exact ⟨row, read, kept⟩
    · exact ⟨r, (other i here).symm.trans h, rfl, rfl, rfl, rfl⟩
  constructor
  · exact count.trans table.count
  · intro i r h
    by_cases here : i = slot
    · subst here
      obtain rfl := Option.some.inj (Library.ok_inj (wrote.symm.trans h))
      exact ⟨_, _, _, now⟩
    · exact table.views i r ((other i here).symm.trans h)
  · intro i r h
    by_cases here : i = slot
    · subst here
      obtain rfl := Option.some.inj (Library.ok_inj (wrote.symm.trans h))
      exact plain
    · exact table.checks i r ((other i here).symm.trans h)
  · intro i r es₁ met₁ pay₁ h v m there
    by_cases here : i = slot
    · subst here
      obtain rfl := Option.some.inj (Library.ok_inj (wrote.symm.trans h))
      obtain ⟨rfl, rfl⟩ := udpTxView_unique now v
      exact families m there
    · exact table.families i r es₁ met₁ pay₁ ((other i here).symm.trans h) v m there
  · intro i r h held
    obtain ⟨old, was_, p, a, m, b⟩ := rebuilt h
    rw [p, a, m]; exact table.holder i old was_ (b.symm.trans held)
  · intro i j r o h held there apart
    obtain ⟨old, was_, p, _, _, b⟩ := rebuilt h
    obtain ⟨old', was', p', _⟩ := rebuilt there
    rw [p, p']; exact table.alone i j old old' was_ (b.symm.trans held) was' apart
  · intro some_
    rw [boot]
    rcases some_ with some_ | ⟨i, r, h, held⟩
    · refine table.mode (.inl fun none_ => some_ ?_)
      rw [none_]; rfl
    · obtain ⟨old, was_, _, _, _, b⟩ := rebuilt h
      exact table.mode (.inr ⟨i, old, was_, b.symm.trans held⟩)
  · intro t' there
    obtain ⟨t, here, ⟨at_, _, rfl⟩ | ⟨apart, rfl⟩⟩ := mem_bootstrapUdpPopped.mp there
    · exact ⟨new, by rw [← at_] at wrote; exact wrote⟩
    · obtain ⟨r, h⟩ := table.present t' here
      exact ⟨r, (other _ apart).trans h⟩
  · intro t' there r es₁ met₁ pay₁ h v
    obtain ⟨t, here, ⟨at_, pos, rfl⟩ | ⟨apart, rfl⟩⟩ := mem_bootstrapUdpPopped.mp there
    · change (uRowsBf mem).row u'.rows t.occ.slot = _ at h
      rw [at_, wrote] at h
      obtain rfl := Option.some.inj (Library.ok_inj h)
      obtain ⟨rfl, rfl⟩ := udpTxView_unique now v
      obtain ⟨m, h₀, match_⟩ := table.tracked t here row _ met _ (by rw [at_]; exact read) was
      obtain ⟨k, is_⟩ := Nat.exists_eq_succ_of_ne_zero pos
      rw [is_, Nat.succ_eq_add_one, List.getElem?_cons_succ] at h₀
      obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp h₀
      have lt' : k < es₁.length := same_.length_eq ▸ lt
      have pair := (List.forall₂_iff_get.mp same_).2 k lt lt'
      simp only [List.get_eq_getElem, eq] at pair
      refine ⟨m, ?_, match_⟩
      show es₁[t.pos - 1]? = some m
      rw [is_, Nat.succ_eq_add_one, Nat.add_sub_cancel, List.getElem?_eq_getElem lt',
        pair.1 ⟨_, _, _, _, _, match_.entryEq, match_.checkOf⟩]
    · exact table.tracked t' here r es₁ met₁ pay₁ ((other _ apart).symm.trans h) v
  · intro i r es₁ met₁ pay₁ k m h v at_ is_
    by_cases here : i = slot
    · subst here
      obtain rfl := Option.some.inj (Library.ok_inj (wrote.symm.trans h))
      obtain ⟨rfl, rfl⟩ := udpTxView_unique now v
      obtain ⟨lt', eq⟩ := List.getElem?_eq_some_iff.mp at_
      have lt : k < es.length := same_.length_eq ▸ lt'
      have pair := (List.forall₂_iff_get.mp same_).2 k lt lt'
      simp only [List.get_eq_getElem, eq] at pair
      obtain ⟨t, there, s, p⟩ := table.complete i row _ met _ (k + 1) es[k] read was
        (by rw [List.getElem?_cons_succ, List.getElem?_eq_getElem lt]) (pair.2 is_)
      exact ⟨_, mem_bootstrapUdpPopped.mpr ⟨t, there, .inl ⟨s, by omega, rfl⟩⟩, s, by show t.pos - 1 = k; omega⟩
    · obtain ⟨t, there, s, p⟩ := table.complete i r es₁ met₁ pay₁ k m ((other i here).symm.trans h) v at_ is_
      exact ⟨t, mem_bootstrapUdpPopped.mpr ⟨t, there, .inr ⟨by rw [s]; exact here, rfl⟩⟩, s, p⟩
  · refine List.Pairwise.filterMap _ (fun a a' h b hb b' hb' => ?_) table.ordered
    intro slots
    by_cases sa : a.occ.slot = slot <;> by_cases sb : a'.occ.slot = slot <;>
      by_cases pa : a.pos = 0 <;> by_cases pb : a'.pos = 0 <;> simp [sa, sb, pa, pb] at hb hb' <;>
      (subst hb; subst hb'; simp_all)
    omega

end StackGlue.Poll
