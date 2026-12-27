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

theorem BootstrapUdpTable.recheck (laws : RowsLawful (uRowsBf mem)) {n : Usize} {u u' : Udp UM U P Rows Addr}
    {entries : List BootstrapUdpTracked} (table : BootstrapUdpTable mem n u entries) {f : Meta → Meta}
    {g : BootstrapUdpTracked → BootstrapUdpTracked} (kept : UdpRowsRechecked mem f u.rows u'.rows)
    (boot : u'.bootstrap = u.bootstrap) (place : ∀ t, (g t).occ = t.occ ∧ (g t).pos = t.pos)
    (entry : ∀ t ∈ entries, ∀ pay m, BootstrapUdpEntry t.occ t.check pay m →
      BootstrapUdpEntry t.occ (g t).check pay (f m))
    (old_ : ∀ m, IsBootstrapMeta (f m) → IsBootstrapMeta m)
    (ends : ∀ m, (f m).local = m.local ∧ (f m).remote = m.remote)
    (given : ∀ i old new, (uRowsBf mem).row u.rows i = ok (some old) → (uRowsBf mem).row u'.rows i = ok (some new) →
      new.bootstrap = .Acquiring → old.bootstrap = .Acquiring ∨
        BootstrapMode.acquiring mem u.bootstrap = ok true ∧ old.port ≠ 0#u16 ∧ old.address = none ∧
          old.remote = none ∧ ∀ j other, (uRowsBf mem).row u.rows j = ok (some other) → j ≠ i →
            other.port ≠ old.port) :
    BootstrapUdpTable mem n u' (entries.map g) := by
  have rebuilt : ∀ {i new}, (uRowsBf mem).row u'.rows i = ok (some new) → ∃ old,
      (uRowsBf mem).row u.rows i = ok (some old) ∧ new.port = old.port ∧ new.address = old.address ∧
      new.remote = old.remote ∧ new.checked4 = old.checked4 ∧ new.checked6 = old.checked6 := by
    intro i new read
    obtain ⟨old, was, same_, _⟩ := kept.back laws read
    exact ⟨old, was, by rw [same_], by rw [same_], by rw [same_], by rw [same_], by rw [same_]⟩
  have holds : ∀ {i new}, (uRowsBf mem).row u'.rows i = ok (some new) → new.bootstrap = .Acquiring →
      BootstrapMode.acquiring mem u.bootstrap = ok true ∧ new.port ≠ 0#u16 ∧ new.address = none ∧
        new.remote = none ∧ ∀ j other, (uRowsBf mem).row u'.rows j = ok (some other) → j ≠ i →
          other.port ≠ new.port := by
    intro i new read held
    obtain ⟨old, was, port, address, remote, _, _⟩ := rebuilt read
    have one : BootstrapMode.acquiring mem u.bootstrap = ok true ∧ old.port ≠ 0#u16 ∧ old.address = none ∧
        old.remote = none ∧ ∀ j other, (uRowsBf mem).row u.rows j = ok (some other) → j ≠ i →
          other.port ≠ old.port := by
      rcases given i old new was read held with before | now
      · obtain ⟨p, a, r⟩ := table.holder i old was before
        exact ⟨table.mode (.inr ⟨i, old, was, before⟩), p, a, r, fun j other there apart =>
          table.alone i j old other was before there apart⟩
      · exact now
    refine ⟨one.1, by rw [port]; exact one.2.1, by rw [address]; exact one.2.2.1,
      by rw [remote]; exact one.2.2.2.1, fun j other there apart => ?_⟩
    obtain ⟨other', was', port', _⟩ := rebuilt there
    rw [port, port']
    exact one.2.2.2.2 j other' was' apart
  constructor
  · exact kept.count.trans table.count
  · intro i row read
    obtain ⟨old, was, _, views⟩ := kept.back laws read
    obtain ⟨es, met, pay, v⟩ := table.views i old was
    obtain ⟨met', v'⟩ := views es met pay v
    exact ⟨_, met', pay, v'⟩
  · intro i row read
    obtain ⟨old, was, _, _, _, c4, c6⟩ := rebuilt read
    rw [c4, c6]; exact table.checks i old was
  · intro i row es met pay read v m there
    obtain ⟨old, was, _, views⟩ := kept.back laws read
    obtain ⟨es₀, met₀, pay₀, v₀⟩ := table.views _ old was
    obtain ⟨met', v'⟩ := views _ _ _ v₀
    obtain ⟨rfl, rfl⟩ := udpTxView_unique v' v
    obtain ⟨m₀, there₀, rfl⟩ := List.mem_map.mp there
    rw [(ends m₀).1, (ends m₀).2]
    exact table.families i old es₀ met₀ _ was v₀ m₀ there₀
  · intro i row read held
    obtain ⟨_, p, a, r, _⟩ := holds read held
    exact ⟨p, a, r⟩
  · intro i j row other read held there apart
    exact (holds read held).2.2.2.2 j other there apart
  · intro some_
    rw [boot]
    rcases some_ with some_ | ⟨i, row, read, held⟩
    · exact table.mode (.inl fun none_ => some_ (by rw [none_]; rfl))
    · exact (holds read held).1
  · intro t' there
    obtain ⟨t, here, rfl⟩ := List.mem_map.mp there
    obtain ⟨old, was⟩ := table.present t here
    obtain ⟨new, read, _⟩ := kept.row _ old was
    rw [(place t).1]; exact ⟨new, read⟩
  · intro t' there row es met pay read v
    obtain ⟨t, here, rfl⟩ := List.mem_map.mp there
    rw [(place t).1] at read ⊢
    rw [(place t).2]
    obtain ⟨old, was, _, views⟩ := kept.back laws read
    obtain ⟨es₀, met₀, pay₀, v₀⟩ := table.views _ old was
    obtain ⟨met', v'⟩ := views _ _ _ v₀
    obtain ⟨rfl, rfl⟩ := udpTxView_unique v' v
    obtain ⟨m, at_, match_⟩ := table.tracked t here old es₀ met₀ pay was v₀
    exact ⟨f m, by rw [List.getElem?_map, at_]; rfl, entry t here _ _ match_⟩
  · intro i row es met pay k m read v at_ is_
    obtain ⟨old, was, _, views⟩ := kept.back laws read
    obtain ⟨es₀, met₀, pay₀, v₀⟩ := table.views _ old was
    obtain ⟨met', v'⟩ := views _ _ _ v₀
    obtain ⟨rfl, rfl⟩ := udpTxView_unique v' v
    rw [List.getElem?_map] at at_
    obtain ⟨m₀, at₀, rfl⟩ := Option.map_eq_some_iff.mp at_
    obtain ⟨t, here, slot, pos⟩ := table.complete i old es₀ met₀ pay k m₀ was v₀ at₀ (old_ m₀ is_)
    exact ⟨g t, List.mem_map_of_mem here, by rw [(place t).1]; exact slot, by rw [(place t).2]; exact pos⟩
  · rw [List.pairwise_map]
    refine table.ordered.imp fun {a b} h => ?_
    rw [(place a).1, (place b).1, (place a).2, (place b).2]; exact h

/-- Row `slot` gained the entry `m` last, and nothing else changed. `added` is its
record, or empty when it was not queued under a permission. -/
theorem BootstrapUdpTable.push {n slot : Usize} {u u' : Udp UM U P Rows Addr}
    {entries added : List BootstrapUdpTracked} (table : BootstrapUdpTable mem n u entries) {row : Socket U P}
    {tx : Queue U P} {es : List Meta} {met met' : Slice Meta} {pay pay' : Slice U8} {waited : List Meta} {m : Meta}
    (count : (uRowsBf mem).count u'.rows = (uRowsBf mem).count u.rows)
    (read : (uRowsBf mem).row u.rows slot = ok (some row))
    (wrote : (uRowsBf mem).row u'.rows slot = ok (some { row with tx := tx }))
    (other : ∀ j, j ≠ slot → (uRowsBf mem).row u'.rows j = (uRowsBf mem).row u.rows j)
    (boot : u'.bootstrap = u.bootstrap) (was : UdpTxView mem row.tx es met pay)
    (now : UdpTxView mem tx (waited ++ [m]) met' pay')
    (octets : waited.map (UdpLayerTop.waitingOf pay'.val) = es.map (UdpLayerTop.waitingOf pay.val))
    (family : same_family m.local m.remote = ok true)
    (added' : (added = [] ∧ ¬ IsBootstrapMeta m) ∨ ∃ occ check, added = [⟨occ, es.length, check⟩] ∧
      occ.slot = slot ∧ BootstrapUdpEntry occ check pay'.val m ∧
        BootstrapMode.acquiring mem u.bootstrap = ok true) :
    BootstrapUdpTable mem n u' (entries ++ added) := by
  have rebuilt : ∀ {i new}, (uRowsBf mem).row u'.rows i = ok (some new) → ∃ old tx,
      (uRowsBf mem).row u.rows i = ok (some old) ∧ new = { old with tx := tx } := by
    intro i new h
    by_cases here : i = slot
    · subst here
      obtain rfl := Option.some.inj (Library.ok_inj (wrote.symm.trans h))
      exact ⟨row, tx, read, rfl⟩
    · exact ⟨new, new.tx, (other i here).symm.trans h, rfl⟩
  have shorter : ∀ t ∈ entries, t.occ.slot = slot → t.pos < es.length := by
    intro t here at_
    obtain ⟨_, h, _⟩ := table.tracked t here row es met pay (by rw [at_]; exact read) was
    exact (List.getElem?_eq_some_iff.mp h).1
  constructor
  · exact count.trans table.count
  · intro i r h
    by_cases here : i = slot
    · subst here
      obtain rfl := Option.some.inj (Library.ok_inj (wrote.symm.trans h))
      exact ⟨_, _, _, now⟩
    · exact table.views i r ((other i here).symm.trans h)
  · intro i r h
    obtain ⟨old, tx, was_, rfl⟩ := rebuilt h
    exact table.checks i old was_
  · intro i r es₁ met₁ pay₁ h v m₁ there
    by_cases here : i = slot
    · subst here
      obtain rfl := Option.some.inj (Library.ok_inj (wrote.symm.trans h))
      obtain ⟨rfl, rfl⟩ := udpTxView_unique now v
      rcases List.mem_append.mp there with there | there
      · obtain ⟨m₀, old, same_⟩ := UdpLayerTop.older_mem octets there
        obtain ⟨local_, remote, _⟩ := UdpLayerTop.Waiting.mk.inj same_
        rw [local_, remote]
        exact table.families i row es met pay read was m₀ old
      · obtain rfl := List.mem_singleton.mp there; exact family
    · exact table.families i r es₁ met₁ pay₁ ((other i here).symm.trans h) v m₁ there
  · intro i r h held
    obtain ⟨old, tx, was_, rfl⟩ := rebuilt h
    exact table.holder i old was_ held
  · intro i j r o h held there apart
    obtain ⟨old, _, was_, rfl⟩ := rebuilt h
    obtain ⟨old', _, was', rfl⟩ := rebuilt there
    exact table.alone i j old old' was_ held was' apart
  · intro some_
    rw [boot]
    rcases some_ with some_ | ⟨i, r, h, held⟩
    · rcases added' with ⟨rfl, _⟩ | ⟨_, _, _, _, _, on⟩
      · exact table.mode (.inl (by simpa using some_))
      · exact on
    · obtain ⟨old, _, was_, rfl⟩ := rebuilt h
      exact table.mode (.inr ⟨i, old, was_, held⟩)
  · intro t here
    have old_ : ∀ i, (∃ r, (uRowsBf mem).row u.rows i = ok (some r)) → ∃ r, (uRowsBf mem).row u'.rows i = ok (some r) := by
      rintro i ⟨r, h⟩
      by_cases at_ : i = slot
      · subst at_; exact ⟨_, wrote⟩
      · exact ⟨r, (other i at_).trans h⟩
    rcases List.mem_append.mp here with here | here
    · exact old_ _ (table.present t here)
    · rcases added' with ⟨rfl, _⟩ | ⟨occ, check, rfl, at_, _⟩
      · cases here
      · obtain rfl := List.mem_singleton.mp here
        exact ⟨_, by rw [at_]; exact wrote⟩
  · intro t here r es₁ met₁ pay₁ h v
    rcases List.mem_append.mp here with here | here
    · by_cases at_ : t.occ.slot = slot
      · rw [at_, wrote] at h
        obtain rfl := Option.some.inj (Library.ok_inj h)
        obtain ⟨rfl, rfl⟩ := udpTxView_unique now v
        obtain ⟨m₀, h₀, e₀⟩ := table.tracked t here row es met pay (by rw [at_]; exact read) was
        obtain ⟨m₁, h₁, same_⟩ := UdpLayerTop.older_get octets h₀
        exact ⟨m₁, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h₁).1]; exact h₁, e₀.same same_⟩
      · exact table.tracked t here r es₁ met₁ pay₁ ((other _ at_).symm.trans h) v
    · rcases added' with ⟨rfl, _⟩ | ⟨occ, check, rfl, at_, e, _⟩
      · cases here
      · obtain rfl := List.mem_singleton.mp here
        change (uRowsBf mem).row u'.rows occ.slot = _ at h
        rw [at_, wrote] at h
        obtain rfl := Option.some.inj (Library.ok_inj h)
        obtain ⟨rfl, rfl⟩ := udpTxView_unique now v
        exact ⟨m, by simp [← UdpLayerTop.older_length octets], e⟩
  · intro i r es₁ met₁ pay₁ k m₁ h v at_ is_
    by_cases here : i = slot
    · subst here
      obtain rfl := Option.some.inj (Library.ok_inj (wrote.symm.trans h))
      obtain ⟨rfl, rfl⟩ := udpTxView_unique now v
      by_cases lt : k < es.length
      · obtain ⟨m₂, h₂, same_⟩ := UdpLayerTop.older_get octets (List.getElem?_eq_getElem lt)
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h₂).1, h₂] at at_
        obtain rfl := Option.some.inj at_
        obtain ⟨t, there, s, p⟩ := table.complete i row es met pay k _ read was (List.getElem?_eq_getElem lt)
          ((isBootstrapMeta_same same_).mp is_)
        exact ⟨t, List.mem_append_left _ there, s, p⟩
      · obtain ⟨lt', _⟩ := List.getElem?_eq_some_iff.mp at_
        have size := UdpLayerTop.older_length octets
        obtain rfl : k = es.length := by simp at lt'; omega
        obtain rfl : m = m₁ := by simpa [← size] using at_
        rcases added' with ⟨_, no⟩ | ⟨occ, check, rfl, s, _⟩
        · exact (no is_).elim
        · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), s, rfl⟩
    · obtain ⟨t, there, rest⟩ := table.complete i r es₁ met₁ pay₁ k m₁ ((other i here).symm.trans h) v at_ is_
      exact ⟨t, List.mem_append_left _ there, rest⟩
  · rcases added' with ⟨rfl, _⟩ | ⟨occ, check, rfl, at_, _⟩
    · rw [List.append_nil]; exact table.ordered
    · refine List.pairwise_append.mpr ⟨table.ordered, List.pairwise_singleton _ _, fun a ha b hb same_ => ?_⟩
      obtain rfl := List.mem_singleton.mp hb
      exact shorter a ha (same_.trans at_)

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
