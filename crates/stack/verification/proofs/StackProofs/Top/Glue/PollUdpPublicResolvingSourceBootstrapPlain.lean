import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapPhase
import StackProofs.Top.Glue.PollUdpRetainedBundleEntry

/-! # The records across a native step that keeps or takes a first datagram

`UdpTxPlain` is what holds of every native send queue. `UdpRowsSettled`: every row keeps
its datagrams, and at most a check the host's addresses decide is rewritten. Row choice,
deferral, a lookup and the source check are of this kind. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerRfc UdpQueue Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsBs (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- What holds of every native send queue, whoever queued on it, and of the layer. -/
structure UdpTxPlain (mem : memory.Memory UM U P Rows Addr) (u : UdpState) : Prop where
  outbound : ∀ i row es met pay, (uRowsBs mem).row u.rows i = ok (some row) → UdpTxView mem row.tx es met pay →
    ∀ m ∈ es, ∃ port check tos hop df, m.entry = .Outbound port check tos hop df
  /-- A row waits for a lookup only while its first datagram goes to an IPv6 remote. -/
  waits : ∀ i row es met pay, (uRowsBs mem).row u.rows i = ok (some row) → UdpTxView mem row.tx es met pay →
    row.wait_v6 ≠ .None → ∃ m o, es[0]? = some m ∧ m.remote = .V6 o
  /-- The layer's permission mode is the one its memory allows, from construction on. -/
  mode : mem.BOOTSTRAP = ok u.bootstrap.mode

variable {mem : memory.Memory UM U P Rows Addr}

/-- `m'` is `m` but for a check the host's addresses decide. -/
structure UdpMetaSettled (m m' : Meta) : Prop where
  ends : m'.local = m.local ∧ m'.remote = m.remote
  same_ : IsBootstrapMeta m → m' = m
  none_ : IsBootstrapMeta m' → IsBootstrapMeta m
  outbound : (∃ port check tos hop df, m.entry = .Outbound port check tos hop df) →
    ∃ port check tos hop df, m'.entry = .Outbound port check tos hop df

theorem UdpMetaSettled.refl (m : Meta) : UdpMetaSettled m m := ⟨⟨rfl, rfl⟩, fun _ => rfl, id, id⟩

theorem udpMetas_settled_refl (es : List Meta) : List.Forall₂ UdpMetaSettled es es :=
  List.forall₂_same.mpr fun m _ => .refl m

/-- One row kept its settings and its datagrams. -/
structure UdpRowSettled (mem : memory.Memory UM U P Rows Addr) (old new : Socket U P) : Prop where
  settings : new.port = old.port ∧ new.address = old.address ∧ new.remote = old.remote ∧
    new.bootstrap = old.bootstrap
  checks : (old.checked4 = .Unchecked ∨ old.checked4 = .Held) ∧ (old.checked6 = .Unchecked ∨ old.checked6 = .Held) →
    (new.checked4 = .Unchecked ∨ new.checked4 = .Held) ∧ (new.checked6 = .Unchecked ∨ new.checked6 = .Held)
  views : ∀ es met pay, UdpTxView mem old.tx es met pay →
    ∃ es' met', UdpTxView mem new.tx es' met' pay ∧ List.Forall₂ UdpMetaSettled es es'

structure UdpRowsSettled (mem : memory.Memory UM U P Rows Addr) (before after : Rows) : Prop where
  count : (uRowsBs mem).count after = (uRowsBs mem).count before
  none_ : ∀ i, (uRowsBs mem).row before i = ok none → (uRowsBs mem).row after i = ok none
  row : ∀ i old, (uRowsBs mem).row before i = ok (some old) →
    ∃ new, (uRowsBs mem).row after i = ok (some new) ∧ UdpRowSettled mem old new

theorem UdpRowsSettled.back (laws : RowsLawful (uRowsBs mem)) {before after : Rows}
    (kept : UdpRowsSettled mem before after) {i : Usize} {new : Socket U P}
    (read : (uRowsBs mem).row after i = ok (some new)) :
    ∃ old, (uRowsBs mem).row before i = ok (some old) ∧ UdpRowSettled mem old new := by
  obtain ⟨o, _, was, _⟩ := laws.1 before i
  cases o with
  | none => cases Library.ok_inj ((kept.none_ i was).symm.trans read)
  | some old =>
    obtain ⟨new', read', same_⟩ := kept.row i old was
    obtain rfl := Option.some.inj (Library.ok_inj (read'.symm.trans read))
    exact ⟨old, was, same_⟩

/-- One place of two queues whose datagrams pair up. -/
theorem udpMetas_settled_at {es es' : List Meta} (pairs : List.Forall₂ UdpMetaSettled es es') {k : Nat} :
    (∀ m, es[k]? = some m → ∃ m', es'[k]? = some m' ∧ UdpMetaSettled m m') ∧
      ∀ m', es'[k]? = some m' → ∃ m, es[k]? = some m ∧ UdpMetaSettled m m' := by
  obtain ⟨len, each⟩ := List.forall₂_iff_get.mp pairs
  constructor
  · intro m at_
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp at_
    exact ⟨_, List.getElem?_eq_getElem (len ▸ lt), each k lt (len ▸ lt)⟩
  · intro m at_
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp at_
    exact ⟨_, List.getElem?_eq_getElem (len ▸ lt), each k (len ▸ lt) lt⟩

theorem BootstrapUdpTable.settled (laws : RowsLawful (uRowsBs mem)) {n : Usize} {u u' : UdpState}
    {entries : List BootstrapUdpTracked} (table : BootstrapUdpTable mem n u entries)
    (kept : UdpRowsSettled mem u.rows u'.rows) (boot : u'.bootstrap = u.bootstrap) :
    BootstrapUdpTable mem n u' entries := by
  have viewed : ∀ {i new es' met' pay'}, (uRowsBs mem).row u'.rows i = ok (some new) →
      UdpTxView mem new.tx es' met' pay' → ∃ old es met, (uRowsBs mem).row u.rows i = ok (some old) ∧
        UdpTxView mem old.tx es met pay' ∧ List.Forall₂ UdpMetaSettled es es' := by
    intro i new es' met' pay' read v
    obtain ⟨old, was, same_⟩ := kept.back laws read
    obtain ⟨es, met, pay, v₀⟩ := table.views i old was
    obtain ⟨es₁, met₁, v₁, pairs⟩ := same_.views es met pay v₀
    obtain ⟨rfl, rfl⟩ := udpTxView_unique v₁ v
    exact ⟨old, es, met, was, v₀, pairs⟩
  constructor
  · exact kept.count.trans table.count
  · intro i row read
    obtain ⟨old, was, same_⟩ := kept.back laws read
    obtain ⟨es, met, pay, v⟩ := table.views i old was
    obtain ⟨es', met', v', _⟩ := same_.views es met pay v
    exact ⟨es', met', pay, v'⟩
  · intro i row read
    obtain ⟨old, was, same_⟩ := kept.back laws read
    exact same_.checks (table.checks i old was)
  · intro i row es met pay read v m there
    obtain ⟨old, es₀, met₀, was, v₀, pairs⟩ := viewed read v
    obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp there
    obtain ⟨m₀, at₀, pair⟩ := (udpMetas_settled_at pairs).2 m at_
    rw [pair.ends.1, pair.ends.2]
    exact table.families i old es₀ met₀ _ was v₀ m₀ (List.mem_of_getElem? at₀)
  · intro i row read held
    obtain ⟨old, was, same_⟩ := kept.back laws read
    obtain ⟨p, a, r, b⟩ := same_.settings
    rw [p, a, r]; exact table.holder i old was (b.symm.trans held)
  · intro i j row other read held there apart
    obtain ⟨old, was, same_⟩ := kept.back laws read
    obtain ⟨old', was', same'⟩ := kept.back laws there
    rw [same_.settings.1, same'.settings.1]
    exact table.alone i j old old' was (same_.settings.2.2.2.symm.trans held) was' apart
  · intro some_
    rw [boot]
    rcases some_ with some_ | ⟨i, row, read, held⟩
    · exact table.mode (.inl some_)
    · obtain ⟨old, was, same_⟩ := kept.back laws read
      exact table.mode (.inr ⟨i, old, was, same_.settings.2.2.2.symm.trans held⟩)
  · intro t here
    obtain ⟨old, was⟩ := table.present t here
    obtain ⟨new, read, _⟩ := kept.row _ old was
    exact ⟨new, read⟩
  · intro t here row es met pay read v
    obtain ⟨old, es₀, met₀, was, v₀, pairs⟩ := viewed read v
    obtain ⟨m, at_, entry⟩ := table.tracked t here old es₀ met₀ pay was v₀
    obtain ⟨m', at', pair⟩ := (udpMetas_settled_at pairs).1 m at_
    rw [pair.same_ ⟨_, _, _, _, _, entry.entryEq, entry.checkOf⟩] at at'
    exact ⟨m, at', entry⟩
  · intro i row es met pay k m read v at_ is_
    obtain ⟨old, es₀, met₀, was, v₀, pairs⟩ := viewed read v
    obtain ⟨m₀, at₀, pair⟩ := (udpMetas_settled_at pairs).2 m at_
    exact table.complete i old es₀ met₀ pay k m₀ was v₀ at₀ (pair.none_ is_)
  · exact table.ordered

theorem UdpTxPlain.settled (laws : RowsLawful (uRowsBs mem)) {u u' : UdpState} (plain : UdpTxPlain mem u)
    (views : ∀ i row, (uRowsBs mem).row u.rows i = ok (some row) → ∃ es met pay, UdpTxView mem row.tx es met pay)
    (kept : UdpRowsSettled mem u.rows u'.rows) (boot : u'.bootstrap = u.bootstrap)
    (waits : ∀ i old new, (uRowsBs mem).row u.rows i = ok (some old) → (uRowsBs mem).row u'.rows i = ok (some new) →
      new.wait_v6 ≠ .None → old.wait_v6 ≠ .None ∨ ∀ es met pay, UdpTxView mem old.tx es met pay →
        ∃ m o, es[0]? = some m ∧ m.remote = .V6 o) : UdpTxPlain mem u' := by
  have viewed : ∀ {i new es' met' pay'}, (uRowsBs mem).row u'.rows i = ok (some new) →
      UdpTxView mem new.tx es' met' pay' → ∃ old es met pay, (uRowsBs mem).row u.rows i = ok (some old) ∧
        UdpTxView mem old.tx es met pay ∧ List.Forall₂ UdpMetaSettled es es' := by
    intro i new es' met' pay' read v
    obtain ⟨old, was, same_⟩ := kept.back laws read
    obtain ⟨es, met, pay, v₀⟩ := views i old was
    obtain ⟨es₁, met₁, v₁, pairs⟩ := same_.views es met pay v₀
    obtain ⟨rfl, rfl⟩ := udpTxView_unique v₁ v
    exact ⟨old, es, met, _, was, v₀, pairs⟩
  refine ⟨fun i row es met pay read v m there => ?_, fun i row es met pay read v some_ => ?_,
    by rw [boot]; exact plain.mode⟩
  · obtain ⟨old, es₀, met₀, pay₀, was, v₀, pairs⟩ := viewed read v
    obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp there
    obtain ⟨m₀, at₀, pair⟩ := (udpMetas_settled_at pairs).2 m at_
    exact pair.outbound (plain.outbound i old es₀ met₀ pay₀ was v₀ m₀ (List.mem_of_getElem? at₀))
  · obtain ⟨old, es₀, met₀, pay₀, was, v₀, pairs⟩ := viewed read v
    obtain ⟨m₀, o, at₀, remote⟩ := (waits i old row was read some_).elim (plain.waits i old es₀ met₀ pay₀ was v₀)
      fun h => h es₀ met₀ pay₀ v₀
    obtain ⟨m', at', pair⟩ := (udpMetas_settled_at pairs).1 m₀ at₀
    exact ⟨m', o, at', pair.ends.2.trans remote⟩

/-- The first datagram `e` of row `slot` left. -/
theorem bootstrapUdp_left {n slot : Usize} {u u' : UdpState} {entries : List BootstrapUdpTracked}
    (table : BootstrapUdpTable mem n u entries) (plain : UdpTxPlain mem u) {row new : Socket U P} {e : Meta}
    {es es' : List Meta} {met met' : Slice Meta} {pay : Slice U8}
    (count : (uRowsBs mem).count u'.rows = (uRowsBs mem).count u.rows)
    (read : (uRowsBs mem).row u.rows slot = ok (some row)) (wrote : (uRowsBs mem).row u'.rows slot = ok (some new))
    (other : ∀ j, j ≠ slot → (uRowsBs mem).row u'.rows j = (uRowsBs mem).row u.rows j)
    (boot : u'.bootstrap = u.bootstrap)
    (kept : new.port = row.port ∧ new.address = row.address ∧ new.remote = row.remote ∧
      new.bootstrap = row.bootstrap)
    (checks : (new.checked4 = .Unchecked ∨ new.checked4 = .Held) ∧ (new.checked6 = .Unchecked ∨ new.checked6 = .Held))
    (wait : new.wait_v6 = .None) (was : UdpTxView mem row.tx (e :: es) met pay) (now : UdpTxView mem new.tx es' met' pay)
    (pairs : List.Forall₂ UdpMetaSettled es es') :
    BootstrapUdpTable mem n u' (bootstrapUdpPopped slot entries) ∧ UdpTxPlain mem u' := by
  constructor
  · refine table.pop count read wrote other boot kept checks was now (fun m there => ?_)
      (pairs.imp fun _ _ pair => ⟨pair.same_, pair.none_⟩)
    obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp there
    obtain ⟨m₀, at₀, pair⟩ := (udpMetas_settled_at pairs).2 m at_
    rw [pair.ends.1, pair.ends.2]
    exact table.families _ row _ met pay read was m₀ (List.mem_cons_of_mem _ (List.mem_of_getElem? at₀))
  · refine ⟨fun i r es₁ met₁ pay₁ h v m there => ?_, fun i r es₁ met₁ pay₁ h v some_ => ?_, by rw [boot]; exact plain.mode⟩
    · by_cases here : i = slot
      · subst here
        obtain rfl := Option.some.inj (Library.ok_inj (wrote.symm.trans h))
        obtain ⟨rfl, rfl⟩ := udpTxView_unique now v
        obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp there
        obtain ⟨m₀, at₀, pair⟩ := (udpMetas_settled_at pairs).2 m at_
        exact pair.outbound (plain.outbound _ row _ met _ read was m₀ (List.mem_cons_of_mem _ (List.mem_of_getElem? at₀)))
      · exact plain.outbound i r es₁ met₁ pay₁ ((other i here).symm.trans h) v m there
    · by_cases here : i = slot
      · subst here
        obtain rfl := Option.some.inj (Library.ok_inj (wrote.symm.trans h))
        exact (some_ wait).elim
      · exact plain.waits i r es₁ met₁ pay₁ ((other i here).symm.trans h) v some_

end StackGlue.Poll
