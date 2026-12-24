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

/-- The same rows and the same mode. -/
theorem bootstrapUdp_same (laws : RowsLawful (uRowsBs mem)) {n : Usize} {u u' : UdpState}
    {entries : List BootstrapUdpTracked} (table : BootstrapUdpTable mem n u entries) (plain : UdpTxPlain mem u)
    (rows : u'.rows = u.rows) (boot : u'.bootstrap = u.bootstrap) :
    BootstrapUdpTable mem n u' entries ∧ UdpTxPlain mem u' := by
  have kept : UdpRowsSettled mem u.rows u'.rows := by
    rw [rows]
    exact ⟨rfl, fun _ h => h, fun i old h => ⟨old, h, ⟨rfl, rfl, rfl, rfl⟩, id, fun es met pay v =>
      ⟨es, met, v, udpMetas_settled_refl es⟩⟩⟩
  refine ⟨table.settled laws kept boot, plain.settled laws table.views kept boot fun i old new was now some_ => ?_⟩
  rw [rows] at now
  obtain rfl := Option.some.inj (Library.ok_inj (was.symm.trans now))
  exact .inl some_

/-- One row `i` written back with its send queue, settings and wait as they were, or with
a wait that still stands for its first datagram. -/
theorem bootstrapUdp_row_settled (laws : RowsLawful (uRowsBs mem)) {n i : Usize} {u : UdpState}
    {entries : List BootstrapUdpTracked} (table : BootstrapUdpTable mem n u entries) (plain : UdpTxPlain mem u)
    {row new : Socket U P} {back : Option (Socket U P) → Rows}
    (access : (uRowsBs mem).row_mut u.rows i = ok (some row, back)) (settled : UdpRowSettled mem row new)
    (wait : new.wait_v6 ≠ .None → row.wait_v6 ≠ .None) :
    BootstrapUdpTable mem n { u with rows := back (some new) } entries ∧
      UdpTxPlain mem { u with rows := back (some new) } := by
  obtain ⟨_, _, read, access'⟩ := laws.1 u.rows i
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (access.symm.trans access')
  obtain ⟨count, each⟩ := laws.2.1 _ _ row back access new
  have kept : UdpRowsSettled mem u.rows ({ u with rows := back (some new) } : UdpState).rows := by
    refine ⟨count, fun j h => ?_, fun j old h => ?_⟩
    · exact ((each j).trans (ite_eq_right fun e => by subst e; cases Library.ok_inj (h.symm.trans read))).trans h
    · by_cases here : j = i
      · subst here
        obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans h))
        exact ⟨new, (each j).trans (ite_eq_left rfl), settled⟩
      · exact ⟨old, ((each j).trans (ite_eq_right here)).trans h, ⟨rfl, rfl, rfl, rfl⟩, id, fun es met pay v =>
          ⟨es, met, v, udpMetas_settled_refl es⟩⟩
  refine ⟨table.settled laws kept rfl, plain.settled laws table.views kept rfl fun j old new' was now some_ => ?_⟩
  by_cases here : j = i
  · subst here
    obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans was))
    obtain rfl := Option.some.inj (Library.ok_inj (((each j).trans (ite_eq_left rfl)).symm.trans now))
    exact .inl (wait some_)
  · obtain rfl := Option.some.inj (Library.ok_inj ((((each j).trans (ite_eq_right here)).trans was).symm.trans now))
    exact .inl some_

/-- Only the receive queue of one row was written. -/
theorem bootstrapUdp_rx_written (laws : RowsLawful (uRowsBs mem)) {n i : Usize} {u : UdpState}
    {entries : List BootstrapUdpTracked} (table : BootstrapUdpTable mem n u entries) (plain : UdpTxPlain mem u)
    {row : Socket U P} {back : Option (Socket U P) → Rows}
    (access : (uRowsBs mem).row_mut u.rows i = ok (some row, back)) (rx : Queue U P) :
    BootstrapUdpTable mem n { u with rows := back (some { row with rx := rx }) } entries ∧
      UdpTxPlain mem { u with rows := back (some { row with rx := rx }) } :=
  bootstrapUdp_row_settled laws table plain access
    ⟨⟨rfl, rfl, rfl, rfl⟩, id, fun es met _ v => ⟨es, met, v, udpMetas_settled_refl es⟩⟩ id

/-- Rows that read the same. -/
theorem udpRowsSettled_of_reads {before after : Rows} (count : (uRowsBs mem).count after = (uRowsBs mem).count before)
    (rows : ∀ i, (uRowsBs mem).row after i = (uRowsBs mem).row before i) : UdpRowsSettled mem before after :=
  ⟨count, fun i h => (rows i).trans h, fun i old h => ⟨old, (rows i).trans h, ⟨rfl, rfl, rfl, rfl⟩, id,
    fun es met _ v => ⟨es, met, v, udpMetas_settled_refl es⟩⟩⟩

theorem bootstrapUdp_reads_same (laws : RowsLawful (uRowsBs mem)) {n : Usize} {u u' : UdpState}
    {entries : List BootstrapUdpTracked} (table : BootstrapUdpTable mem n u entries) (plain : UdpTxPlain mem u)
    (count : (uRowsBs mem).count u'.rows = (uRowsBs mem).count u.rows)
    (rows : ∀ i, (uRowsBs mem).row u'.rows i = (uRowsBs mem).row u.rows i) (boot : u'.bootstrap = u.bootstrap) :
    BootstrapUdpTable mem n u' entries ∧ UdpTxPlain mem u' := by
  have kept := udpRowsSettled_of_reads (mem := mem) count rows
  refine ⟨table.settled laws kept boot, plain.settled laws table.views kept boot fun i old new was now some_ => ?_⟩
  obtain rfl := Option.some.inj (Library.ok_inj (((rows i).trans was).symm.trans now))
  exact .inl some_

/-- The send queues across a rewrite of checks alone. -/
theorem UdpTxPlain.recheck (laws : RowsLawful (uRowsBs mem)) {u u' : UdpState} (plain : UdpTxPlain mem u)
    (views : ∀ i row, (uRowsBs mem).row u.rows i = ok (some row) → ∃ es met pay, UdpTxView mem row.tx es met pay)
    {f : Meta → Meta} (kept : UdpRowsRechecked mem f u.rows u'.rows) (boot : u'.bootstrap = u.bootstrap)
    (remote : ∀ m, (f m).remote = m.remote)
    (outbound : ∀ m, (∃ port check tos hop df, m.entry = .Outbound port check tos hop df) →
      ∃ port check tos hop df, (f m).entry = .Outbound port check tos hop df) : UdpTxPlain mem u' := by
  have viewed : ∀ {i new es' met' pay'}, (uRowsBs mem).row u'.rows i = ok (some new) →
      UdpTxView mem new.tx es' met' pay' → ∃ old es met pay, (uRowsBs mem).row u.rows i = ok (some old) ∧
        new.wait_v6 = old.wait_v6 ∧ UdpTxView mem old.tx es met pay ∧ es' = es.map f := by
    intro i new es' met' pay' read v
    obtain ⟨old, was, same_, rest⟩ := kept.back laws read
    obtain ⟨es, met, pay, v₀⟩ := views i old was
    obtain ⟨met₁, v₁⟩ := rest es met pay v₀
    exact ⟨old, es, met, pay, was, by rw [same_], v₀, (udpTxView_unique v₁ v).1⟩
  refine ⟨fun i row es met pay read v m there => ?_, fun i row es met pay read v some_ => ?_,
    by rw [boot]; exact plain.mode⟩
  · obtain ⟨old, es₀, met₀, pay₀, was, _, v₀, rfl⟩ := viewed read v
    obtain ⟨m₀, there₀, rfl⟩ := List.mem_map.mp there
    exact outbound m₀ (plain.outbound i old es₀ met₀ pay₀ was v₀ m₀ there₀)
  · obtain ⟨old, es₀, met₀, pay₀, was, wait, v₀, rfl⟩ := viewed read v
    obtain ⟨m₀, o, at₀, v6⟩ := plain.waits i old es₀ met₀ pay₀ was v₀ (by rw [← wait]; exact some_)
    exact ⟨f m₀, o, by rw [List.getElem?_map, at₀]; rfl, (remote m₀).trans v6⟩

/-- Row `slot` gained an outbound entry last. -/
theorem UdpTxPlain.push {slot : Usize} {u u' : UdpState} (plain : UdpTxPlain mem u) {row : Socket U P}
    {tx : Queue U P} {es : List Meta} {met met' : Slice Meta} {pay pay' : Slice U8} {waited : List Meta} {m : Meta}
    (read : (uRowsBs mem).row u.rows slot = ok (some row))
    (wrote : (uRowsBs mem).row u'.rows slot = ok (some { row with tx := tx }))
    (other : ∀ j, j ≠ slot → (uRowsBs mem).row u'.rows j = (uRowsBs mem).row u.rows j)
    (boot : u'.bootstrap = u.bootstrap) (was : UdpTxView mem row.tx es met pay)
    (now : UdpTxView mem tx (waited ++ [m]) met' pay')
    (older : waited.map (UdpLayerTop.waitingOf pay'.val) = es.map (UdpLayerTop.waitingOf pay.val))
    (outbound : ∃ port check tos hop df, m.entry = .Outbound port check tos hop df) : UdpTxPlain mem u' := by
  refine ⟨fun i r es₁ met₁ pay₁ h v x there => ?_, fun i r es₁ met₁ pay₁ h v some_ => ?_, by rw [boot]; exact plain.mode⟩
  · by_cases here : i = slot
    · subst here
      obtain rfl := Option.some.inj (Library.ok_inj (wrote.symm.trans h))
      obtain ⟨rfl, rfl⟩ := udpTxView_unique now v
      rcases List.mem_append.mp there with there | there
      · obtain ⟨m₀, old, same_⟩ := UdpLayerTop.older_mem older there
        rw [(UdpLayerTop.Waiting.mk.inj same_).2.2.2.2.1]
        exact plain.outbound i row es met pay read was m₀ old
      · obtain rfl := List.mem_singleton.mp there; exact outbound
    · exact plain.outbound i r es₁ met₁ pay₁ ((other i here).symm.trans h) v x there
  · by_cases here : i = slot
    · subst here
      obtain rfl := Option.some.inj (Library.ok_inj (wrote.symm.trans h))
      obtain ⟨rfl, rfl⟩ := udpTxView_unique now v
      obtain ⟨x, o, at_, v6⟩ := plain.waits i row es met pay read was some_
      obtain ⟨x', now_, same_⟩ := UdpLayerTop.older_get older at_
      exact ⟨x', o, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp now_).1]; exact now_,
        (UdpLayerTop.Waiting.mk.inj same_).2.1.trans v6⟩
    · exact plain.waits i r es₁ met₁ pay₁ ((other i here).symm.trans h) v some_

/-- The free octets of row `slot`'s send queue were written: each queued datagram is the
same, with its octets. -/
theorem bootstrapUdp_refilled {n slot : Usize} {u u' : UdpState} {entries : List BootstrapUdpTracked}
    (table : BootstrapUdpTable mem n u entries) (plain : UdpTxPlain mem u) {row : Socket U P} {tx : Queue U P}
    {es : List Meta} {met met' : Slice Meta} {pay pay' : Slice U8}
    (count : (uRowsBs mem).count u'.rows = (uRowsBs mem).count u.rows)
    (read : (uRowsBs mem).row u.rows slot = ok (some row))
    (wrote : (uRowsBs mem).row u'.rows slot = ok (some { row with tx := tx }))
    (other : ∀ j, j ≠ slot → (uRowsBs mem).row u'.rows j = (uRowsBs mem).row u.rows j)
    (boot : u'.bootstrap = u.bootstrap) (was : UdpTxView mem row.tx es met pay) (now : UdpTxView mem tx es met' pay')
    (octets : ∀ e ∈ es, octetsOf pay'.val e = octetsOf pay.val e) :
    BootstrapUdpTable mem n u' entries ∧ UdpTxPlain mem u' := by
  have rebuilt : ∀ {i r}, (uRowsBs mem).row u'.rows i = ok (some r) → ∃ old tx', r = { old with tx := tx' } ∧
      (uRowsBs mem).row u.rows i = ok (some old) ∧ ∀ es₁ met₁ pay₁, UdpTxView mem tx' es₁ met₁ pay₁ →
        ∃ met₀ pay₀, UdpTxView mem old.tx es₁ met₀ pay₀ ∧ ∀ e ∈ es₁, octetsOf pay₁.val e = octetsOf pay₀.val e := by
    intro i r h
    by_cases here : i = slot
    · subst here
      obtain rfl := Option.some.inj (Library.ok_inj (wrote.symm.trans h))
      refine ⟨row, tx, rfl, read, fun es₁ met₁ pay₁ v => ?_⟩
      obtain ⟨rfl, rfl⟩ := udpTxView_unique now v
      exact ⟨met, pay, was, octets⟩
    · exact ⟨r, r.tx, rfl, (other i here).symm.trans h, fun es₁ met₁ pay₁ v => ⟨met₁, pay₁, v, fun _ _ => rfl⟩⟩
  have kept : ∀ {i old}, (uRowsBs mem).row u.rows i = ok (some old) →
      ∃ r, (uRowsBs mem).row u'.rows i = ok (some r) := by
    intro i old h
    by_cases here : i = slot
    · subst here; exact ⟨_, wrote⟩
    · exact ⟨old, (other i here).trans h⟩
  refine ⟨⟨count.trans table.count, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, table.ordered⟩, ⟨?_, ?_, by rw [boot]; exact plain.mode⟩⟩
  · intro i r h
    by_cases here : i = slot
    · subst here
      obtain rfl := Option.some.inj (Library.ok_inj (wrote.symm.trans h))
      exact ⟨_, _, _, now⟩
    · exact table.views i r ((other i here).symm.trans h)
  · intro i r h
    obtain ⟨old, _, rfl, o, _⟩ := rebuilt h
    exact table.checks i old o
  · intro i r es₁ met₁ pay₁ h v
    obtain ⟨old, _, rfl, o, views⟩ := rebuilt h
    obtain ⟨met₀, pay₀, v₀, _⟩ := views es₁ met₁ pay₁ v
    exact table.families i old es₁ met₀ pay₀ o v₀
  · intro i r h held
    obtain ⟨old, _, rfl, o, _⟩ := rebuilt h
    exact table.holder i old o held
  · intro i j r x h held there apart
    obtain ⟨old, _, rfl, o, _⟩ := rebuilt h
    obtain ⟨old', _, rfl, o', _⟩ := rebuilt there
    exact table.alone i j old old' o held o' apart
  · rw [boot]
    refine fun some_ => table.mode (some_.imp id fun ⟨i, r, h, held⟩ => ?_)
    obtain ⟨old, _, rfl, o, _⟩ := rebuilt h
    exact ⟨i, old, o, held⟩
  · intro t here
    obtain ⟨old, o⟩ := table.present t here
    exact kept o
  · intro t here r es₁ met₁ pay₁ h v
    obtain ⟨old, _, rfl, o, views⟩ := rebuilt h
    obtain ⟨met₀, pay₀, v₀, same_⟩ := views es₁ met₁ pay₁ v
    obtain ⟨m, at_, entry⟩ := table.tracked t here old es₁ met₀ pay₀ o v₀
    exact ⟨m, at_, { entry with octetsEq := (same_ m (List.mem_of_getElem? at_)).trans entry.octetsEq }⟩
  · intro i r es₁ met₁ pay₁ k m h v
    obtain ⟨old, _, rfl, o, views⟩ := rebuilt h
    obtain ⟨met₀, pay₀, v₀, _⟩ := views es₁ met₁ pay₁ v
    exact table.complete i old es₁ met₀ pay₀ k m o v₀
  · intro i r es₁ met₁ pay₁ h v
    obtain ⟨old, _, rfl, o, views⟩ := rebuilt h
    obtain ⟨met₀, pay₀, v₀, _⟩ := views es₁ met₁ pay₁ v
    exact plain.outbound i old es₁ met₀ pay₀ o v₀
  · intro i r es₁ met₁ pay₁ h v
    obtain ⟨old, _, rfl, o, views⟩ := rebuilt h
    obtain ⟨met₀, pay₀, v₀, _⟩ := views es₁ met₁ pay₁ v
    exact plain.waits i old es₁ met₀ pay₀ o v₀

end StackGlue.Poll
