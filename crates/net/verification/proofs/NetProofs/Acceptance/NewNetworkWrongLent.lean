import NetProofs.Acceptance.HeapWitness
import NetProofs.Acceptance.RowsRead
import NetProofs.Acceptance.Sample

/-! # Networks on lent memory that do not meet the statement

First a heap that does what `Lends` asks, so that the statement speaks of a run. Then the wrong calls:
sizes that are not what the network needs, and a `build_in` that does not look at the size, or looks at it before the
device, or sees only the first group of `Limits::tcp`, or takes the sizes of the two buffers for each other.

Proofs do not know the size of a type, so they cannot tell that the limits here have a size. That, and that it is not
0, is a premise. `crates/net/tests/suite/accept_new_network_lent.rs` runs it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll SameVec
open fictionet_block.room (octets)
open fictionet_block.region (Borrowed)

set_option autoImplicit false

namespace NetAccept

/-! ## A heap that lends -/

/-- What is left when room for `n` values of `T` is taken from `left` octets; none when they are not enough. -/
def rest (T : Type) (n : Usize) (left : Nat) : Option Nat :=
  (octets T Borrowed n).bind fun one => if one.val ≤ left then some (left - one.val) else none

/-- A heap that grants while its octets are enough. Its state is its log, and the octets left. -/
def lent : fictionet_net.iface.heap.Heap (List Event × Nat) Borrowed where
  LATER := ok true
  places := fun {T} _ h n value => ok (match rest T n h.2 with
    | some left => (some (same value n), h.1 ++ [.granted T n], left)
    | none => (none, h.1 ++ [.refused], h.2))
  room := fun {T} h n => ok (match rest T n h.2 with
    | some left => (some ⟨alloc.vec.Vec.new T, n⟩, h.1 ++ [.granted T n], left)
    | none => (none, h.1 ++ [.refused], h.2))
  grow := fun h table _ => ok (false, h, table)
  give_back := fun h held => ok (h.1 ++ [.back held], h.2)

theorem lent_keeps : Keeps lent (·.1) where
  places {T} _ _ h n value := by
    cases is : rest T n h.2 with
    | some left => exact .inl ⟨same value n, (h.1 ++ [.granted T n], left), by simp [lent, is], same_val value n, rfl⟩
    | none => exact .inr ⟨(h.1 ++ [.refused], h.2), by simp [lent, is], rfl⟩
  room {T} h n := by
    cases is : rest T n h.2 with
    | some left => exact .inl ⟨(h.1 ++ [.granted T n], left), by simp [lent, is], rfl⟩
    | none => exact .inr ⟨(h.1 ++ [.refused], h.2), by simp [lent, is], rfl⟩
  give_back _ _ := ⟨_, rfl, rfl⟩

private theorem rest_of {T : Type} {n one : Usize} {left : Nat} (enough : EnoughFor T Borrowed n one) (has : one.val ≤ left) :
    rest T n left = some (left - one.val) := by
  have is : octets T Borrowed n = some one := Library.ok_inj enough
  simp [rest, is, has]

theorem lent_lends : Lends lent (·.2) where
  places {T} _ _ h n one value enough has :=
    ⟨same value n, (h.1 ++ [.granted T n], h.2 - one.val), by simp [lent, rest_of enough has], by simp only; omega⟩
  room {T} h n one enough has :=
    ⟨⟨alloc.vec.Vec.new T, n⟩, (h.1 ++ [.granted T n], h.2 - one.val), by simp [lent, rest_of enough has],
      by simp only; omega⟩

/-! ## The wrong calls -/

/-- `native`, whose `try_memory_bytes` answers another number. -/
def resized (other : Usize → Result Usize) : Makers.{1} :=
  { calls with tryMemoryBytes := fun limits => do
      let sized ← calls.tryMemoryBytes limits
      match sized with
      | .Ok octets => let octets ← other octets; ok (.Ok octets)
      | .Err why => ok (.Err why) }

/-- One octet less than the network needs. -/
def oneShort := resized (· - 1#usize)
/-- One octet more. -/
def oneOver := resized (· + 1#usize)
/-- `build_in` takes any memory for one of as many octets as can be. -/
def skipsSize : Makers.{1} :=
  { calls with buildIn := fun driver heap b _ h device now => calls.buildIn driver heap b core.num.Usize.MAX h device now }

/-- `build_in` looks at the size before the device. -/
def sizeFirst : Makers.{1} :=
  { calls with buildIn := fun driver heap b octets h device now => do
      let sized ← calls.tryMemoryBytes b.memory
      match sized with
      | .Ok needed =>
        if octets < needed then ok (.Err (.TooSmall needed), h, device) else calls.buildIn driver heap b octets h device now
      | .Err _ => calls.buildIn driver heap b octets h device now }

/-- What blocks need together is one number. -/
theorem EnoughForAll.one {blocks : List (Usize × Type × Usize)} : ∀ {m n}, EnoughForAll blocks m → EnoughForAll blocks n → m = n := by
  induction blocks with
  | nil => rintro _ _ rfl rfl; rfl
  | cons block rest ih =>
    rintro _ _ ⟨one, more, is, all, rfl⟩ ⟨one', more', is', all', rfl⟩
    cases Library.ok_inj (is.symm.trans is')
    rw [ih all all']

/-- The sockets of groups have memory of one size. -/
private theorem rows_one {groups : List (Usize × TcpSizes)} {places places' : List sockets.layout.TcpPlaces}
    (first : List.Forall₂ (fun group row => PlacesFor group.2 row) groups places)
    (second : List.Forall₂ (fun group row => PlacesFor group.2 row) groups places') : places = places' := by
  induction first generalizing places' with
  | nil => cases second; rfl
  | cons one _ ih => cases second with | cons one' rest' => rw [one.one one', ih rest']

theorem Needs.one {limits : NetLimits} {m n : Nat} (first : Needs limits m) (second : Needs limits n) : m = n := by
  obtain ⟨_, _, _, _, _, _, _, _, rows, tcp, udp, neighbours, notices, reassembly, messages, bytes, all⟩ := first
  obtain ⟨_, _, _, _, _, _, _, _, rows', tcp', udp', neighbours', notices', reassembly', messages', bytes', all'⟩ := second
  obtain rfl := rows_one rows rows'
  cases UScalar.eq_of_val_eq (tcp.trans tcp'.symm)
  cases UScalar.eq_of_val_eq (udp.trans udp'.symm)
  cases UScalar.eq_of_val_eq (neighbours.trans neighbours'.symm)
  cases UScalar.eq_of_val_eq (notices.trans notices'.symm)
  cases UScalar.eq_of_val_eq (reassembly.trans reassembly'.symm)
  cases UScalar.eq_of_val_eq (messages.trans messages'.symm)
  cases UScalar.eq_of_val_eq (bytes.trans bytes'.symm)
  exact all.one all'

variable {needed : Usize}

private theorem resized_refuted {other : Usize → Result Usize} (differs : ∀ octets, other octets ≠ ok octets)
    (right : NewNetworkMeets native.{1}) (size : calls.tryMemoryBytes few = ok (.Ok needed)) :
    ¬ NewNetworkMeets (resized other) := by
  intro meets
  obtain ⟨sized, run, told⟩ := meets.sizes few
  obtain ⟨_, ran, needs⟩ := right.sizes few
  cases Library.ok_inj (size.symm.trans ran)
  obtain ⟨_, ran, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj (size.symm.trans ran)
  obtain ⟨octets, is, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  obtain rfl : octets = needed := UScalar.eq_of_val_eq (told.2.2.one needs.2.2)
  exact differs _ is

theorem oneShort_refuted (right : NewNetworkMeets native.{1}) (size : calls.tryMemoryBytes few = ok (.Ok needed)) :
    ¬ NewNetworkMeets oneShort :=
  resized_refuted (fun octets is => by
    have := UScalar.sub_equiv octets 1#usize
    rw [is] at this
    simp at this) right size

theorem oneOver_refuted (right : NewNetworkMeets native.{1}) (size : calls.tryMemoryBytes few = ok (.Ok needed)) :
    ¬ NewNetworkMeets oneOver :=
  resized_refuted (fun octets is => by
    have := (UScalar.add_equiv octets 1#usize)
    rw [is] at this
    simp at this) right size

theorem skipsSize_refuted (right : NewNetworkMeets native.{1}) (size : calls.tryMemoryBytes few = ok (.Ok needed)) (some_ : 0#usize < needed) :
    ¬ NewNetworkMeets skipsSize := by
  intro meets
  -- No octet is not enough, and must be told so.
  obtain ⟨sized, ran, run⟩ := meets.buildIn (quiet (bareCaps 1500#usize)) lent _ _ lent_keeps lent_lends
    lentPlain 0#usize ([], Usize.max) false _ (Nat.zero_le _) rfl ⟨0#u64⟩
  cases Library.ok_inj (size.symm.trans ran)
  replace run := cast (ite_eq_left some_) (run.2 serves_bare)
  -- With as many as can be, there is no such answer.
  have most : (core.num.Usize.MAX : Usize).val = Usize.max := by scalar_tac
  obtain ⟨sized, ran, built⟩ := right.buildIn (quiet (bareCaps 1500#usize)) lent _ _ lent_keeps lent_lends
    lentPlain core.num.Usize.MAX ([], Usize.max) false _ most.le rfl ⟨0#u64⟩
  cases Library.ok_inj (size.symm.trans ran)
  have enough : ¬ core.num.Usize.MAX < needed := by scalar_tac
  obtain ⟨⟨answer, _, _, ran, -, told, -⟩, -⟩ := cast (ite_eq_right enough) (built.2 serves_bare)
  cases (Prod.mk.inj (Library.ok_inj (ran.symm.trans run))).1
  exact told

theorem sizeFirst_refuted (size : calls.tryMemoryBytes few = ok (.Ok needed)) (some_ : 0#usize < needed) :
    ¬ NewNetworkMeets sizeFirst := by
  intro meets
  obtain ⟨_, _, told, -⟩ := meets.buildIn (quiet (bareCaps 60#usize)) lent _ _ lent_keeps lent_lends
    lentPlain 0#usize ([], 0) false _ (Nat.zero_le _) rfl ⟨0#u64⟩
  have some_ : 0 < needed.val := some_
  simpa [sizeFirst, size, lentPlain, some_] using told serves_no_short

/-! ## The groups -/

/-- `build_in` makes the TCP sockets of other groups than those of the limits. -/
def regrouped (groups : Slice (Usize × TcpSizes) → Slice (Usize × TcpSizes)) : Makers.{1} :=
  { calls with buildIn := fun {_ _ acquire} driver heap b octets h device now =>
      calls.buildIn (acquire := acquire) driver heap { b with memory := { b.memory with tcp := groups b.memory.tcp } } octets h device now }

/-- The first group, and no other. -/
def firstGroup (groups : Slice (Usize × TcpSizes)) : Slice (Usize × TcpSizes) :=
  .from (groups.val.take 1) (by simp)
/-- As many sockets in each group, all of the sizes of the first. -/
def firstSizes (groups : Slice (Usize × TcpSizes)) : Slice (Usize × TcpSizes) :=
  .from (groups.val.map fun group => (group.1, (groups.val.head?.getD group).2)) (by simp)

/-- Each socket's receive buffer has the size asked for its send buffer, and the other way round. -/
def swapped (groups : Slice (Usize × TcpSizes)) : Slice (Usize × TcpSizes) :=
  .from (groups.val.map fun group =>
    (group.1, { group.2 with receive_bytes := group.2.send_bytes, send_bytes := group.2.receive_bytes })) (by simp)

/-- `Limits` with three connections that have no buffers and three that have 1024 and 512 octets. The test
`accept_the_memory_a_network_needs` shows that they have a size. -/
def mixed : NetLimits where
  tcp := .from [(3#usize, ⟨0#usize, 0#usize, 0#usize⟩), (3#usize, ⟨1024#usize, 512#usize, 256#usize⟩)] (by scalar_tac)
  udp := .from [] (by simp)
  resets := 4#usize
  neighbors := .ForSockets
  packet_bytes := 1500#usize
  icmp_messages := 16#usize

/-- The octets of the receive buffer of each connection, the first group's first. -/
def received (limits : NetLimits) : List Nat := (eachOf limits.tcp).map (·.receive_bytes.val)

/-- A builder on these limits. -/
private abbrev on (limits : NetLimits) : Builder NetLimits false := { lentPlain with memory := limits }

/-- What `build_in` answers on these limits and as many octets as can be. -/
private abbrev onAll (make : Makers.{1}) (limits : NetLimits) :=
  make.buildIn (quiet (bareCaps 1500#usize)) lent (on limits) core.num.Usize.MAX ([], Usize.max) false ⟨0#u64⟩

/-- What the statement says of that answer. -/
private theorem on_all {make : Makers.{1}} (meets : NewNetworkMeets make) (limits : NetLimits) :
    ∃ sized, make.tryMemoryBytes limits = ok sized ∧ match sized with
      | .Err why => onAll make limits = ok (.Err (.Layout why), ([], Usize.max), false)
      | .Ok _ => Builds (quiet (bareCaps 1500#usize)) (noHeap_grows _) (·.1) (on limits) limits (bareCaps 1500#usize)
          ([], Usize.max) ((), (), ()) false ⟨0#u64⟩ (onAll make limits) ∧
          ∀ h dev, onAll make limits ≠ ok (.Err .Allocation, h, dev) := by
  have most : (core.num.Usize.MAX : Usize).val = Usize.max := by scalar_tac
  obtain ⟨sized, ran, run⟩ := meets.buildIn (quiet (bareCaps 1500#usize)) lent _ _ lent_keeps lent_lends
    (on limits) core.num.Usize.MAX ([], Usize.max) false _ most.le rfl ⟨0#u64⟩
  refine ⟨sized, ran, ?_⟩
  cases sized with
  | Err _ => exact run.2 serves_bare
  | Ok needed => exact cast (ite_eq_right (by scalar_tac)) (run.2 serves_bare)

/-- A network has the receive buffers that the limits ask for. -/
private theorem has_received {make : Makers.{1}} (meets : NewNetworkMeets make) {limits : NetLimits} {net h}
    (run : onAll make limits = ok (.Ok net, h, false)) :
    net.sockets.tcp.host.rows.table.written.slice.val.map (·.recv_buffer.storage.slice.val.length) = received limits := by
  obtain ⟨_ | _, -, told⟩ := on_all meets limits
  · obtain ⟨⟨_, _, _, ran, -, -, starts⟩, -⟩ := told
    obtain ⟨_, _, _, -, -, new, -, start, made⟩ := starts net (Prod.mk.inj (Library.ok_inj (ran.symm.trans run))).1
    obtain ⟨count, rows⟩ := rows_shown start new (congrArg (·.rows) made.tcpRows) made.cookieKey
    have counted := net.sockets.tcp.host.rows.table.written.slice.property
    refine List.ext_getElem (by rw [List.length_map, received, List.length_map]; exact count) fun i there _ => ?_
    rw [List.length_map] at there
    obtain ⟨_, among, places, sizes, long, -⟩ := rows (Usize.ofNatCore i (by scalar_tac)) _ (List.getElem?_eq_getElem there)
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp among
    obtain ⟨later, -⟩ | ⟨-, places⟩ := sizes
    · cases Library.ok_inj ((noHeap_later _).symm.trans later)
    · simpa [received] using long.trans (congrArg (·.val) places.receive)
  · cases Library.ok_inj (told.symm.trans run)

/-- A builder that meets the statement makes a network of these limits. -/
private theorem mixed_made {make : Makers.{1}} (meets : NewNetworkMeets make) (size : make.tryMemoryBytes mixed = ok (.Ok needed)) :
    ∃ net h, onAll make mixed = ok (.Ok net, h, false) := by
  obtain ⟨sized, ran, told⟩ := on_all meets mixed
  cases Library.ok_inj (size.symm.trans ran)
  obtain ⟨⟨answer, h, _, run, -, right, -⟩, granted⟩ := told
  obtain ⟨taken, fits⟩ : Taken mixed ∧ Fits mixed := by
    obtain ⟨_, ran, sized⟩ := meets.sizes mixed
    cases Library.ok_inj (size.symm.trans ran)
    exact ⟨sized.1, sized.2.1⟩
  have numbered : RowsNumbered mixed := by
    simp [RowsNumbered, eachOf, mixed, Slice.from_val]
    scalar_tac
  match answer, right with
  | .Ok net, _ => exact ⟨net, h, run⟩
  | .Err .Device, no => exact (no.1 serves_bare).elim
  | .Err (.Layout .InvalidConfig), no => exact (no.2.1 taken).elim
  | .Err (.Layout .Overflow), no => exact (no.2.1 fits).elim
  | .Err .Allocation, _ => exact (granted _ _ run).elim
  | .Err .ArenasRefused, no => exact (no.2.2.2.1 numbered).elim

/-- Limits and the groups that such a builder makes of them have one run, and ask for other buffers. -/
private theorem regrouped_refuted {groups : Slice (Usize × TcpSizes) → Slice (Usize × TcpSizes)}
    (size : calls.tryMemoryBytes mixed = ok (.Ok needed)) (again : groups (groups mixed.tcp) = groups mixed.tcp)
    (others : received { mixed with tcp := groups mixed.tcp } ≠ received mixed) : ¬ NewNetworkMeets (regrouped groups) := by
  intro meets
  obtain ⟨net, h, run⟩ := mixed_made meets size
  have same : onAll (regrouped groups) { mixed with tcp := groups mixed.tcp } = ok (.Ok net, h, false) := by
    simpa only [onAll, regrouped, again] using run
  exact others ((has_received meets same).symm.trans (has_received meets run))

theorem firstGroup_refuted (size : calls.tryMemoryBytes mixed = ok (.Ok needed)) :
    ¬ NewNetworkMeets (regrouped firstGroup) :=
  regrouped_refuted size (by simp [firstGroup, Slice.from_val, List.take_take])
    (by simp [received, eachOf, firstGroup, mixed, Slice.from_val])

theorem firstSizes_refuted (size : calls.tryMemoryBytes mixed = ok (.Ok needed)) :
    ¬ NewNetworkMeets (regrouped firstSizes) :=
  regrouped_refuted size (by simp [firstSizes, mixed, Slice.from_val])
    (by simp [received, eachOf, firstSizes, mixed, Slice.from_val])

theorem swapsCapacities_refuted (right : NewNetworkMeets native.{1}) (size : calls.tryMemoryBytes mixed = ok (.Ok needed)) :
    ¬ NewNetworkMeets (regrouped swapped) := by
  intro meets
  obtain ⟨net, h, run⟩ := mixed_made meets size
  have asked := (has_received right (limits := { mixed with tcp := swapped mixed.tcp }) run).symm.trans (has_received meets run)
  simp [received, eachOf, swapped, mixed, Slice.from_val] at asked

#print axioms lent_keeps
#print axioms lent_lends
#print axioms oneShort_refuted
#print axioms oneOver_refuted
#print axioms skipsSize_refuted
#print axioms sizeFirst_refuted

end NetAccept
