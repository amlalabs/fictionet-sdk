import NetProofs.Lemmas.Calls.OwnedOn
import StackProofs.Lemmas.SliceWalk

/-! # How many octets a network needs

The one place the bodies of `iface::borrowed::octets`, of its loops and of `and` are opened. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open NetCalls
open SameVec (thenOk)
open SliceWalk (at_end at_next)
open fictionet_block.region (Borrowed)

set_option autoImplicit false

namespace NetAccept

variable {blocks : List (Usize × Type × Usize)}

/-- `sum` is what `blocks` need together, or none when that is more than any memory has. -/
private def Sums (blocks : List (Usize × Type × Usize)) : Option Usize → Prop
  | some sum => EnoughForAll blocks sum
  | none => ∀ total, EnoughForAll blocks total → Usize.max < total

private theorem enough_append {times places : Usize} {T : Type} : ∀ {blocks total},
    EnoughForAll (blocks ++ [(times, T, places)]) total ↔
      ∃ sum one, EnoughForAll blocks sum ∧ EnoughFor T Borrowed places one ∧ total = sum + times.val * one.val := by
  intro blocks
  induction blocks with
  | nil => simp [EnoughForAll]
  | cons block rest ih =>
    intro total
    simp only [List.cons_append, EnoughForAll, ih]
    constructor
    · rintro ⟨first, _, is, ⟨sum, one, all, last, rfl⟩, rfl⟩
      exact ⟨_, one, ⟨first, sum, is, all, rfl⟩, last, by ring⟩
    · rintro ⟨_, one, ⟨first, sum, is, all, rfl⟩, last, rfl⟩
      exact ⟨first, _, is, ⟨sum, one, all, last, rfl⟩, by ring⟩

/-- The number is what the blocks cost, so there is one. -/
private theorem cost_all : ∀ {blocks total}, EnoughForAll blocks total →
    ((blocks.map fun block => block.1.val • costOf block.2.1 Borrowed block.2.2).sum : ℕ∞) = total := by
  intro blocks
  induction blocks with
  | nil => rintro _ rfl; rfl
  | cons block rest ih =>
    rintro _ ⟨one, more, enough, all, rfl⟩
    simp only [List.map_cons, List.sum_cons, ih all, costOf_enough enough]
    simp

private theorem EnoughForAll.one {m n : Nat} (first : EnoughForAll blocks m) (second : EnoughForAll blocks n) : m = n :=
  Nat.cast_inj.mp ((cost_all first).symm.trans (cost_all second))

/-- `and` adds `times` blocks to the sum. -/
private theorem and_adds (T : Type) (times places : Usize) {sum : Option Usize} (sums : Sums blocks sum) :
    ∃ more, fictionet_net.iface.borrowed.and T Borrowed sum times places = ok more ∧
      Sums (blocks ++ [(times, T, places)]) more := by
  unfold fictionet_net.iface.borrowed.and
  cases sum with
  | none =>
    refine ⟨none, thenOk (a := fictionet_block.room.octets T Borrowed places) rfl rfl, fun total all => ?_⟩
    obtain ⟨before, _, first, _, rfl⟩ := enough_append.mp all
    have := sums before first
    omega
  | some sum =>
    cases is : fictionet_block.room.octets T Borrowed places with
    | none =>
      refine ⟨none, thenOk (congrArg ok is) rfl, fun total all => ?_⟩
      obtain ⟨_, _, _, enough, _⟩ := enough_append.mp all
      cases is.symm.trans (Library.ok_inj enough)
    | some one =>
      have product := Usize.checked_mul_bv_spec one times
      cases mul : one.checked_mul times with
      | none =>
        refine ⟨none, thenOk (congrArg ok is) (thenOk (congrArg ok mul) rfl), fun total all => ?_⟩
        obtain ⟨_, _, _, enough, rfl⟩ := enough_append.mp all
        cases is.symm.trans (Library.ok_inj enough)
        rw [mul, Nat.mul_comm] at product
        exact product.trans_le (Nat.le_add_left _ _)
      | some all =>
        refine ⟨_, thenOk (congrArg ok is) (thenOk (congrArg ok mul) rfl), ?_⟩
        rw [mul, Nat.mul_comm] at product
        have total := Usize.checked_add_bv_spec sum all
        cases add : sum.checked_add all with
        | none =>
          intro n needs
          obtain ⟨before, _, first, enough, rfl⟩ := enough_append.mp needs
          cases is.symm.trans (Library.ok_inj enough)
          rw [add, product.2.1] at total
          rwa [first.one sums]
        | some more =>
          rw [add, product.2.1] at total
          exact enough_append.mpr ⟨_, one, sums, congrArg ok is, total.2.1⟩

/-- A step of the sum, and the rest on what it gives. -/
private theorem and_then {T Out : Type} {sum : Option Usize} {times places : Usize} {f : Option Usize → Result Out}
    {good : Result Out → Prop} (sums : Sums blocks sum)
    (rest : ∀ sum, Sums (blocks ++ [(times, T, places)]) sum → good (f sum)) :
    good (do let sum ← fictionet_net.iface.borrowed.and T Borrowed sum times places; f sum) := by
  obtain ⟨more, run, sums⟩ := and_adds T times places sums
  rw [run, bind_ok]
  exact rest more sums

/-- The order of the blocks does not matter. -/
private theorem EnoughForAll.perm {a b : List (Usize × Type × Usize)} (same : a.Perm b) :
    ∀ {total}, EnoughForAll a total → EnoughForAll b total := by
  induction same with
  | nil => exact id
  | cons _ _ ih => exact fun ⟨one, more, enough, all, is⟩ => ⟨one, more, enough, ih all, is⟩
  | swap =>
    rintro _ ⟨one, _, enough, ⟨two, more, enough', all, rfl⟩, rfl⟩
    exact ⟨two, _, enough', ⟨one, more, enough, all, rfl⟩, by ring⟩
  | trans _ _ first second => exact second ∘ first

/-! ## The blocks of the groups -/

/-- The loop of `udp_octets` adds the blocks of the groups `left`. -/
private theorem udp_octets_adds {groups : Slice (Usize × UdpSizes)} {left : List (Usize × UdpSizes)} :
    ∀ {blocks sum i}, Sums blocks sum → groups.val.drop i.val = left →
      ∃ more, fictionet_net.iface.borrowed.udp_octets_loop Borrowed sum groups i = ok more ∧
        Sums (blocks ++ left.flatMap udpBlocks) more := by
  induction left with
  | nil =>
    intro blocks sum i sums left
    exact ⟨sum, by rw [fictionet_net.iface.borrowed.udp_octets_loop]; exact ite_eq_right (at_end left), by simpa using sums⟩
  | cons group rest ih =>
    intro blocks sum i sums left
    obtain ⟨more, read, next, step, left⟩ := at_next left
    rw [fictionet_net.iface.borrowed.udp_octets_loop, ite_eq_left more, read, bind_ok]
    simp only [sockets.layout.queue_sizes, bind_ok, step]
    iterate 4 (refine and_then (good := fun run => ∃ more, run = ok more ∧
      Sums (blocks ++ (group :: rest).flatMap udpBlocks) more) sums ?_; clear sums; intro _ sums)
    simpa [udpBlocks] using ih sums left

/-- And that of `tcp_octets`, with the places `placed` for each socket. -/
private theorem tcp_octets_adds {placed : TcpSizes → sockets.layout.TcpPlaces}
    (ran : ∀ asked, sockets.layout.TcpPlaces.of asked = ok (placed asked)) {groups : Slice (Usize × TcpSizes)}
    {left : List (Usize × TcpSizes)} : ∀ {blocks sum i}, Sums blocks sum → groups.val.drop i.val = left →
      ∃ more, fictionet_net.iface.borrowed.tcp_octets_loop Borrowed sum groups i = ok more ∧
        Sums (blocks ++ left.flatMap fun group => tcpBlocks group (placed group.2)) more := by
  induction left with
  | nil =>
    intro blocks sum i sums left
    exact ⟨sum, by rw [fictionet_net.iface.borrowed.tcp_octets_loop]; exact ite_eq_right (at_end left), by simpa using sums⟩
  | cons group rest ih =>
    intro blocks sum i sums left
    obtain ⟨more, read, next, step, left⟩ := at_next left
    rw [fictionet_net.iface.borrowed.tcp_octets_loop, ite_eq_left more, read, bind_ok]
    simp only [ran, bind_ok, step]
    iterate 5 (refine and_then (good := fun run => ∃ more, run = ok more ∧
      Sums (blocks ++ (group :: rest).flatMap fun group => tcpBlocks group (placed group.2)) more) sums ?_; clear sums; intro _ sums)
    simpa [tcpBlocks] using ih sums left

/-! ## All the blocks -/

/-- The blocks of a network on `limits`, when `need` has its lengths and `placed` the places of each TCP socket. -/
private def blocksOf (limits : NetLimits) (need : fictionet_net.net.limits.Layout)
    (placed : TcpSizes → sockets.layout.TcpPlaces) : List (Usize × Type × Usize) :=
  [(1#usize, fictionet_layer_link.Neighbour, need.neighbors),
    (1#usize, fictionet_layer_link.nd.Neighbour6, need.neighbors),
    (1#usize, fictionet_layer_link.OwedUp, need.link_notices),
    (1#usize, Std.Array fictionet_layer_link.nd.Own 4#usize, 1#usize),
    (1#usize, Std.Array fictionet_layer_link.nd.Dest6 8#usize, 1#usize),
    (1#usize, Std.Array fictionet_layer_link.Owed 8#usize, 1#usize),
    (1#usize, U8, need.reassembly),
    (1#usize, fictionet_layer_ip.icmp.Message, need.messages),
    (1#usize, U8, need.message_bytes),
    (1#usize, Std.Array fictionet_layer_ip.reasm.Slot 4#usize, 1#usize),
    (1#usize, Std.Array fictionet_layer_ip.routes.Route4 8#usize, 1#usize),
    (1#usize, Std.Array fictionet_layer_ip.routes.Route6 8#usize, 1#usize),
    (1#usize, Std.Array fictionet_layer_ip.PathMtu4 61#usize, 1#usize),
    (1#usize, Std.Array fictionet_layer_ip.Pmtu6 61#usize, 1#usize),
    (1#usize, HeapTcpRow, need.sockets.tcp),
    (1#usize, fictionet_layer_tcp.Owed, limits.resets),
    (1#usize, sockets.TcpEntry, need.sockets.tcp),
    (1#usize, HeapUdpRow, need.sockets.udp),
    (1#usize, sockets.UdpEntry, need.sockets.udp)] ++
    limits.tcp.val.flatMap (fun group => tcpBlocks group (placed group.2)) ++ limits.udp.val.flatMap udpBlocks

/-- The numbers `Needs` counts with are one of each. -/
private theorem one_number {a b : Usize} {n : Nat} (first : a.val = n) (second : b.val = n) : a = b :=
  UScalar.eq_of_val_eq (first.trans second.symm)

/-- The places `Needs` counts with are one list. -/
private theorem places_one {placed : TcpSizes → sockets.layout.TcpPlaces} (each : ∀ asked, PlacesFor asked (placed asked))
    {groups : List (Usize × TcpSizes)} {places} (all : List.Forall₂ (fun group row => PlacesFor group.2 row) groups places) :
    (groups.zip places).flatMap (fun (group, row) => tcpBlocks group row) =
      groups.flatMap fun group => tcpBlocks group (placed group.2) := by
  induction all with
  | nil => rfl
  | cons one _ ih => simp only [List.zip_cons_cons, List.flatMap_cons, ih, one.one (each _)]

/-- So `Needs` says what these blocks need. -/
private theorem needs_iff {limits : NetLimits} {need : fictionet_net.net.limits.Layout} (lengths : Lengths limits need)
    {placed : TcpSizes → sockets.layout.TcpPlaces} (each : ∀ asked, PlacesFor asked (placed asked)) {octets : Nat} :
    Needs limits octets ↔ EnoughForAll (blocksOf limits need placed) octets := by
  obtain ⟨tcp, udp, neighbours, notices, reassembly, messages, bytes, -⟩ := lengths
  rw [blocksOf]
  constructor
  · rintro ⟨_, _, _, _, _, _, _, _, places, tcp', udp', neighbours', notices', reassembly', messages', bytes', all⟩
    obtain rfl := one_number tcp' tcp
    obtain rfl := one_number udp' udp
    obtain rfl := one_number neighbours' neighbours
    obtain rfl := one_number notices' notices
    obtain rfl := one_number reassembly' reassembly
    obtain rfl := one_number messages' messages
    obtain rfl := one_number bytes' bytes
    rwa [places_one each places] at all
  · intro all
    have places : List.Forall₂ (fun (group : Usize × TcpSizes) row => PlacesFor group.2 row) limits.tcp.val
        (limits.tcp.val.map fun group => placed group.2) :=
      List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun _ _ => each _)
    exact ⟨_, _, _, _, _, _, _, _, places, tcp, udp, neighbours, notices, reassembly, messages, bytes,
      by rwa [places_one each places]⟩

/-- `octets` counts the entries of the UDP sockets after the groups, and `Needs` before them. -/
private theorem Sums.entries_first {first tcp udp : List (Usize × Type × Usize)} {last} {sum : Option Usize}
    (sums : Sums (first ++ tcp ++ udp ++ [last]) sum) : Sums (first ++ [last] ++ tcp ++ udp) sum := by
  have order : (first ++ tcp ++ udp ++ [last]).Perm (first ++ [last] ++ tcp ++ udp) := by
    simp only [List.append_assoc]
    exact .append_left _ (by rw [← List.append_assoc]; exact List.perm_append_comm)
  cases sum with
  | some _ => exact EnoughForAll.perm order sums
  | none => exact fun total all => sums total (all.perm order.symm)

/-- **The number is what the blocks of the network need together.** -/
private theorem octets_sizes {limits : NetLimits} {need : fictionet_net.net.limits.Layout} (laid : Laid limits (.Ok need)) :
    ∃ sized, fictionet_net.iface.borrowed.octets Borrowed (sizesOf limits) need = ok sized ∧ Sizes limits sized := by
  choose placed ran each using places_of
  unfold fictionet_net.iface.borrowed.octets
  have sums : Sums [] (some 0#usize) := rfl
  iterate 18 (refine and_then (good := fun run => ∃ sized, run = ok sized ∧ Sizes limits sized) sums ?_; clear sums; intro _ sums)
  obtain ⟨_, tcpRun, sums⟩ := tcp_octets_adds ran (groups := limits.tcp) (i := 0#usize) sums rfl
  obtain ⟨_, udpRun, sums⟩ := udp_octets_adds (groups := limits.udp) (i := 0#usize) sums rfl
  simp only [fictionet_net.iface.borrowed.tcp_octets, fictionet_net.iface.borrowed.udp_octets, tcpRun, udpRun, bind_ok]
  refine and_then (good := fun run => ∃ sized, run = ok sized ∧ Sizes limits sized) sums fun sum sums => ?_
  replace sums := sums.entries_first
  change Sums (blocksOf limits need placed) sum at sums
  have ⟨taken, fits, lengths⟩ := laid
  cases sum with
  | some octets => exact ⟨_, rfl, taken, fits, (needs_iff lengths each).mpr sums⟩
  | none =>
    exact ⟨_, rfl, fun _ => ⟨taken, fun octets needs => sums octets ((needs_iff lengths each).mp needs)⟩⟩

/-- And what `Limits::try_memory_bytes` answers. -/
theorem limits_sizes (limits : NetLimits) :
    ∃ sized, fictionet_net.net.limits.Limits.try_memory_bytes limits = ok sized ∧ Sizes limits sized := by
  obtain ⟨answer, laidRun, laid⟩ := limits_layout_answers limits
  unfold fictionet_net.net.limits.Limits.try_memory_bytes
  rw [laidRun, bind_ok]
  cases answer with
  | Ok need =>
    simp only [sizes_run, bind_ok]
    exact octets_sizes laid
  | Err why =>
    refine ⟨_, rfl, ?_⟩
    cases why with
    | InvalidConfig => exact laid
    | Overflow => exact fun fits => absurd fits laid

/-- `Limits::memory_bytes` gives the number `try_memory_bytes` does, or panics. -/
theorem memory_bytes_iff (limits : NetLimits) (octets : Usize) :
    fictionet_net.net.limits.Limits.memory_bytes limits = ok octets ↔
      fictionet_net.net.limits.Limits.try_memory_bytes limits = ok (.Ok octets) := by
  obtain ⟨sized, run, _⟩ := limits_sizes limits
  unfold fictionet_net.net.limits.Limits.memory_bytes
  rw [run, bind_ok]
  rcases sized with _ | (_ | _) <;> simp

/-- What the blocks of the groups cost, one socket after the other. -/
private theorem groups_cost {B : Type} {groups : Slice (Usize × B)} {blocks : Usize × B → List (Usize × Type × Usize)}
    {each : B → ℕ∞} (one : ∀ group, ((blocks group).map fun block => block.1.val • costOf block.2.1 Borrowed block.2.2).sum =
      group.1.val • each group.2) :
    ((groups.val.flatMap blocks).map fun block => block.1.val • costOf block.2.1 Borrowed block.2.2).sum =
      ((eachOf groups).map each).sum := by
  unfold eachOf
  induction groups.val with
  | nil => rfl
  | cons group rest ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, one, List.map_replicate, List.sum_replicate]

/-- It is what making the network takes of the heap. -/
theorem Needs.cost {limits : NetLimits} {octets : Nat} {cost : ℕ∞} (needs : Needs limits octets)
    (is : NetworkCost (noHeap Unit) limits cost) : cost = octets := by
  obtain ⟨need, octets, placed, queued, lengths, starts, places, queues, rfl⟩ := is
  have never : (noHeap Unit).LATER ≠ ok true := fun later => nomatch Library.ok_inj ((noHeap_later _).symm.trans later)
  obtain rfl : octets = need.message_bytes :=
    have ⟨_, _, _, _, _, _, bytes, _⟩ := lengths
    one_number (starts.elim (absurd ·.1 never) (·.2)) bytes
  have each asked : PlacesFor asked (placed asked) := (places asked).elim (absurd ·.1 never) (·.2)
  have sized asked : queued asked = ⟨asked.datagrams, asked.bytes⟩ :=
    (queues asked).elim (absurd ·.1 never) (·.2)
  rw [← cost_all ((needs_iff lengths each).mp needs), blocksOf, List.map_append, List.map_append, List.sum_append,
    List.sum_append, groups_cost (each := fun asked => tcpRowCost Borrowed (placed asked)) fun group => by
      simp only [tcpBlocks, tcpRowCost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nsmul_add]; abel,
    groups_cost (each := fun asked => queueCost Borrowed (queued asked) + queueCost Borrowed (queued asked)) fun group => by
      simp only [udpBlocks, queueCost, sized, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nsmul_add]; abel]
  have one : (1#usize : Usize).val = 1 := rfl
  simp only [linkCost, ipCost, memoryCost, rowsCost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one, one_nsmul]
  abel

end NetAccept
