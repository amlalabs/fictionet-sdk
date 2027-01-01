import DnsWork.Reply.AddressesOf
import DnsWork.Reply.Hosts
import DnsWork.Reply.Wanted
import FictionetEngineDnsCounted.responder_resolve_Server_addresses_loop

/-! # The work of `addresses`

For each host that a record names, `addresses_of` goes over the store once. A row of the store is the address of one host only, so for the records of
one TYPE each address is compared with the reply once. -/

open Aeneas Aeneas.Std Result Counted fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt DnsResponderLookupReturns
open DnsResponderLookupFrame (Keeps)
open DnsResponderFull (Seats)

set_option autoImplicit false

namespace DnsWork

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}

/-- Row `i` is an address. -/
def AddressRow (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (i : Nat) : Prop :=
  ∃ inRows : i < (recordRows MI s).length, (recordRows MI s)[i].kind.val = 1 ∨ (recordRows MI s)[i].kind.val = 28

/-- Row `i` is an address of the host that a record of TYPE `kind` names, which is one of `records` from `first` to `n`. -/
def LookedFor (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (pick : responder.resolve.Pick) (records : List Dns.RR)
    (first n kind i : Nat) : Prop :=
  ∃ m, first ≤ m ∧ m < n ∧ ∃ (inReply : m < records.length) (host : Dns.Name) (six : Bool) (cls : U16), records[m].type.val = kind ∧
    records[m].rclass.val = cls.val ∧ Names pick records[m] host six ∧ IsAddress MI s six cls host i

/-- The steps to look for one host among the zones and the records of the store. -/
def hostLook (zones rows : Nat) : Nat := 1927 * zones + 6566 * rows + 1900

/-- What is left at record `n` of a pass up to `stop`: a look for each host, and for each TYPE in `kinds` the addresses not looked for yet. -/
noncomputable def passSteps (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (places : Nat)
    (pick : responder.resolve.Pick) (records : List Dns.RR) (kinds : Finset Nat) (first stop n : Nat) : Nat :=
  (∑ m ∈ Finset.Ico n stop, (3078 * (m - first) + hostLook s.zones_len.val s.records_len.val)) +
    ∑ kind ∈ kinds, owed (fun i => AddressRow MI s i ∧ ¬ LookedFor MI s pick records first n kind i) (addressSteps MI s places) s.records_len.val 0

variable {s : responder.Server M Z R B O S X} {places : Nat} {pick : responder.resolve.Pick} {records : List Dns.RR} {kinds : Finset Nat}
  {first stop n : Nat}

theorem LookedFor.next {kind i : Nat} (before : LookedFor MI s pick records first n kind i) : LookedFor MI s pick records first (n + 1) kind i :=
  before.imp fun _ => And.imp_right (And.imp_left Nat.lt_succ_of_lt)

/-- One host more is looked for, so no more addresses are left. -/
private theorem left_next (kind : Nat) : owed (fun i => AddressRow MI s i ∧ ¬ LookedFor MI s pick records first (n + 1) kind i)
      (addressSteps MI s places) s.records_len.val 0 ≤
    owed (fun i => AddressRow MI s i ∧ ¬ LookedFor MI s pick records first n kind i) (addressSteps MI s places) s.records_len.val 0 :=
  (Nat.le_add_right ..).trans (owed_apart (others := fun _ => False) (fun _ left => (left.resolve_right id).imp_right (mt .next)) fun _ _ => id)

theorem passSteps_next (lt : n < stop) : 3078 * (n - first) + hostLook s.zones_len.val s.records_len.val +
    passSteps MI s places pick records kinds first stop (n + 1) ≤ passSteps MI s places pick records kinds first stop n := by
  rw [passSteps, passSteps, Finset.sum_eq_sum_Ico_succ_bot lt, ← Nat.add_assoc]
  exact Nat.add_le_add_left (Finset.sum_le_sum fun kind _ => left_next kind) _

/-- If the host of record `n` was not looked for before, its addresses are among those that are left. -/
theorem passSteps_fresh (lt : n < stop) (low : first ≤ n) (inReply : n < records.length) {host : Dns.Name} {six : Bool} {cls : U16}
    (inKinds : records[n].type.val ∈ kinds) (isClass : records[n].rclass.val = cls.val) (names : Names pick records[n] host six)
    (fresh : ∀ m (lt : m < n), first ≤ m → records[m].type.val = records[n].type.val → records[m].rclass.val = cls.val →
      ∀ host' six', Names pick records[m] host' six' → ¬ Dns.Name.Equiv host' host) :
    3078 * (n - first) + hostLook s.zones_len.val s.records_len.val + passSteps MI s places pick records kinds first stop (n + 1) +
      owed (IsAddress MI s six cls host) (addressSteps MI s places) s.records_len.val 0 ≤ passSteps MI s places pick records kinds first stop n := by
  rw [passSteps, passSteps, Finset.sum_eq_sum_Ico_succ_bot lt, ← Nat.add_assoc, Nat.add_assoc _ (Finset.sum ..) (owed ..)]
  refine Nat.add_le_add_left ?_ _
  rw [← Finset.sum_erase_add _ _ inKinds, ← Finset.sum_erase_add _ _ inKinds, Nat.add_assoc]
  refine Nat.add_le_add (Finset.sum_le_sum fun kind _ => left_next kind) (owed_apart (fun i in_ => ?_) fun i left here =>
    left.2 ⟨n, low, by omega, inReply, host, six, cls, rfl, isClass, names, here⟩)
  rcases in_ with ⟨address, new⟩ | ⟨inRows, x, isRow, type, ofClass, owner⟩
  · exact ⟨address, mt .next new⟩
  · refine ⟨⟨inRows, ?_⟩, fun ⟨m, low, lt, _, host', six', cls', type', isClass', names', _, _, isRow', _, ofClass', owner'⟩ => ?_⟩
    · rw [← fin16_val, ← (rrOf_fields isRow).1]
      exact type.imp_right And.right
    · obtain rfl := Option.some.inj (isRow.symm.trans isRow')
      exact fresh m lt low type' (isClass'.trans (ofClass'.symm.trans ofClass)) _ _ names' (owner'.symm.trans owner)

/-- A pass of `pick` that began on `start`. The records of the answer and the authority section stay the same. -/
structure Pass (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR) (pick : responder.resolve.Pick)
    (records : List Dns.RR) (start s : responder.Server M Z R B O S X) (rp : responder.write.Reply) : Prop where
  inv : Inv MI config held (pickPart pick) s rp
  same : ∀ L, Built MI s rp L → L.an ++ L.ns = records
  keeps : Keeps MI 0 start s

theorem Pass.next (hlaw : DnsResponderArena.MemoryLawful MI) {start s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply}
    (pass : Pass MI config held pick records start s rp) {target : Usize} {six : Bool} {cls : U16}
    (run : responder.resolve.Server.addresses_of MI s rp target six cls (DnsEffect.Responder.Resolve.glueOf pick) = ok (.Ok (), s', rp')) :
    Pass MI config held pick records start s' rp' := by
  obtain ⟨L, rows⟩ := pass.inv.rows
  obtain ⟨_, stageLen⟩ := stageLen_of MI hlaw s
  have before : rank (pickPart pick) ≤ rank (addrPart (DnsEffect.Responder.Resolve.glueOf pick)) := by rw [addrPart_glueOf]
  exact {
    inv := addrPart_glueOf pick ▸ (addresses_of_inv MI hlaw pass.inv target six cls _ before run).2 rfl
    same := DnsResponderLookupSets.addresses_of_keep MI hlaw (.ofRows pass.inv.good pass.inv.data ⟨rows.built, rows.allFrom, rows.isOpen, rfl⟩)
      target six cls _ before (fun L => L.an ++ L.ns = records) (fun L y _ => by unfold addrPart; split <;> exact id) pass.same run rfl
    keeps := pass.keeps.trans (DnsResponderLookupFrame.addresses_of_moves MI hlaw 0 _ s rp target six cls _ (Nat.zero_le _) stageLen run).keeps }

/-- A pass that comes to its end leaves the records of the answer and the authority section as they were. -/
theorem Pass.ends (hlaw : DnsResponderArena.MemoryLawful MI) {start s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply}
    {first stop n : Usize} {r : core.result.Result Unit responder.resolve.Full}
    (walk : DnsEffect.Responder.Resolve.Addresses.Walk MI first stop pick s rp n r s' rp') (isOk : r = .Ok ())
    (pass : Pass MI config held pick records start s rp) : Pass MI config held pick records start s' rp' := by
  induction walk with
  | done => exact pass
  | noTarget _ _ _ ih | notTaken _ _ _ _ ih => exact ih isOk pass
  | taken _ _ _ addresses _ _ ih => exact ih isOk (pass.next hlaw addresses)
  | full => cases isOk

/-- The step of a pass at a record whose host was not looked for: the look for the host and its addresses. -/
theorem Pass.look (hlaw : DnsResponderArena.MemoryLawful MI) {start : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (pass : Pass MI config held pick records start s rp) {most : Nat} (seats : Seats MI start most) {first stop n target : Usize}
    (lt : n.val < stop.val) (low : first.val ≤ n.val) (inReply : stop.val ≤ records.length)
    (inKinds : ∀ m (inReply : m < records.length) host six, first.val ≤ m → m < stop.val → Names pick records[m] host six →
      records[m].type.val ∈ kinds) {record : fictionet_proto_dns.dns_message.Record} (read : responder.write.Server.row MI s n = ok record)
    {six : Bool} (wanted : responder.resolve.Server.wanted MI s record pick = ok (some (target, six)))
    (fresh : responder.resolve.Server.looked_up MI s first n pick record target = ok false) :
    Bounded (Counted.responder.resolve.Server.addresses_of MI s rp target six record.class (DnsEffect.Responder.Resolve.glueOf pick))
      (passSteps MI start (most + 1) pick records kinds first.val stop.val n.val - (3078 * (n.val - first.val) + 1880) -
        passSteps MI start (most + 1) pick records kinds first.val stop.val (n.val + 1)) := by
  obtain ⟨L, rows⟩ := pass.inv.rows
  obtain rfl := pass.same L rows.built
  have inReply : n.val < (L.an ++ L.ns).length := by omega
  obtain ⟨type, cls, found⟩ := row_host pass.inv rows.built inReply lt read
  obtain ⟨host, names, valid, staged⟩ := found pick _ wanted
  have steps := passSteps_fresh (MI := MI) (s := start) (places := most + 1) lt low inReply (inKinds _ inReply host six low lt names) cls names
    fun m lt low type' cls' host' six' names' =>
      fresh_host pass.inv rows.built inReply.le valid staged fresh ⟨m, by scalar_tac⟩ low lt (type'.trans type) cls' names'
  have work := addresses_of_work hlaw pass.inv valid staged six record.class (DnsEffect.Responder.Resolve.glueOf pick)
    (by rw [addrPart_glueOf]) (seats.keeps pass.keeps)
  obtain ⟨-, -, rowsLen, zonesLen⟩ := DnsResponderLookupExact.keeps_rows MI pass.keeps
  rw [addsSteps_keeps pass.keeps, rowsLen, zonesLen, addsSteps] at work
  refine work.mono ?_
  unfold hostLook at steps
  omega

theorem addresses_loop_work (hlaw : DnsResponderArena.MemoryLawful MI) {start : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (pass : Pass MI config held pick records start s rp) {most : Nat} (seats : Seats MI start most) {first stop n : Usize}
    (low : first.val ≤ n.val) (inReply : stop.val ≤ records.length)
    (inKinds : ∀ m (inReply : m < records.length) host six, first.val ≤ m → m < stop.val → Names pick records[m] host six →
      records[m].type.val ∈ kinds) :
    Bounded (Counted.responder.resolve.Server.addresses_loop MI s rp first stop pick n)
      (passSteps MI start (most + 1) pick records kinds first.val stop.val n.val) := by
  refine Bounded.walk (n := stop) (found := (s, rp)) (turns := fun (now : responder.Server M Z R B O S X × responder.write.Reply) =>
      Counted.responder.resolve.Server.addresses_loop MI now.1 now.2 first stop pick)
    (fun now n => Pass MI config held pick records start now.1 now.2 ∧ first.val ≤ n.val)
    (fun _ n => passSteps MI start (most + 1) pick records kinds first.val stop.val n.val) (fun ⟨s, rp⟩ n ⟨pass, low⟩ go => ?_) ⟨pass, low⟩
  replace go lt s rp := go lt (s, rp)
  rw [Counted.responder.resolve.Server.addresses_loop.eq_def]
  by_cases lt : n < stop
  · replace go := go lt
    have less := passSteps_next (MI := MI) (s := start) (places := most + 1) (pick := pick) (records := records) (kinds := kinds)
        (first := first.val) lt
    unfold hostLook at less
    have there next (step : n + 1#usize = ok next) : passSteps MI start (most + 1) pick records kinds first.val stop.val next.val =
        passSteps MI start (most + 1) pick records kinds first.val stop.val (n.val + 1) := congrArg _ (uscalar_add_ok step)
    have look {record c target six c₁ seen c₂} (read : (Counted.responder.write.Server.row MI s n).run = ok (record, c))
        (wanted : (Counted.responder.resolve.Server.wanted MI s record pick).run = ok (some (target, six), c₁))
        (looked : (Counted.responder.resolve.Server.looked_up MI s first n pick record target).run = ok (seen, c₂)) (fresh : ¬ seen = true) :=
      pass.look hlaw seats lt low inReply inKinds ((Counted.responder.write.Server.row.erase ..).mpr ⟨_, read⟩)
        ((Counted.responder.resolve.Server.wanted.erase ..).mpr ⟨_, wanted⟩)
        (Bool.eq_false_iff.mpr fresh ▸ (Counted.responder.resolve.Server.looked_up.erase ..).mpr ⟨_, looked⟩)
    have later next (step : n + 1#usize = ok next) : first.val ≤ next.val := by have := uscalar_add_ok step; scalar_tac
    have next {target six cls r s' rp' c d next} (run : (Counted.responder.resolve.Server.addresses_of MI s rp target six cls
          (DnsEffect.Responder.Resolve.glueOf pick)).run = ok ((r, s', rp'), c))
        (more : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue d)) (step : n + 1#usize = ok next) :
        Pass MI config held pick records start s' rp' ∧ first.val ≤ next.val :=
      ⟨pass.next hlaw (goes_on more ▸ (Counted.responder.resolve.Server.addresses_of.erase ..).mpr ⟨_, run⟩), later _ step⟩
    have past next (step : n + 1#usize = ok next) : Pass MI config held pick records start s rp ∧ first.val ≤ next.val := ⟨pass, later _ step⟩
    obtain ⟨L, rows⟩ := pass.inv.rows
    obtain rfl := pass.same L rows.built
    have ends m r c (before : m ≤ n) (read : (Counted.responder.write.Server.row MI s m).run = ok (r, c)) : HostEnds MI s r :=
      host_ends rows.built (by scalar_tac) ((Counted.responder.write.Server.row.erase ..).mpr ⟨_, read⟩)
    have here r c := ends n r c le_rfl
    have earlier m r c (before : m < n) := ends m r c before.le
    have named {r c t six c'} (read : (Counted.responder.write.Server.row MI s n).run = ok (r, c))
        (wanted : (Counted.responder.resolve.Server.wanted MI s r pick).run = ok (some (t, six), c')) stage view :=
      have ⟨_, _, found⟩ := row_host pass.inv rows.built (by scalar_tac) lt ((Counted.responder.write.Server.row.erase ..).mpr ⟨_, read⟩)
      have ⟨_, _, valid, staged⟩ := found pick _ ((Counted.responder.resolve.Server.wanted.erase ..).mpr ⟨_, wanted⟩)
      (NameHere.staged valid (staged stage view)).ends
    cases pick <;> bound_walk
    all_goals clear look next past ends here earlier named go later inKinds
    all_goals bound_prep
    all_goals scalar_tac
  · rw [ite_eq_right lt]
    bound_done

/-- A pass over records that name no host reads each of them once. -/
theorem no_hosts_loop_work {rp : responder.write.Reply} {phase : responder.resolve.Part} (inv : Inv MI config held phase s rp) {L : Secs}
    (built : Built MI s rp L) {first stop : Usize} (inReply : stop.val ≤ (L.an ++ L.ns).length)
    (noHost : ∀ m (inReply : m < (L.an ++ L.ns).length) host six, first.val ≤ m → m < stop.val → ¬ Names pick (L.an ++ L.ns)[m] host six) {n : Usize}
    (low : first.val ≤ n.val) :
    Bounded (Counted.responder.resolve.Server.addresses_loop MI s rp first stop pick n) ((stop.val - n.val) * 1810) := by
  refine Bounded.walk (n := stop) (found := ()) (turns := fun _ : Unit => Counted.responder.resolve.Server.addresses_loop MI s rp first stop pick)
    (fun _ n => first.val ≤ n.val) (fun _ n => (stop.val - n.val) * 1810) (fun _ n low go => ?_) low
  rw [Counted.responder.resolve.Server.addresses_loop.eq_def]
  by_cases lt : n < stop
  · have go next (step : n + 1#usize = ok next) := go lt () next (uscalar_add_ok step) (by have := uscalar_add_ok step; scalar_tac)
    have here r c (read : (Counted.responder.write.Server.row MI s n).run = ok (r, c)) : HostEnds MI s r :=
      host_ends built (by scalar_tac) ((Counted.responder.write.Server.row.erase ..).mpr ⟨_, read⟩)
    have named {r c t c'} (read : (Counted.responder.write.Server.row MI s n).run = ok (r, c))
        (wanted : (Counted.responder.resolve.Server.wanted MI s r pick).run = ok (some t, c')) : False :=
      have ⟨_, _, found⟩ := row_host inv built (by scalar_tac) lt ((Counted.responder.write.Server.row.erase ..).mpr ⟨_, read⟩)
      have ⟨_, names, _⟩ := found pick _ ((Counted.responder.resolve.Server.wanted.erase ..).mpr ⟨_, wanted⟩)
      noHost _ _ _ _ low lt names
    have skipped {r c t six c' cls glue} (read : (Counted.responder.write.Server.row MI s n).run = ok (r, c))
        (wanted : (Counted.responder.resolve.Server.wanted MI s r pick).run = ok (some (t, six), c')) :
        Bounded (Counted.responder.resolve.Server.addresses_of MI s rp t six cls glue) 0 := (named read wanted).elim
    have : stop.val - n.val ≠ 0 := by scalar_tac
    bound_walk
    all_goals first
      | exact (named (by assumption) (by assumption)).elim
      | (bound_prep; scalar_tac)
  · rw [ite_eq_right lt]
    bound_done

/-- The octets of data of all addresses. -/
noncomputable def addressOctets (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) : Nat :=
  owed (AddressRow MI s) (dataOctets MI s) s.records_len.val 0

/-- The steps for the hosts that records of `kinds` TYPEs name. -/
def hostMost (places zones rows octets kinds : Nat) : Nat :=
  if kinds = 0 then 0 else 1539 * places * places + places * hostLook zones rows + kinds * (rows * (1282 * places + 300) + octets)

theorem passSteps_le (few : stop - first ≤ places) (some : kinds.card ≠ 0) : passSteps MI s places pick records kinds first stop first ≤
    hostMost places s.zones_len.val s.records_len.val (addressOctets MI s) kinds.card := by
  classical
  rw [hostMost, ite_eq_right some]
  refine Nat.add_le_add ?_ (Finset.sum_le_card_nsmul _ _ _ fun kind _ => ?_)
  · have looks (d : Nat) : ∑ m ∈ Finset.range d, (3078 * (first + m - first) + hostLook s.zones_len.val s.records_len.val) ≤
        1539 * d * d + d * hostLook s.zones_len.val s.records_len.val := by
      induction d with
      | zero => simp
      | succ d ih => rw [Finset.sum_range_succ, Nat.add_sub_cancel_left]; linarith
    rw [Finset.sum_Ico_eq_sum_range]
    exact (looks _).trans (by gcongr)
  · unfold addressOctets owed addressSteps
    rw [show s.records_len.val * (1282 * places + 300) = ∑ _ ∈ Finset.Ico 0 s.records_len.val, (1282 * places + 300) by simp,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    split <;> split <;> simp_all
    omega

/-- The steps for the hosts that records of `kinds` TYPEs name, on a server whose replies have `most + 1` places. -/
noncomputable def hostWork (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (most kinds : Nat) : Nat :=
  hostMost (most + 1) s.zones_len.val s.records_len.val (addressOctets MI s) kinds

theorem hostWork_keeps {k : Nat} {s s' : responder.Server M Z R B O S X} (keeps : Keeps MI k s s') : hostWork MI s' = hostWork MI s := by
  obtain ⟨_, _, rfl, -⟩ := keeps
  rfl

theorem hostWork_mono (most : Nat) : Monotone (hostWork MI s most) := fun few many le => by
  unfold hostWork hostMost
  split <;> split <;> first | omega | gcongr

/-- The records from `first` to `stop` are in the answer and the authority section, and those that name hosts have the TYPEs `kinds`. -/
theorem addresses_work (hlaw : DnsResponderArena.MemoryLawful MI) {phase : responder.resolve.Part} {rp : responder.write.Reply}
    (inv : Inv MI config held phase s rp) (pick : responder.resolve.Pick) (before : rank phase ≤ rank (pickPart pick)) {most : Nat}
    (seats : Seats MI s most) {L : Secs} (built : Built MI s rp L) {first stop : Usize} (inReply : stop.val ≤ (L.an ++ L.ns).length)
    (types : ∀ x ∈ L.an ++ L.ns, x.type.val ∈ hostTypes → x.type.val ∈ kinds) :
    Bounded (Counted.responder.resolve.Server.addresses MI s rp first stop pick)
      (1810 * (most + 1) + hostWork MI s most kinds.card + 1) := by
  have inKinds m (inReply : m < (L.an ++ L.ns).length) host six (_ : first.val ≤ m) (_ : m < stop.val)
      (names : Names pick (L.an ++ L.ns)[m] host six) :=
    types _ (List.getElem_mem _) (names.type built (List.getElem_mem _))
  have few : stop.val - first.val ≤ most + 1 := by
    obtain ⟨_, view, size⟩ := seats
    obtain ⟨_, _, at_⟩ := built
    obtain rfl := DnsEffect.Lib.ok_inj (at_.sections_ref.symm.trans view)
    have fit := at_.sections_fit
    rw [List.length_append, at_.answers_len, at_.authorities_len] at inReply
    omega
  have loop : Bounded (Counted.responder.resolve.Server.addresses_loop MI s rp first stop pick first)
      (1810 * (most + 1) + hostWork MI s most kinds.card) := by
    by_cases none_ : kinds.card = 0
    · obtain rfl := Finset.card_eq_zero.mp none_
      exact (no_hosts_loop_work inv built inReply (fun m inReply host six low lt names => absurd (inKinds m inReply host six low lt names)
        (Finset.notMem_empty _)) le_rfl).mono (by omega)
    · have same L' (built' : Built MI s rp L') : L'.an ++ L'.ns = L.an ++ L.ns := by rw [DnsResponderLookupNegative.built_unique built' built]
      exact (addresses_loop_work hlaw ⟨inv.mono before, same, Keeps.refl MI 0 s⟩ seats le_rfl inReply inKinds).mono
        ((passSteps_le few none_).trans (Nat.le_add_left ..))
  unfold Counted.responder.resolve.Server.addresses
  bound_done

end DnsWork
