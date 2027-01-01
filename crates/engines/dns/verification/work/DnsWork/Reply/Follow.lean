import DnsWork.Reply.OneName
import DnsWork.Reply.Origin
import FictionetEngineDnsCounted.responder_resolve_Server_follow_loop

/-! # The work of one lookup from name to name

At most one name for each place in the reply, and one more. Only the last can be at the origin of a zone, and only the last looks for hosts. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt DnsResponderLookupFrame
open DnsResponderLookupReturns (NameHere)
open DnsResponderFull (Walking Seats)
open Counted (Bounded Goes)

set_option autoImplicit false

namespace DnsWork

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
  {zones : List HeldZone} {q : Dns.Message} {qn : Dns.Question} {use : Dns.RR → Prop} {any : responder.write.AnyAnswer}
  {start s : responder.Server M Z R B O S X} {rp : responder.write.Reply}

/-- The work to find the zone that answers for the DS records of a zone's origin. -/
@[irreducible] def originWork (s : responder.Server M Z R B O S X) : Nat := s.zones_len.val * (s.records_len.val * 3980 + 1289) + 1283

/-- The work of a lookup. `last` is the look for hosts at the last name. -/
@[irreducible] def followWork (s : responder.Server M Z R B O S X) (most last : Nat) : Nat :=
  (most + 2) * (nameWork s most + 1300) + (originWork s + last) + 2

/-- What one name costs on the way: the zone is searched for DS records, and the hosts are looked for, only where the lookup ends. -/
theorem name_on_way_work (law : DnsResponderArena.MemoryLawful MI) (one : q.question = [qn]) {most last : Nat} {visited : List Dns.Name} {L : Secs}
    {n : Dns.Name} {first : Bool} {at_ len : Usize} (walking : Walking MI config most held zones q qn use any visited L n first s rp at_ len)
    (hosts : lastSteps MI s rp most ≤ last)
    (refer : (∀ kind, any ≠ .One (some kind)) → 2 * (1810 * (most + 1) + hostWork MI s most 1) + 20 ≤ last) (ask : responder.Ask) (all : Bool) :
    Bounded (Counted.ending (Goes all) (Counted.responder.resolve.Server.one_name MI s rp at_ len first ask))
      (nameWork s most + 1290 + if all then originWork s + last else 0) := by
  have good := walking.saying.good
  have named := walking.inv.named
  have ends stage view := (NameHere.staged named.1 (named.2.2 stage view)).ends
  obtain rfl := walking.any
  have work {search : Nat} := one_name_work (search := search) law walking.inv.ainv (walking.aliases one)
      walking.saying.room.seats named first ask all
    (node := hosts) (refer := refer)
  cases all with
  | true =>
    refine (work fun _ best _ _ => Counted.responder.resolve.Server.ds_zone.search MI s (names_end law good) best rp.qtype ends).mono ?_
    simp only [ite_true, originWork]
    omega
  | false =>
    rw [Bounded]
    intro r c run
    obtain ⟨ran, goes⟩ := Counted.ending_run.mp run
    obtain ⟨a, l, next⟩ := goes.resolve_left Bool.false_ne_true
    obtain ⟨_, _, _⟩ := r
    subst next
    have short := work fun _ best view isBest => Counted.responder.resolve.Server.ds_zone.short MI s best rp.qtype ends
        fun _ _ _ _ view' zone octets =>
      goes_on_elsewhere law one walking ((Counted.responder.resolve.Server.one_name.erase ..).mpr ⟨_, ran⟩) view'
        (DnsEffect.Lib.ok_inj (view.symm.trans view') ▸ isBest) zone octets
    rw [Bounded] at short
    exact short _ _ run

theorem follow_loop_work (law : DnsResponderArena.MemoryLawful MI) (one : q.question = [qn]) {most last : Nat} {qtype : U16}
    (isType : qtype.val = qn.qtype.val)
    (hosts : start.records_len.val * (2610 * (most + 1)) + hostWork MI start most (mostKinds qtype any) ≤ last)
    (refer : (∀ kind, any ≠ .One (some kind)) → 2 * (1810 * (most + 1) + hostWork MI start most 1) + 20 ≤ last) (ask : responder.Ask) {turns : Usize}
    {left : Nat} {turn : Usize} (count : turn.val + left = turns.val) {visited : List Dns.Name} {L : Secs} {n : Dns.Name} {first : Bool}
    {at_ len : Usize}
    (keeps : Keeps MI 0 start s) (walking : Walking MI config most held zones q qn use any visited L n first s rp at_ len) :
    Bounded (Counted.responder.resolve.Server.follow_loop MI s rp ask at_ len first turns turn)
      (left * (nameWork start most + 1300) + (originWork start + last)) := by
  induction left generalizing s rp turn visited L n first at_ len with
  | zero =>
    rw [Counted.responder.resolve.Server.follow_loop.eq_def, ite_eq_right (by scalar_tac)]
    bound_done
  | succ left ih =>
    rw [Counted.responder.resolve.Server.follow_loop.eq_def, ite_eq_left (by scalar_tac)]
    have shape : nameWork s most = nameWork start most ∧ originWork s = originWork start ∧ s.records_len = start.records_len := by
      obtain ⟨_, _, rfl, -⟩ := keeps
      exact ⟨by unfold nameWork; rfl, by unfold originWork; rfl, rfl⟩
    have node : lastSteps MI s rp most ≤ last := by
      have few := Nat.mul_le_mul_left start.records_len.val (Nat.mul_le_mul_left 2610 (answers_le walking.inv.ainv walking.saying.room.seats))
      rw [lastSteps, hostWork_keeps keeps, shape.2.2, UScalar.eq_of_val_eq (walking.inv.qtype.trans isType.symm), walking.any]
      omega
    have work := name_on_way_work law one walking node
      (by rw [hostWork_keeps keeps]; exact refer) ask
    rw [shape.1, shape.2.1] at work
    refine Bounded.bind_le (K₁ := 1) .tick (fun _ => Bounded.goes_on work (rest := left * (nameWork start most + 1300)) (fun a l state c run => ?_)
      fun out ends => ?_) (by rw [Nat.succ_mul]; omega)
    · have ran := (Counted.responder.resolve.Server.one_name.erase ..).mpr ⟨_, run⟩
      obtain ⟨_, _, walking'⟩ := walking.next law one ran
      obtain ⟨_, stage⟩ := stageLen_of MI law s
      have moves := (one_name_moves MI law 0 _ s rp at_ len first ask (Nat.zero_le _) stage
        (DnsResponderLookup.storeGood_rowsShort MI law walking.saying.good) (DnsResponderLookupChain.name_in MI law walking.inv.named stage) ran).1
      have rest {turn'} (step : turn + 1#usize = ok turn') := ih (turn := turn') (by have := Counted.uscalar_add_ok step; scalar_tac)
        (keeps.trans moves.keeps) walking'
      refine Bounded.lift_known (DnsEffect.Responder.Resolve.branch_ok _) ?_
      bound_walk
      rfl
    · clear ih
      bound_walk
      exact (ends _ _ (goes_on (by assumption))).elim

/-- A lookup that ends at the name in the question. -/
theorem follow_once_work (law : DnsResponderArena.MemoryLawful MI) (one : q.question = [qn]) {most last search : Nat} {L : Secs} {n : Dns.Name}
    (walking : Walking MI config most held zones q qn use any [] L n true s rp 0#usize rp.qname_len) (ask : responder.Ask)
    (still : ∀ a l state, responder.resolve.Server.one_name MI s rp 0#usize rp.qname_len true ask ≠ ok (.Ok (.Next a l), state))
    (zoned : ∀ stage best, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok stage →
      responder.store.Server.best_zone MI s stage 0#usize rp.qclass = ok (some best) →
      Bounded (Counted.responder.resolve.Server.ds_zone MI s best rp.qtype 0#usize) search)
    (hosts : lastSteps MI s rp most ≤ last) (refer : (∀ kind, any ≠ .One (some kind)) → 2 * (1810 * (most + 1) + hostWork MI s most 1) + 20 ≤ last) :
    Bounded (Counted.responder.resolve.Server.follow MI s rp ask) (nameWork s most + search + last + 3) := by
  obtain rfl := walking.any
  have seats := walking.saying.room.seats
  have work := one_name_work law walking.inv.ainv (walking.aliases one) seats walking.inv.named true ask (zoned := zoned) (node := hosts)
      (refer := refer)
  have loop {turns : Usize} (count : 0 < turns.val) :
      Bounded (Counted.responder.resolve.Server.follow_loop MI s rp ask 0#usize rp.qname_len true turns 0#usize)
      (nameWork s most + search + last + 1) := by
    rw [Counted.responder.resolve.Server.follow_loop.eq_def, ite_eq_left (by scalar_tac)]
    refine Bounded.bind_le (K₁ := 1) .tick (fun _ => Bounded.goes_on work (rest := 0) (fun a l state c run => ?_) fun out ends => ?_) (by omega)
    · exact (still a l state ((Counted.responder.resolve.Server.one_name.erase ..).mpr ⟨_, run⟩)).elim
    · bound_walk
      exact (ends _ _ (goes_on (by assumption))).elim
  unfold Counted.responder.resolve.Server.follow
  bound_done

/-- The whole lookup, from the name in the question. -/
theorem follow_work (law : DnsResponderArena.MemoryLawful MI) (one : q.question = [qn]) {most last : Nat} {L : Secs} {n : Dns.Name}
    (walking : Walking MI config most held zones q qn use any [] L n true s rp 0#usize rp.qname_len)
    (hosts : s.records_len.val * (2610 * (most + 1)) + hostWork MI s most (mostKinds rp.qtype any) ≤ last)
    (refer : (∀ kind, any ≠ .One (some kind)) → 2 * (1810 * (most + 1) + hostWork MI s most 1) + 20 ≤ last) (ask : responder.Ask) :
    Bounded (Counted.responder.resolve.Server.follow MI s rp ask) (followWork s most last) := by
  obtain ⟨_, seats, length⟩ := walking.saying.room.seats
  have loop {turns : Usize} (count : turns.val = most + 2) := follow_loop_work (turns := turns) (turn := 0#usize) (left := most + 2)
      law one walking.inv.qtype hosts refer ask
    (by simpa using count.symm) (.refl MI 0 s) walking
  unfold Counted.responder.resolve.Server.follow followWork
  bound_done

end DnsWork
