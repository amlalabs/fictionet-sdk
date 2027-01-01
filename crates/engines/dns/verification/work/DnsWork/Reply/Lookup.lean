import DnsWork.Reply.Tries
import DnsWork.Tables.Zones
import DnsWork.Top.InTime

/-! # The work of a whole lookup -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupFrame DnsResponderLookupDone
open DnsResponderEchoed (echoReply anyOf)
open DnsResponderFull (Walking Seats starts)
open DnsResponderLookup (staged0)
open Counted (Bounded)

set_option autoImplicit false

namespace DnsWork

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {most : Nat}
  {s s0 : responder.Server M Z R B O S X} {query : Slice U8} {q : Dns.Message} {qn : Dns.Question} {Q : responder.read.Query}
  {asked : responder.read.Asked} {t : S} {len : Usize} {s1 : Slice U8}

-- `omega` must not compare their numerals
attribute [local irreducible] DnsLoaded.nameSteps DnsLoaded.hostSteps DnsLoaded.cutSteps

open Classical in
/-- The names that one lookup looks for, on a server whose replies have `most + 1` places. -/
noncomputable def namesOf (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (most : Nat) : Nat :=
  (if Dns.RRType.cname ∈ heldTypes MI s ∨ 39 ∈ heldTypes MI s then most + 2 else 1) + (heldTypes MI s).card

/-- The bound of the statement, on the tables that the server holds. The octets are those of the addresses. -/
@[irreducible] noncomputable def lookupWork (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (most : Nat) : Nat :=
  namesOf MI s most * DnsLoaded.nameSteps (most + 1) s.zones_len.val s.records_len.val s.blocked_len.val +
    7 * DnsLoaded.hostSteps (most + 1) s.zones_len.val s.records_len.val + DnsLoaded.cutSteps s.zones_len.val s.records_len.val +
    8 * addressOctets MI s + 1_400

/-- The look for the hosts at the last name, of any query. -/
@[irreducible] noncomputable def lastWork (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (most : Nat) : Nat :=
  max (s.records_len.val * (2610 * (most + 1)) + hostWork MI s most 6) (2 * (1810 * (most + 1) + hostWork MI s most 1) + 20)

theorem lastWork_le (zones : s.zones_len.val ≤ s.records_len.val) :
    lastWork MI s most ≤ 7 * DnsLoaded.hostSteps (most + 1) s.zones_len.val s.records_len.val + 8 * addressOctets MI s + 20 := by
  have pay := Nat.mul_le_mul_left (most + 1) zones
  have square := Nat.mul_le_mul_left (most + 1) (Nat.le_add_left 1 most)
  unfold lastWork hostWork hostMost hostLook DnsLoaded.hostSteps
  refine Nat.max_le.mpr ⟨?_, ?_⟩ <;> · simp only [reduceIte, OfNat.ofNat_ne_zero, one_ne_zero]; ring_nf at *; omega

/-- Six TYPEs name hosts. -/
theorem heldHosts_le : ∑ k ∈ heldTypes MI s, hostWork MI s most (if k ∈ hostTypes then 1 else 0) ≤ 6 * hostWork MI s most 1 := by
  have none : hostWork MI s most 0 = 0 := by simp [hostWork, hostMost]
  simp only [apply_ite (hostWork MI s most), none, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (Finset.card_le_card (fun _ mem => (Finset.mem_filter.mp mem).2) : _ ≤ hostTypes.card)

/-- `n` names of the bound pay for the look for each, and for the rows of two replies: one may have no room, and another then says so. -/
theorem names_le {n work : Nat} (some_ : 1 ≤ n) (few : n ≤ namesOf MI s most)
    (one : work + 40 * (most + 1) ≤ DnsLoaded.nameSteps (most + 1) s.zones_len.val s.records_len.val s.blocked_len.val) :
    n * work + 40 * (most + 1) ≤ namesOf MI s most * DnsLoaded.nameSteps (most + 1) s.zones_len.val s.records_len.val s.blocked_len.val :=
  calc _ ≤ n * (work + 40 * (most + 1)) := Nat.mul_add n work _ ▸ Nat.add_le_add_left (Nat.le_mul_of_pos_left _ some_) _
    _ ≤ _ := Nat.mul_le_mul few one

theorem triesWork_le (zones : s.zones_len.val ≤ s.records_len.val) :
    tryWork s most + kindHosts MI s most none +
        ∑ k ∈ heldTypes MI s, (tryWork s most + hostWork MI s most (if k ∈ hostTypes then 1 else 0)) + 2 + 40 * (most + 1) ≤
      lookupWork MI s most := by
  have tries : tryWork s most + 40 * (most + 1) ≤ DnsLoaded.nameSteps (most + 1) s.zones_len.val s.records_len.val s.blocked_len.val := by
    rw [tryWork_eq]
    unfold nameWork DnsLoaded.nameSteps
    omega
  have names : 1 + (heldTypes MI s).card ≤ namesOf MI s most := by
    unfold namesOf
    split <;> omega
  have hosts : 8 * hostWork MI s most 1 + 3620 * (most + 1) ≤
      7 * DnsLoaded.hostSteps (most + 1) s.zones_len.val s.records_len.val + 8 * addressOctets MI s := by
    have pay := Nat.mul_le_mul_left (most + 1) zones
    have square := Nat.mul_le_mul_left (most + 1) (Nat.le_add_left 1 most)
    unfold hostWork hostMost hostLook DnsLoaded.hostSteps
    simp only [reduceIte, one_ne_zero]
    ring_nf at *
    omega
  have names := names_le (Nat.le_add_right ..) names tries
  have six := heldHosts_le (MI := MI) (s := s) (most := most)
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  rw [Nat.add_mul, Nat.one_mul] at names
  rw [kindHosts, lookupWork]
  omega

/-- There is always work for one name, and it pays for the rows of two replies. -/
theorem lookupWork_ge (s : responder.Server M Z R B O S X) (most : Nat) : 1_400 + 40 * (most + 1) ≤ lookupWork MI s most := by
  have names := names_le (MI := MI) (s := s) (most := most) (n := 1) (work := 0) le_rfl (by rw [namesOf]; split <;> omega) (by
    unfold DnsLoaded.nameSteps; omega)
  rw [lookupWork]
  omega

/-- One lookup, that tries no TYPE after TYPE. -/
theorem follow_le (law : DnsResponderArena.MemoryLawful MI) (taken : QuestionTaken MI config s query q qn Q asked t len s1) (seats : Seats MI s most)
    (opt : Bool) (any : responder.write.AnyAnswer) (ask : responder.Ask) :
    Bounded (Counted.responder.resolve.Server.follow MI (staged0 s t) (echoReply opt responder.write.NOERROR len asked any) ask)
      (lookupWork MI s most - 40 * (most + 1) - 3) := by
  have walking := starts taken seats (.refl MI len.val _) opt any
  have isLast := lastWork_le (MI := MI) (most := most) (zones_le_records taken.good)
  have hosts := (Nat.add_le_add_left (hostWork_mono (MI := MI) (s := s) most (mostKinds_le asked.kind any)) _).trans
    (lastWork.eq_def MI s most ▸ Nat.le_max_left ..)
  have refer : 2 * (1810 * (most + 1) + hostWork MI s most 1) + 20 ≤ lastWork MI s most := lastWork.eq_def MI s most ▸ Nat.le_max_right ..
  have origin : originWork s ≤ DnsLoaded.cutSteps s.zones_len.val s.records_len.val + 1283 := by
    unfold originWork DnsLoaded.cutSteps
    nlinarith
  have same : nameWork (staged0 s t) most = nameWork s most := by unfold nameWork; rfl
  have origin' : originWork (staged0 s t) = originWork s := by unfold originWork; rfl
  have names {n : Nat} (some_ : 1 ≤ n) (few : n ≤ namesOf MI s most) := names_le (work := nameWork s most + 1300) some_ few (by
    unfold nameWork DnsLoaded.nameSteps; omega)
  by_cases aliases : Dns.RRType.cname ∈ heldTypes MI s ∨ 39 ∈ heldTypes MI s
  · refine (follow_work law taken.question_eq walking hosts (fun _ => refer) ask).mono ?_
    have names := names (n := most + 2) (by omega) (by rw [namesOf, ite_eq_left aliases]; omega)
    rw [followWork, lookupWork, same, origin']
    generalize (most + 2) * (nameWork s most + 1300) = work at names ⊢
    omega
  · refine (follow_once_work law taken.question_eq walking ask (search := originWork (staged0 s t)) (fun _ _ _ run => ?_) (fun _ best _ _ => ?_) ?_
      (fun _ => refer)).mono ?_
    · obtain ⟨_, _, _, speaks, is, _⟩ := leads_on law taken.question_eq walking run
      exact aliases (alias_held speaks.isZone is)
    · rw [originWork]
      exact Counted.responder.resolve.Server.ds_zone.search MI _ (names_end law walking.saying.good) best _
        fun stage view => (DnsResponderLookupReturns.NameHere.staged walking.inv.named.1 (walking.inv.named.2.2 stage view)).ends
    · refine le_trans ?_ hosts
      simp [lastSteps, echoReply]
      exact Nat.le_add_left ..
    · have names := names (n := 1) le_rfl (by rw [namesOf, ite_eq_right aliases]; omega)
      rw [lookupWork, same, origin']
      omega

theorem lookup_work (law : DnsResponderArena.MemoryLawful MI) (taken : QuestionTaken MI config s query q qn Q asked t len s1)
    (seats : Seats MI s most)
    (opt : Bool) (on : responder.Transport) (ask : responder.Ask) :
    Bounded (Counted.responder.resolve.Server.lookup MI (staged0 s t) (echoReply opt responder.write.NOERROR len asked (anyOf on)) ask)
      (lookupWork MI s most - 40 * (most + 1)) := by
  have enough := lookupWork_ge (MI := MI) s most
  have loop (one : Bool) (is : one = true → asked.kind = responder.resolve.ANY ∧ on = .Udp) :
      Bounded (Counted.responder.resolve.Server.lookup_loop MI ask (staged0 s t) (echoReply opt responder.write.NOERROR len asked (anyOf on))
        responder.write.NOERROR false true len asked.kind asked.class 0#usize 0#usize opt 0#usize 0#usize false len one 0#u16)
        (lookupWork MI s most - 40 * (most + 1) - 2) := by
    cases one with
    | true =>
      obtain ⟨isAny, rfl⟩ := is rfl
      refine (tries_work law taken seats opt isAny ask (heldTypes MI s) none 0#u16 (fun _ mem _ => mem) (.refl MI _ _)).mono ?_
      have enough := triesWork_le (MI := MI) (most := most) (zones_le_records taken.good)
      have same : tryWork (staged0 s t) most = tryWork s most := by unfold tryWork nameWork; rfl
      rw [same]
      exact Nat.le_sub_of_add_le (Nat.le_sub_of_add_le enough)
    | false =>
      have single := follow_le law taken seats opt (anyOf on) ask
      rw [Counted.responder.resolve.Server.lookup_loop.eq_def]
      bound_done
  unfold Counted.responder.resolve.Server.lookup
  bound_walk
  · intro both
    clear loop
    cases on <;> simp_all [echoReply, anyOf, Counted.C.run, Counted.C.pure]
    exact of_decide_eq_true both
  all_goals omega

end DnsWork
