import DnsEngine.Lemmas.Responder.Lookup.Full.Lookup
import DnsWork.Reply.Follow
import DnsWork.Scans.NextType
import DnsWork.Tables.Types
import FictionetEngineDnsCounted.responder_resolve_Server_lookup_loop

/-! # The work of a lookup for ANY that may answer with one RRset

It looks for the name in the question only. When there is no room for the first RRset it tries the TYPEs of the records one after another. Only those
of six TYPEs look for hosts. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt DnsResponderLookupFrame DnsResponderLookupDone
open DnsResponderEchoed (echoReply)
open DnsResponderFull (Walking Seats starts)
open DnsResponderLookup (staged0)
open Counted (Bounded)

set_option autoImplicit false

namespace DnsWork

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {most : Nat}
  {s s0 : responder.Server M Z R B O S X} {query : Slice U8} {q : Dns.Message} {qn : Dns.Question} {Q : responder.read.Query}
  {asked : responder.read.Asked} {t : S} {len : Usize} {s1 : Slice U8}

theorem nameWork_keeps {k : Nat} {s s' : responder.Server M Z R B O S X} (keeps : Keeps MI k s s') : nameWork s' most = nameWork s most := by
  obtain ⟨_, _, rfl, -⟩ := keeps
  unfold nameWork
  rfl

/-- The work to look for the hosts that the records of one RRset name. -/
noncomputable def kindHosts (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (most : Nat) : Option U16 → Nat
  | none => 2 * (1810 * (most + 1) + hostWork MI s most 1) + 20
  | some kind => hostWork MI s most (if kind.val ∈ hostTypes then 1 else 0)

/-- One try. -/
theorem try_work (law : DnsResponderArena.MemoryLawful MI) (taken : QuestionTaken MI config s query q qn Q asked t len s1) (seats : Seats MI s most)
    (keeps : Keeps MI len.val (staged0 s t) s0) (opt : Bool) (isAny : asked.kind = responder.resolve.ANY) (kind : Option U16) (ask : responder.Ask) :
    Bounded (Counted.responder.resolve.Server.follow MI s0 (echoReply opt responder.write.NOERROR len asked (.One kind)) ask)
      (nameWork (staged0 s t) most + 1290 + kindHosts MI (staged0 s t) most kind + 3) := by
  have walking := starts taken seats keeps opt (.One kind)
  rw [← nameWork_keeps keeps]
  refine follow_once_work law taken.question_eq walking ask (fun a l state run => ?_) (fun _ best _ _ => ?_) ?_ fun other => ?_
  · obtain ⟨_, _, next⟩ := walking.next law taken.question_eq run
    refine (next.inv.later_qtype rfl).2 ?_
    rw [← taken.kind_eq, isAny]
    exact DnsEffect.Responder.Resolve.ANY_val
  · refine Counted.responder.resolve.Server.ds_zone.short MI s0 best _
      (fun stage view => (DnsResponderLookupReturns.NameHere.staged walking.inv.named.1 (walking.inv.named.2.2 stage view)).ends) fun isDs => ?_
    simpa [DnsEffect.Responder.Resolve.ANY_val, DnsEffect.Responder.Store.DS_val] using congrArg UScalar.val (isAny.symm.trans isDs)
  · simp only [lastSteps, hostWork_keeps keeps, echoReply, mostKinds, isAny]
    cases kind <;> simp only [kindHosts] <;> simp
    omega
  · cases kind with
    | none => rw [kindHosts, hostWork_keeps keeps]
    | some kind => exact (other kind rfl).elim

/-- The next TYPE to try is one that a record has. -/
theorem next_type_held (law : DnsResponderArena.MemoryLawful MI) (good : StoreGood MI config s) {kind next : U16}
    (run : responder.store.Server.next_type MI s kind = ok (some next)) : next.val ∈ heldTypes MI s := by
  have held {i : Usize} {before after : Option U16}
      (walk : DnsEffect.Responder.Store.Fold s.records_len.val (DnsEffect.Responder.Store.NextType.Step MI s kind) id i before after) :
      (∀ k ∈ before, k.val ∈ heldTypes MI s) → ∀ k ∈ after, k.val ∈ heldTypes MI s := by
    induction walk with
    | done => exact id
    | next lt move _ _ rest =>
      obtain ⟨read⟩ := move
      refine fun before => rest fun k mem => ?_
      rw [DnsEffect.Responder.Store.closest] at mem
      split at mem
      · cases mem
        obtain ⟨_, _, read', _⟩ := row_view MI law (good.toW MI none) _ lt
        obtain rfl := DnsEffect.Lib.ok_inj (read.symm.trans read')
        exact List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem _))
      · exact before k mem
  exact held ((DnsEffect.Responder.Store.next_type_effect MI s kind _).mp run) nofun next rfl

/-- The work of a try but for the look for hosts, and to find the next TYPE. -/
@[irreducible] def tryWork (s : responder.Server M Z R B O S X) (most : Nat) : Nat := nameWork s most + 3 * s.records_len.val + 1300

theorem tryWork_eq : tryWork s most = nameWork s most + 3 * s.records_len.val + 1300 := by rw [tryWork]

/-- `left` are the TYPEs that may still be tried. -/
theorem tries_work (law : DnsResponderArena.MemoryLawful MI) (taken : QuestionTaken MI config s query q qn Q asked t len s1) (seats : Seats MI s most)
    (opt : Bool) (isAny : asked.kind = responder.resolve.ANY) (ask : responder.Ask) (left : Finset Nat) (kind : Option U16) (tried : U16)
    (isLeft : ∀ k ∈ heldTypes MI s, tried.val < k → k ∈ left) (keeps : Keeps MI len.val (staged0 s t) s0) :
    Bounded (Counted.responder.resolve.Server.lookup_loop MI ask s0 (echoReply opt responder.write.NOERROR len asked (.One kind))
        responder.write.NOERROR
        false true len asked.kind asked.class 0#usize 0#usize opt 0#usize 0#usize false len true tried)
      (tryWork (staged0 s t) most + kindHosts MI (staged0 s t) most kind +
        ∑ k ∈ left, (tryWork (staged0 s t) most + hostWork MI (staged0 s t) most (if k ∈ hostTypes then 1 else 0))) := by
  induction left using Finset.strongInduction generalizing s0 kind tried with
  | H left ih =>
  rw [Counted.responder.resolve.Server.lookup_loop.eq_def]
  have work := try_work law taken seats keeps opt isAny kind ask
  have walking := starts taken seats keeps opt (.One kind)
  obtain ⟨_, stage⟩ := stageLen_of MI law s0
  have kept {r s' rp' c}
      (run : (Counted.responder.resolve.Server.follow MI s0 (echoReply opt responder.write.NOERROR len asked (.One kind)) ask).run =
      ok ((r, s', rp'), c)) : Keeps MI len.val (staged0 s t) s' :=
    keeps.trans (follow_moves MI law len.val _ s0 _ ask le_rfl stage (DnsResponderLookup.storeGood_rowsShort MI law walking.saying.good)
      (by simpa [echoReply] using DnsResponderLookupChain.name_in MI law walking.inv.named stage)
          ((Counted.responder.resolve.Server.follow.erase ..).mpr ⟨_, run⟩)).1.keeps
  have again {s' next c} (keeps' : Keeps MI len.val (staged0 s t) s')
      (found : (Counted.responder.store.Server.next_type MI s' tried).run = ok (some next, c)) :
      Bounded (Counted.responder.resolve.Server.lookup_loop MI ask s' (echoReply opt responder.write.NOERROR len asked (.One (some next)))
          responder.write.NOERROR false true len asked.kind asked.class 0#usize 0#usize opt 0#usize 0#usize false len true next)
        (∑ k ∈ left, (tryWork (staged0 s t) most + hostWork MI (staged0 s t) most (if k ∈ hostTypes then 1 else 0))) := by
    have found := (Counted.responder.store.Server.next_type.erase ..).mpr ⟨_, found⟩
    have above := DnsEffect.Responder.Store.next_type_above found
    have mem : next.val ∈ left := by
      refine isLeft _ ?_ above
      have := next_type_held law (starts taken seats keeps' opt .All).saying.good found
      obtain ⟨_, _, rfl, -⟩ := keeps'
      exact this
    rw [← Finset.add_sum_erase left _ mem]
    exact ih _ (Finset.erase_ssubset mem) _ _ (fun k held higher => Finset.mem_erase.mpr ⟨by omega, isLeft k held (by omega)⟩) keeps'
  have rows {s' : responder.Server M Z R B O S X} (keeps' : Keeps MI len.val (staged0 s t) s') : s'.records_len = s.records_len :=
    (DnsResponderLookupExact.keeps_rows MI keeps').2.2.1
  rw [show tryWork (staged0 s t) most + _ = nameWork (staged0 s t) most + 3 * s.records_len.val + 1300 + _ by rw [tryWork_eq]]
  generalize (∑ k ∈ left, _ : Nat) = rest at again ⊢
  bound_walk
  all_goals try have same := rows (kept (by assumption))
  all_goals clear kept again rows ih
  all_goals scalar_tac

end DnsWork
