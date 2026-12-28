import RouterProofs.Inv.Queue
import RouterProofs.Effect.Queue.Slot
import RouterProofs.Effect.Queue.HasSent
import RouterProofs.Effect.Queue.Free
import RouterProofs.Effect.Queue.Append

/-! # Preservation of `Queue.Valid`

Every queue mutation preserves `Queue.Valid` (or cleanly transfers a slot
between `free`, `at_hand`, `waiting`, and `read_by_net`). None of these lemmas
unfolds any translated `queue.Queue.*` definition. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Queue

/-- Mutating the `at_hand` slot preserves `Queue.Valid` with the same chains. -/
theorem valid_at_hand_mut {P : Type} {MTU : Usize}
    {room : room.Room P (memory.Slot MTU)} {slotsIn : P → List (memory.Slot MTU)}
    (hRoom : Keeps room slotsIn) (q : queue.Queue P) (read : Option Usize)
    {waiting free : List Nat}
    (hv : Valid slotsIn q read waiting free) :
    ∃ back : memory.Slot MTU → queue.Queue P,
      queue.Queue.at_hand_mut room q = ok ((slotsIn q.slots)[q.at_hand.val]'hv.at_hand_lt, back) ∧
      ∀ v : memory.Slot MTU,
        slotsIn (back v).slots = (slotsIn q.slots).set q.at_hand.val v ∧
        Valid slotsIn (back v) read waiting free := by
  obtain ⟨back, hrun, hback⟩ := at_hand_mut_spec hRoom q hv.at_hand_lt
  refine ⟨back, hrun, fun v => ?_⟩
  obtain ⟨hslots, hfirst, hlast, hfree, hathand⟩ := hback v
  have hlen : (slotsIn (back v).slots).length = (slotsIn q.slots).length := by
    rw [hslots, List.length_set]
  refine ⟨hslots, ?_⟩
  refine
    { len_ge_two := by rw [hlen]; exact hv.len_ge_two
      at_hand_lt := by rw [hathand, hlen]; exact hv.at_hand_lt
      wait_chain := by
        rw [hslots, hfirst]
        exact chain_set_of_not_mem hv.wait_chain hv.at_hand_not_wait
      wait_last := by rw [hlen, hlast]; exact hv.wait_last
      free_chain := by
        rw [hslots, hfree]
        exact chain_set_of_not_mem hv.free_chain hv.at_hand_not_free
      wait_nodup := hv.wait_nodup
      free_nodup := hv.free_nodup
      disjoint_wf := hv.disjoint_wf
      at_hand_not_wait := by rw [hathand]; exact hv.at_hand_not_wait
      at_hand_not_free := by rw [hathand]; exact hv.at_hand_not_free
      read_lt := fun r hr => by rw [hlen]; exact hv.read_lt r hr
      read_not_wait := hv.read_not_wait
      read_not_free := hv.read_not_free
      read_ne_at_hand := fun r hr => by rw [hathand]; exact hv.read_ne_at_hand r hr }

/-- `Queue::has_sent` preserves `Queue.Valid`. -/
theorem valid_has_sent {P : Type} {MTU : Usize}
    {room : room.Room P (memory.Slot MTU)} {slotsIn : P → List (memory.Slot MTU)}
    (hRoom : Keeps room slotsIn) (q : queue.Queue P) (read : Option Usize)
    {waiting free : List Nat}
    (hv : Valid slotsIn q read waiting free) (at_ sent : Usize)
    (hat : at_.val < (slotsIn q.slots).length) :
    ∃ q' : queue.Queue P,
      queue.Queue.has_sent room q at_ sent = ok q' ∧
      (slotsIn q'.slots).length = (slotsIn q.slots).length ∧
      Valid slotsIn q' read waiting free := by
  obtain ⟨q', hrun, hslots, hfirst, hlast, hfree, hathand⟩ := has_sent_spec hRoom q at_ sent hat
  have hlen : (slotsIn q'.slots).length = (slotsIn q.slots).length := by
    rw [hslots, List.length_set]
  refine ⟨q', hrun, hlen, ?_⟩
  refine
    { len_ge_two := by rw [hlen]; exact hv.len_ge_two
      at_hand_lt := by rw [hathand, hlen]; exact hv.at_hand_lt
      wait_chain := by
        rw [hslots, hfirst]
        exact chain_set_same_next hat rfl hv.wait_chain
      wait_last := by rw [hlen, hlast]; exact hv.wait_last
      free_chain := by
        rw [hslots, hfree]
        exact chain_set_same_next hat rfl hv.free_chain
      wait_nodup := hv.wait_nodup
      free_nodup := hv.free_nodup
      disjoint_wf := hv.disjoint_wf
      at_hand_not_wait := by rw [hathand]; exact hv.at_hand_not_wait
      at_hand_not_free := by rw [hathand]; exact hv.at_hand_not_free
      read_lt := fun r hr => by rw [hlen]; exact hv.read_lt r hr
      read_not_wait := hv.read_not_wait
      read_not_free := hv.read_not_free
      read_ne_at_hand := fun r hr => by rw [hathand]; exact hv.read_ne_at_hand r hr }

/-- `Queue::is_asked` preserves `Queue.Valid`. -/
theorem valid_is_asked {P : Type} {MTU : Usize}
    {room : room.Room P (memory.Slot MTU)} {slotsIn : P → List (memory.Slot MTU)}
    (hRoom : Keeps room slotsIn) (q : queue.Queue P) (read : Option Usize)
    {waiting free : List Nat}
    (hv : Valid slotsIn q read waiting free) (at_ : Usize)
    (hat : at_.val < (slotsIn q.slots).length) :
    ∃ q' : queue.Queue P,
      queue.Queue.is_asked room q at_ = ok q' ∧
      (slotsIn q'.slots).length = (slotsIn q.slots).length ∧
      Valid slotsIn q' read waiting free := by
  obtain ⟨q', hrun, hslots, hfirst, hlast, hfree, hathand⟩ := is_asked_spec hRoom q at_ hat
  have hlen : (slotsIn q'.slots).length = (slotsIn q.slots).length := by
    rw [hslots, List.length_set]
  refine ⟨q', hrun, hlen, ?_⟩
  refine
    { len_ge_two := by rw [hlen]; exact hv.len_ge_two
      at_hand_lt := by rw [hathand, hlen]; exact hv.at_hand_lt
      wait_chain := by
        rw [hslots, hfirst]
        exact chain_set_same_next hat rfl hv.wait_chain
      wait_last := by rw [hlen, hlast]; exact hv.wait_last
      free_chain := by
        rw [hslots, hfree]
        exact chain_set_same_next hat rfl hv.free_chain
      wait_nodup := hv.wait_nodup
      free_nodup := hv.free_nodup
      disjoint_wf := hv.disjoint_wf
      at_hand_not_wait := by rw [hathand]; exact hv.at_hand_not_wait
      at_hand_not_free := by rw [hathand]; exact hv.at_hand_not_free
      read_lt := fun r hr => by rw [hlen]; exact hv.read_lt r hr
      read_not_wait := hv.read_not_wait
      read_not_free := hv.read_not_free
      read_ne_at_hand := fun r hr => by rw [hathand]; exact hv.read_ne_at_hand r hr }

/-- Returning the `read_by_net` slot via `Queue::give_back` restores `Queue.Valid`
with `read_by_net = none`. -/
theorem valid_free_read {P : Type} {MTU : Usize}
    {room : room.Room P (memory.Slot MTU)} {slotsIn : P → List (memory.Slot MTU)}
    (hRoom : Keeps room slotsIn) (q : queue.Queue P) (r : Usize)
    {waiting free : List Nat}
    (hv : Valid slotsIn q (some r) waiting free) :
    ∃ q' : queue.Queue P,
      queue.Queue.give_back room q r = ok q' ∧
      (slotsIn q'.slots).length = (slotsIn q.slots).length ∧
      Valid slotsIn q' none waiting (r.val :: free) := by
  have hr_lt : r.val < (slotsIn q.slots).length := hv.read_lt r rfl
  have hr_nw : r.val ∉ waiting := hv.read_not_wait r rfl
  have hr_nf : r.val ∉ free := hv.read_not_free r rfl
  have hr_na : r.val ≠ q.at_hand.val := hv.read_ne_at_hand r rfl
  obtain ⟨q', hrun, hslots, hfirst, hlast, hfree, hathand⟩ := give_back_spec hRoom q r hr_lt
  have hlen : (slotsIn q'.slots).length = (slotsIn q.slots).length := by
    rw [hslots, List.length_set]
  have hr_lt' : r.val < (slotsIn q'.slots).length := by rw [hlen]; exact hr_lt
  have hfree_tail : Chain (slotsIn q'.slots) q.free free := by
    rw [hslots]
    exact chain_set_of_not_mem hv.free_chain hr_nf
  have hfree_chain' : Chain (slotsIn q'.slots) q'.free (r.val :: free) := by
    rw [hfree]
    refine .cons hr_lt' ?_
    have hget : ((slotsIn q'.slots)[r.val]'hr_lt').next = q.free := by
      simp only [hslots, List.getElem_set_self (by simpa only [List.length_set] using hr_lt)]
    rw [hget]
    exact hfree_tail
  refine ⟨q', hrun, hlen, ?_⟩
  refine
    { len_ge_two := by rw [hlen]; exact hv.len_ge_two
      at_hand_lt := by rw [hathand, hlen]; exact hv.at_hand_lt
      wait_chain := by
        rw [hslots, hfirst]
        exact chain_set_of_not_mem hv.wait_chain hr_nw
      wait_last := by rw [hlen, hlast]; exact hv.wait_last
      free_chain := hfree_chain'
      wait_nodup := hv.wait_nodup
      free_nodup := List.nodup_cons.mpr ⟨hr_nf, hv.free_nodup⟩
      disjoint_wf := fun i hi hmem => by
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hf
        · exact hr_nw hi
        · exact hv.disjoint_wf i hi hf
      at_hand_not_wait := by rw [hathand]; exact hv.at_hand_not_wait
      at_hand_not_free := by
        rw [hathand]
        intro hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with eq | hf
        · exact hr_na eq.symm
        · exact hv.at_hand_not_free hf
      read_lt := fun _ h => nomatch h
      read_not_wait := fun _ h => nomatch h
      read_not_free := fun _ h => nomatch h
      read_ne_at_hand := fun _ h => nomatch h }

/-- Appending a node at the end of a chain whose `last` matches `LastOf` extends
the chain to `xs ++ [new.val]`. -/
private theorem chain_append_tail {MTU : Usize} :
    ∀ {slots : List (memory.Slot MTU)} {head last new : Usize} {xs : List Nat},
      Chain slots head xs → xs.Nodup →
      LastOf slots.length last xs →
      xs ≠ [] →
      ∀ (hnew_lt : new.val < slots.length),
      new.val ∉ xs →
      (slots[new.val]'hnew_lt).next.val ≥ slots.length →
      ∀ (hlast_lt : last.val < slots.length),
      Chain (slots.set last.val { slots[last.val]'hlast_lt with next := new }) head (xs ++ [new.val])
  | slots, head, last, new, [], _, _, _, hne, _, _, _, _ => absurd rfl hne
  | slots, head, last, new, [x], hc, _, hlast, _, hnew_lt, hnew_nmem, hnew_end, hlast_lt => by
    cases hc with
    | cons hlt htail =>
      have hlast_eq : head.val = last.val := by
        simpa only [LastOf, List.getLast?_singleton, Option.some.injEq] using hlast.2
      have hlt' : head.val < (slots.set last.val { slots[last.val]'hlast_lt with next := new }).length := by
        simpa only [List.length_set] using hlt
      have hnew_lt' : new.val < (slots.set last.val { slots[last.val]'hlast_lt with next := new }).length := by
        simpa only [List.length_set] using hnew_lt
      have hne_new : last.val ≠ new.val := fun eq =>
        hnew_nmem (by simp only [List.mem_singleton, ← eq, hlast_eq])
      simp only [List.cons_append, List.nil_append]
      refine .cons hlt' ?_
      have hget1 : (slots.set last.val { slots[last.val]'hlast_lt with next := new })[head.val]'hlt' =
          { slots[last.val]'hlast_lt with next := new } := by
        simp only [hlast_eq, List.getElem_set_self (by simpa only [List.length_set] using hlast_lt)]
      rw [hget1]
      refine .cons hnew_lt' ?_
      have hget2 : (slots.set last.val { slots[last.val]'hlast_lt with next := new })[new.val]'hnew_lt' =
          slots[new.val]'hnew_lt :=
        List.getElem_set_ne hne_new hnew_lt'
      rw [hget2]
      exact .nil (by simpa only [List.length_set] using hnew_end)
  | slots, head, last, new, x :: y :: rest, hc, hnd, hlast, _, hnew_lt, hnew_nmem, hnew_end, hlast_lt => by
    cases hc with
    | cons hlt htail =>
      have hnd_cons := List.nodup_cons.mp hnd
      have hlast_rest : LastOf slots.length last (y :: rest) := by
        refine ⟨hlast.1, ?_⟩
        simpa only [List.getLast?_cons_cons] using hlast.2
      have hlast_mem : last.val ∈ y :: rest :=
        List.mem_of_getLast? hlast_rest.2
      have hne_hd : last.val ≠ head.val := fun eq => hnd_cons.1 (eq ▸ hlast_mem)
      have hlt' : head.val < (slots.set last.val { slots[last.val]'hlast_lt with next := new }).length := by
        simpa only [List.length_set] using hlt
      simp only [List.cons_append]
      refine .cons hlt' ?_
      have hget : (slots.set last.val { slots[last.val]'hlast_lt with next := new })[head.val]'hlt' =
          slots[head.val]'hlt :=
        List.getElem_set_ne hne_hd hlt'
      rw [hget]
      exact chain_append_tail htail hnd_cons.2 hlast_rest (List.cons_ne_nil y rest)
        hnew_lt (fun hm => hnew_nmem (List.mem_cons_of_mem _ hm)) hnew_end hlast_lt

/-- `Queue::take_free` followed by `Queue::append` preserves `Queue.Valid`. -/
theorem valid_take_free_append {P : Type} {MTU : Usize}
    {room : room.Room P (memory.Slot MTU)} {slotsIn : P → List (memory.Slot MTU)}
    (hRoom : Keeps room slotsIn) (q : queue.Queue P) (read : Option Usize)
    {waiting free : List Nat}
    (hv : Valid slotsIn q read waiting free) :
    ∃ (out : Option Usize) (q1 : queue.Queue P),
      queue.Queue.take_free room q = ok (out, q1) ∧
      (out = none → q1 = q ∧ Valid slotsIn q1 read waiting free) ∧
      (∀ at_, out = some at_ →
        ∃ (q2 : queue.Queue P) (freeRest : List Nat),
          queue.Queue.append room q1 at_ = ok q2 ∧
          (slotsIn q2.slots).length = (slotsIn q.slots).length ∧
          Valid slotsIn q2 read (waiting ++ [q.at_hand.val]) freeRest) := by
  obtain ⟨out, q1, htf, hnone, hsome⟩ := take_free_spec hRoom q
  refine ⟨out, q1, htf, ?_, ?_⟩
  · intro ho
    by_cases hlt : q.free.val < (slotsIn q.slots).length
    · obtain ⟨h1, _⟩ := hsome hlt
      rw [ho] at h1
      cases h1
    · obtain ⟨_, hq1⟩ := hnone (by omega)
      exact ⟨hq1, hq1 ▸ hv⟩
  · intro at_ ho
    by_cases hlt : q.free.val < (slotsIn q.slots).length
    · obtain ⟨hsome_eq, hq1_eq⟩ := hsome hlt
      have hat_eq : q.free = at_ := Option.some.inj (hsome_eq.symm.trans ho)
      subst hat_eq
      have hfree_cases : ∃ rest, free = q.free.val :: rest ∧
          Chain (slotsIn q.slots) ((slotsIn q.slots)[q.free.val]'hlt).next rest := by
        cases hfc : hv.free_chain with
        | nil done => omega
        | cons _ tail => exact ⟨_, rfl, tail⟩
      obtain ⟨freeRest, hfree_eq, hfree_tail⟩ := hfree_cases
      have hfree_nd := List.nodup_cons.mp (hfree_eq ▸ hv.free_nodup)
      have hat_nwait : q.free.val ∉ waiting := fun hm =>
        hv.disjoint_wf q.free.val hm (by rw [hfree_eq]; exact List.mem_cons_self ..)
      have hat_ne_ah : q.free.val ≠ q.at_hand.val := fun eq =>
        hv.at_hand_not_free (by rw [hfree_eq, eq]; exact List.mem_cons_self ..)
      have hq1_slots : slotsIn q1.slots = slotsIn q.slots := by rw [hq1_eq]
      have hq1_ah : q1.at_hand = q.at_hand := by rw [hq1_eq]
      have hq1_first : q1.first = q.first := by rw [hq1_eq]
      have hq1_last : q1.last = q.last := by rw [hq1_eq]
      have hq1_free : q1.free = ((slotsIn q.slots)[q.free.val]'hlt).next := by rw [hq1_eq]
      have hah_lt1 : q1.at_hand.val < (slotsIn q1.slots).length := by
        rw [hq1_ah, hq1_slots]; exact hv.at_hand_lt
      obtain ⟨q2, happ, hlast2, hfree2, hah2, hlt_last, hge_last⟩ :=
        append_spec hRoom q1 q.free hah_lt1
      have hend : (slotsIn q.slots).length ≤ queue.END.val := by
        have hmax : queue.END.val = Usize.max := by unfold queue.END core.num.Usize.MAX; rfl
        rw [hmax]
        exact Room.length_le_max hRoom q.slots
      refine ⟨q2, freeRest, happ, ?_, ?_⟩
      · by_cases hl : q1.last.val < (slotsIn q1.slots).length
        · obtain ⟨_, hslots2⟩ := hlt_last hl
          rw [hslots2, List.length_set, List.length_set, hq1_slots]
        · obtain ⟨_, hslots2⟩ := hge_last (by omega)
          rw [hslots2, List.length_set, hq1_slots]
      · have hah_nfreeRest : q.at_hand.val ∉ freeRest := fun hm =>
          hv.at_hand_not_free (by rw [hfree_eq]; exact List.mem_cons_of_mem _ hm)
        have hread_ne_at : ∀ r, read = some r → r.val ≠ q.free.val := fun r hr eq =>
          hv.read_not_free r hr (by rw [hfree_eq, eq]; exact List.mem_cons_self ..)
        have hread_nfreeRest : ∀ r, read = some r → r.val ∉ freeRest := fun r hr hm =>
          hv.read_not_free r hr (by rw [hfree_eq]; exact List.mem_cons_of_mem _ hm)
        have hdisj_ah_freeRest : ∀ i ∈ waiting ++ [q.at_hand.val], i ∉ freeRest := by
          intro i hi hmf
          simp only [List.mem_append, List.mem_singleton] at hi
          rcases hi with hw | rfl
          · exact hv.disjoint_wf i hw (by rw [hfree_eq]; exact List.mem_cons_of_mem _ hmf)
          · exact hah_nfreeRest hmf
        have hnd_wait2 : (waiting ++ [q.at_hand.val]).Nodup := by
          rw [List.nodup_append]
          refine ⟨hv.wait_nodup, List.nodup_singleton _, fun a ha b hb eq => ?_⟩
          simp only [List.mem_singleton] at hb
          subst hb
          exact hv.at_hand_not_wait (eq ▸ ha)
        by_cases hl : q1.last.val < (slotsIn q1.slots).length
        · obtain ⟨hfirst2, hslots2⟩ := hlt_last hl
          have hlen2 : (slotsIn q2.slots).length = (slotsIn q.slots).length := by
            rw [hslots2, List.length_set, List.length_set, hq1_slots]
          have hwait_ne : waiting ≠ [] := by
            intro hemp
            have hwl := hv.wait_last
            simp only [LastOf, hemp] at hwl
            rw [hq1_last, hq1_slots] at hl
            omega
          have hlast_mem : q.last.val ∈ waiting := by
            cases hwc : waiting with
            | nil => exact absurd hwc hwait_ne
            | cons x xs =>
              have hwl := hv.wait_last
              simp only [LastOf, hwc] at hwl
              exact List.mem_of_getLast? hwl.2
          have hlast_nfreeRest : q.last.val ∉ freeRest := fun hm =>
            hv.disjoint_wf q.last.val hlast_mem (by rw [hfree_eq]; exact List.mem_cons_of_mem _ hm)
          let base := (slotsIn q.slots).set q.at_hand.val
            { (slotsIn q.slots)[q.at_hand.val]'hv.at_hand_lt with next := queue.END }
          have hbase_len : base.length = (slotsIn q.slots).length := List.length_set
          have hwait_base : Chain base q.first waiting :=
            chain_set_of_not_mem hv.wait_chain hv.at_hand_not_wait
          have hah_lt_base : q.at_hand.val < base.length := by rw [hbase_len]; exact hv.at_hand_lt
          have hbase_next : (base[q.at_hand.val]'hah_lt_base).next.val ≥ base.length := by
            simp only [base, List.getElem_set_self (by simpa only [List.length_set] using hv.at_hand_lt), hbase_len]
            exact hend
          have hwait_chain2 : Chain (slotsIn q2.slots) q2.first (waiting ++ [q.at_hand.val]) := by
            have hlast_lt_base : q.last.val < base.length := by
              rw [hbase_len, ← hq1_last, ← hq1_slots]; exact hl
            have hct := chain_append_tail hwait_base hv.wait_nodup
              (by rw [hbase_len]; exact hv.wait_last) hwait_ne hah_lt_base hv.at_hand_not_wait
              hbase_next hlast_lt_base
            simpa only [hslots2, hfirst2, hq1_first, hq1_last, hq1_ah, hq1_slots, base] using hct
          have hfree_chain2 : Chain (slotsIn q2.slots) q2.free freeRest := by
            have hc1 : Chain ((slotsIn q1.slots).set q1.at_hand.val
                { (slotsIn q1.slots)[q1.at_hand.val]'hah_lt1 with next := queue.END }) q1.free freeRest := by
              have hc1' : Chain (slotsIn q1.slots) q1.free freeRest := by
                rw [hq1_slots, hq1_free]; exact hfree_tail
              exact chain_set_of_not_mem hc1' (by rw [hq1_ah]; exact hah_nfreeRest)
            rw [hslots2, hfree2]
            exact chain_set_of_not_mem hc1 (by rw [hq1_last]; exact hlast_nfreeRest)
          refine
            { len_ge_two := by rw [hlen2]; exact hv.len_ge_two
              at_hand_lt := by rw [hah2, hlen2]; exact hlt
              wait_chain := hwait_chain2
              wait_last := by
                cases hwc : waiting ++ [q.at_hand.val] with
                | nil => exact absurd hwc (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
                | cons _ _ =>
                  refine ⟨by rw [hlast2, hq1_ah, hlen2]; exact hv.at_hand_lt, ?_⟩
                  rw [← hwc, List.getLast?_concat, hlast2, hq1_ah]
              free_chain := hfree_chain2
              wait_nodup := hnd_wait2
              free_nodup := hfree_nd.2
              disjoint_wf := hdisj_ah_freeRest
              at_hand_not_wait := by
                rw [hah2]
                intro hm
                simp only [List.mem_append, List.mem_singleton] at hm
                rcases hm with hw | eq
                · exact hat_nwait hw
                · exact hat_ne_ah eq
              at_hand_not_free := by rw [hah2]; exact hfree_nd.1
              read_lt := fun r hr => by rw [hlen2]; exact hv.read_lt r hr
              read_not_wait := fun r hr hm => by
                simp only [List.mem_append, List.mem_singleton] at hm
                rcases hm with hw | eq
                · exact hv.read_not_wait r hr hw
                · exact hv.read_ne_at_hand r hr eq
              read_not_free := hread_nfreeRest
              read_ne_at_hand := fun r hr => by rw [hah2]; exact hread_ne_at r hr }
        · obtain ⟨hfirst2, hslots2⟩ := hge_last (by omega)
          have hlen2 : (slotsIn q2.slots).length = (slotsIn q.slots).length := by
            rw [hslots2, List.length_set, hq1_slots]
          have hwait_empty : waiting = [] := by
            cases hwc : waiting with
            | nil => rfl
            | cons x xs =>
              have hwl := hv.wait_last
              simp only [LastOf, hwc] at hwl
              have : q1.last.val < (slotsIn q1.slots).length := by
                rw [hq1_last, hq1_slots]; exact hwl.1
              exact absurd this hl
          have hah_lt2 : q.at_hand.val < (slotsIn q2.slots).length := by
            rw [hlen2]; exact hv.at_hand_lt
          have hwait_chain2 : Chain (slotsIn q2.slots) q2.first [q.at_hand.val] := by
            rw [hfirst2, hq1_ah]
            refine .cons hah_lt2 ?_
            have hget : ((slotsIn q2.slots)[q.at_hand.val]'hah_lt2).next = queue.END := by
              simp only [hslots2, hq1_ah, hq1_slots,
                List.getElem_set_self (by simpa only [List.length_set] using hv.at_hand_lt)]
            rw [hget]
            exact .nil (by rw [hlen2]; exact hend)
          have hfree_chain2 : Chain (slotsIn q2.slots) q2.free freeRest := by
            have hfree_tail1 : Chain (slotsIn q1.slots) q1.free freeRest := by
              rw [hq1_slots, hq1_free]; exact hfree_tail
            have hah_nfree1 : q1.at_hand.val ∉ freeRest := by
              rw [hq1_ah]; exact hah_nfreeRest
            rw [hslots2, hfree2]
            exact chain_set_of_not_mem hfree_tail1 hah_nfree1
          rw [hwait_empty, List.nil_append]
          refine
            { len_ge_two := by rw [hlen2]; exact hv.len_ge_two
              at_hand_lt := by rw [hah2, hlen2]; exact hlt
              wait_chain := hwait_chain2
              wait_last := ⟨by rw [hlast2, hq1_ah, hlen2]; exact hv.at_hand_lt,
                by simp only [List.getLast?_singleton, hlast2, hq1_ah]⟩
              free_chain := hfree_chain2
              wait_nodup := List.nodup_singleton _
              free_nodup := hfree_nd.2
              disjoint_wf := fun i hi hm => by
                simp only [List.mem_singleton] at hi
                subst hi
                exact hah_nfreeRest hm
              at_hand_not_wait := by
                rw [hah2]
                simp only [List.mem_singleton]
                exact hat_ne_ah
              at_hand_not_free := by rw [hah2]; exact hfree_nd.1
              read_lt := fun r hr => by rw [hlen2]; exact hv.read_lt r hr
              read_not_wait := fun r hr hm => by
                simp only [List.mem_singleton] at hm
                exact hv.read_ne_at_hand r hr hm
              read_not_free := hread_nfreeRest
              read_ne_at_hand := fun r hr => by rw [hah2]; exact hread_ne_at r hr }
    · obtain ⟨hnone_eq, _⟩ := hnone (by omega)
      rw [ho] at hnone_eq
      cases hnone_eq

end RouterProofs.Queue
